/* Local changes and the conditions of their composition. */
#include "holarchy/actions.h"

void actions_init(Actions *s, size_t width, size_t ports) {
    if (!width || ports <= 1) refuse("an empty action space");
    *s = (Actions){.width=width,.ports=ports,.base=NONE,.previous=NONE};
    s->origin = nought(width,sizeof *s->origin);
    s->last = nought(width,sizeof *s->last);
    s->active = nought(width,sizeof *s->active);
    runs_init(&s->keys,NONE);
}

static Action fresh(size_t n) {
    return (Action){.to=nought(n,sizeof(size_t)),.from=nought(n,sizeof(size_t))};
}

static void release(Action a) { free(a.to), free(a.from); }

void actions_free(Actions *s) {
    for (size_t j = 0; j < s->n; j++) release(s->map[j]);
    for (size_t j = 0; j < s->used; j++)
        free(s->joint[j].required.at), release(s->joint[j].correction);
    free(s->origin), free(s->last), free(s->active), free(s->chosen);
    free(s->map), free(s->joint), runs_free(&s->keys);
    *s = (Actions){0};
}

static size_t movement(Actions *s, size_t i, size_t x, bool learn) {
    Runs *t = &s->keys;
    size_t v = learn ? runs_child(t,0,i,NONE) : runs_find(t,0,i);
    if (v == NONE) return NONE;
    v = learn ? runs_child(t,v,x,NONE) : runs_find(t,v,x);
    if (v == NONE) return NONE;
    if (t->node[v].n == NONE && learn) {
        s->map = room_for(s->map,&s->cap,s->n+1,sizeof *s->map);
        s->map[s->n] = fresh(s->ports);
        t->node[v].n = s->n++;
    }
    return t->node[v].n;
}

/* A transformation must be single valued in both directions. The
 * zero entries are unobserved. A port number is stored one higher. */
static void record(Action *a, size_t from, size_t to) {
    if ((a->to[from] && a->to[from] != to+1) || (a->from[to] && a->from[to] != from+1))
        a->inconsistent = true;
    if (a->inconsistent || a->to[from]) return;
    a->to[from] = to+1, a->from[to] = from+1, a->defined++;
}

/* Compare consecutive external frames only if precisely one input
 * changed and one end of that coordinate was its reference symbol.
 * Before completion, other coordinates can supply different incoming
 * states. Afterwards a disagreement in a larger context is evidence
 * against that composition. Do not rewrite a well defined axis on it. */
static void witness(Actions *s, const size_t *x, size_t y) {
    size_t at = NONE;
    for (size_t i = 0; i < s->width; i++) if (x[i] != s->last[i]) {
        if (at != NONE) return;
        at = i;
    }
    if (at == NONE || (x[at] != s->origin[at] && s->last[at] != s->origin[at])) return;
    bool back = x[at] == s->origin[at];
    size_t from = back ? y : s->previous, to = back ? s->previous : y;
    size_t k = movement(s,at,back ? s->last[at] : x[at],true);
    s->edges++;
    Action *a = s->map+k;
    if (a->defined != s->ports) record(a,from,to);
}

/* Each identifier belongs to a single coordinate. Both faces are
 * in coordinate order. Test inclusion without constructing subsets. */
static bool contains(ActionFace a, ActionFace sub) {
    size_t j = 0;
    for (size_t i = 0; i < a.n && j < sub.n; i++) j += a.at[i] == sub.at[j];
    return j == sub.n;
}

/* The new action changes the baseline for every larger correction
 * containing it. Their old receipts have the wrong source state. */
static void found(Actions *s, ActionFace face, size_t from, size_t to) {
    size_t end = 0;
    for (size_t j = 0; j < s->used; j++) {
        Interaction f = s->joint[j];
        if (contains(f.required,face)) {
            free(f.required.at), release(f.correction);
            s->retired++;
        } else s->joint[end++] = f;
    }
    s->joint = room_for(s->joint,&s->space,end+1,sizeof *s->joint);
    size_t *copy = nought(face.n,sizeof *copy);
    memcpy(copy,face.at,face.n*sizeof *copy);
    s->joint[end] = (Interaction){.required={copy,face.n},.correction=fresh(s->ports),.anchor=to};
    record(&s->joint[end].correction,from,to);
    s->used = end+1, s->founded++;
}

typedef struct {
    size_t n, state, holes;
    Action *hole, *exact;
    Interaction *contest, *incomplete;
    size_t early, late;
} Route;

/* Each square must close at every incoming port. Swapping neighbours
 * anywhere in this itinerary then preserves its output. */
static bool agrees(const Actions *s, const Route *r, const Action *a) {
    for (size_t j = 0; j < r->n; j++) {
        const size_t *b = s->chosen[j]->to;
        for (size_t k = 0; k < s->ports; k++)
            if (a->to[b[k]-1] != b[a->to[k]-1]) return false;
    }
    return true;
}

/* Two readings of a single group. Carry its observed answer through
 * the exterior moves, or let it correct the answer of all the moves.
 * Only prior disagreements can qualify one order over the other. */
static size_t carried(const Actions *s, ActionFace face, const Interaction *g) {
    ActionFace own = g->required;
    size_t state = g->anchor;
    for (size_t i = 0, j = 0; i < face.n; i++) {
        if (j < own.n && face.at[i] == own.at[j]) j++;
        else state = s->map[face.at[i]].to[state]-1;
    }
    return state;
}

static enum ActionStatus order(const Actions *s, ActionFace face, Route *r) {
    const Interaction *g = r->contest;
    r->early = carried(s,face,g), r->late = r->state;
    if (r->early == r->late) return ACTION_OK;
    size_t a = g->ordering.carried, b = g->ordering.missed, fee = hold_places(a+b);
    if (a > b && a-b > fee) return ACTION_OK;
    if (b > a && b-a > fee) {
        r->state = r->early;
        return ACTION_OK;
    }
    return ACTION_UNDECIDED;
}

static enum ActionStatus route(Actions *s, ActionFace face, Route *r) {
    if (s->base == NONE) return ACTION_UNSEEN;
    if (s->ambiguous) return ACTION_CONFLICT;
    size_t space = hold_sum(face.n,s->used,"participating actions");
    s->chosen = room_for(s->chosen,&s->room,space+1,sizeof *s->chosen);
    for (size_t i = 0; i < face.n; i++) {
        if (face.at[i] == NONE) return ACTION_UNSEEN;
        Action *a = s->map+face.at[i];
        if (a->inconsistent) return ACTION_CONFLICT;
        if (a->defined != s->ports) return ACTION_PARTIAL;
        if (!agrees(s,r,a)) return ACTION_ORDER;
        s->chosen[r->n++] = a;
    }
    size_t groups = 0;
    for (size_t i = 0; i < s->used; i++) {
        Interaction *q = s->joint+i;
        if (!contains(face,q->required)) continue;
        groups++;
        Action *a = &q->correction;
        if (face.n == q->required.n) r->exact = a;
        if (a->inconsistent) return ACTION_CONFLICT;
        if (a->defined != s->ports) {
            r->holes++, r->hole = a, r->incomplete = q;
            continue;
        }
        if (!agrees(s,r,a)) {
            if (!s->ordered) return ACTION_ORDER;
            r->contest = q;
        }
        s->chosen[r->n++] = a;
    }
    if (r->contest && groups != 1) {
        r->contest = NULL;
        return ACTION_ORDER;
    }
    r->state = s->base;
    for (size_t i = 0; i < r->n; i++) r->state = s->chosen[i]->to[r->state]-1;
    if (r->holes) {
        if (groups != 1) r->incomplete = NULL;
        return ACTION_UNRESOLVED;
    }
    return r->contest ? order(s,face,r) : ACTION_OK;
}

ActionReading actions_read(Actions *s, const size_t *x, size_t outcome) {
    if (outcome != NONE && outcome >= s->ports) refuse("an unknown outcome port");
    ActionFace face = {s->active,0};
    for (size_t i = 0; i < s->width; i++) {
        if (x[i] == NONE) refuse("a missing coordinate");
        if (s->base != NONE && x[i] != s->origin[i])
            face.at[face.n++] = movement(s,i,x[i],false);
    }
    Route r = {0};
    ActionReading q = {.state=NONE,.moves=face.n};
    q.status = route(s,face,&r);
    /* One observed image determines the extension along an entire
     * orbit if the correction commutes. Lend this reading provisionally
     * while that assumption survives. Keep learning the missing table. */
    if (q.status == ACTION_UNRESOLVED && r.incomplete && s->carry && !r.incomplete->displaced) {
        q.provisional = true, q.interactions = 1;
        q.state = carried(s,face,r.incomplete);
    } else if (q.status == ACTION_OK) {
        q.state = r.state, q.interactions = r.n-face.n;
    }
    if (q.state != NONE) {
        size_t other = s->tested-s->right;
        if (s->right > other && s->right-other > hold_places(s->tested))
            q.share = exposure_rate(s->right,s->tested);
    }
    if (outcome == NONE) return q;
    s->visits = hold_sum(s->visits,1,"an observed state");
    if (s->base == NONE) {
        s->base = outcome;
        memcpy(s->origin,x,s->width*sizeof *x);
    } else {
        bool explained = false;
        if (r.contest && (q.status == ACTION_OK || q.status == ACTION_UNDECIDED) && r.early != r.late) {
            if (outcome == r.late) r.contest->ordering.carried++, explained = true;
            if (outcome == r.early) r.contest->ordering.missed++, explained = true;
        }
        if (q.state != NONE && face.n) s->tested++, s->right += q.state == outcome;
        if (q.status == ACTION_OK) {
            if (q.state != outcome && !explained) {
                if (!face.n) s->ambiguous = true;
                else if (face.n == 1) s->map[face.at[0]].inconsistent = true;
                else if (r.exact) r.exact->inconsistent = true;
                else found(s,face,q.state,outcome);
            }
        } else if (q.status == ACTION_UNRESOLVED && r.holes == 1) {
            if (q.provisional && q.state != outcome) r.incomplete->displaced = true;
            record(r.hole,r.state,outcome); /* two missing actions have no unique credit assignment */
        }
        witness(s,x,outcome);
    }
    s->previous = outcome;
    memcpy(s->last,x,s->width*sizeof *x);
    return q;
}
