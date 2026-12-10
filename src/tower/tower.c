/* tower.c: unified multi-scale Renormalization Tower — SeqTower (Scales 0/1/2 + inline Scope/Logic),
 * VisionField (opposing-flux edges, corners, T-junction occlusion depth, compositional parts, stereo depth),
 * and CrossBridge (SeqTower + monotonic proper-time DP audio <-> text alignment).
 */
#include "tower/tower.h"

#include <stdlib.h>
#include <string.h>

enum { ZERO_N = 0, ONE_N, PAIR_N, TRI_N, QUAD_N };
enum { OCT_N = CHAR_BIT };
enum { ORI_X = 0, ORI_Y, ORI_D1, ORI_D2, ORI_COUNT };
enum { RING_N = 0, RING_NE, RING_E, RING_SE, RING_S, RING_SW, RING_W, RING_NW, RING_COUNT };

static size_t t_sum(size_t a, size_t b, const char *what) {
    size_t z;
    HELD_ADD(&z, a, b, what);
    return z;
}

static size_t t_udiff(size_t a, size_t b) { return a >= b ? a - b : b - a; }

/* ==========================================================================================================================
 * 1. Multi-Scale Sequence Tower (SeqTower: Scale 0 bytes <-> Scale 1 units <-> Scale 2 topic + inline Scope/Logic)
 * ========================================================================================================================== */

static size_t trie_new_node(SeqTower *T, size_t sym) {
    size_t id = T->n_nodes++;
    if (T->n_nodes > T->node_cap) {
        size_t cap = room_past(T->n_nodes);
        T->t_sym = resized(T->t_sym, cap, sizeof *T->t_sym);
        T->t_child = resized(T->t_child, cap, sizeof *T->t_child);
        T->t_sib = resized(T->t_sib, cap, sizeof *T->t_sib);
        T->t_unit = resized(T->t_unit, cap, sizeof *T->t_unit);
        T->node_cap = cap;
    }
    T->t_sym[id] = sym, T->t_child[id] = NONE, T->t_sib[id] = NONE, T->t_unit[id] = NONE;
    return id;
}

static size_t trie_intern(SeqTower *T, const size_t *span, size_t len, bool create) {
    if (!len) return NONE;
    size_t cur = 0;
    for (size_t i = 0; i < len; i++) {
        size_t s = span[i], found = NONE;
        for (size_t ch = T->t_child[cur]; ch != NONE; ch = T->t_sib[ch]) {
            if (T->t_sym[ch] == s) { found = ch; break; }
        }
        if (found == NONE) {
            if (!create) return NONE;
            found = trie_new_node(T, s);
            T->t_sib[found] = T->t_child[cur];
            T->t_child[cur] = found;
        }
        cur = found;
    }
    if (T->t_unit[cur] != NONE) return T->t_unit[cur];
    if (!create) return NONE;

    size_t u = T->n_units++;
    if (T->n_units > T->unit_cap) {
        size_t old = T->unit_cap, cap = room_past(T->n_units);
        T->unit_off = resized(T->unit_off, cap, sizeof *T->unit_off);
        T->unit_len = resized(T->unit_len, cap, sizeof *T->unit_len);
        T->unit_cnt = resized(T->unit_cnt, cap, sizeof *T->unit_cnt);
        memset(T->unit_cnt + old, 0, (cap - old) * sizeof *T->unit_cnt);
        T->unit_cap = cap;
    }
    size_t off = T->n_ubytes;
    T->n_ubytes = t_sum(T->n_ubytes, len, "tower unit spelling bytes");
    if (T->n_ubytes > T->ubyte_cap) {
        T->ubyte_cap = room_past(T->n_ubytes);
        T->unit_bytes = resized(T->unit_bytes, T->ubyte_cap, sizeof *T->unit_bytes);
    }
    memcpy(T->unit_bytes + off, span, len * sizeof *span);
    T->unit_off[u] = off, T->unit_len[u] = len, T->unit_cnt[u] = 0;
    T->t_unit[cur] = u;
    return u;
}

static bool tower_is_bnd(const SeqTower *T, size_t sym) {
    for (size_t i = 0; i < T->n_bnd; i++)
        if (T->bnd_syms[i] == sym) return true;
    return false;
}

static void tower_add_bnd(SeqTower *T, size_t sym) {
    if (sym == NONE || tower_is_bnd(T, sym)) return;
    if (T->n_bnd == T->bnd_cap) {
        T->bnd_cap = room_past(T->n_bnd + 1);
        T->bnd_syms = resized(T->bnd_syms, T->bnd_cap, sizeof *T->bnd_syms);
    }
    T->bnd_syms[T->n_bnd++] = sym;
}

static void tower_ensure_topic(SeqTower *T, size_t need_u) {
    if (need_u <= T->topic_ucap) return;
    size_t old = T->topic_ucap, cap = room_past(need_u);
    T->topic_e = resized(T->topic_e, cap, sizeof *T->topic_e);
    T->topic_len = resized(T->topic_len, cap, sizeof *T->topic_len);
    T->topic_cap = resized(T->topic_cap, cap, sizeof *T->topic_cap);
    T->topic_tot = resized(T->topic_tot, cap, sizeof *T->topic_tot);
    memset(T->topic_e + old, 0, (cap - old) * sizeof *T->topic_e);
    memset(T->topic_len + old, 0, (cap - old) * sizeof *T->topic_len);
    memset(T->topic_cap + old, 0, (cap - old) * sizeof *T->topic_cap);
    memset(T->topic_tot + old, 0, (cap - old) * sizeof *T->topic_tot);
    T->topic_ucap = cap;
}

static void tower_topic_add(SeqTower *T, size_t src_u, size_t dst_u) {
    if (src_u == dst_u) return;
    tower_ensure_topic(T, src_u + 1);
    WaveSparse **arr = &T->topic_e[src_u];
    size_t *len = &T->topic_len[src_u], *cap = &T->topic_cap[src_u];
    T->topic_tot[src_u] = t_sum(T->topic_tot[src_u], 1, "scale-2 topic conductance");
    for (size_t i = 0; i < *len; i++) {
        if ((*arr)[i].key == dst_u) {
            (*arr)[i].w++;
            return;
        }
    }
    if (*len == *cap) {
        size_t ncap = room_past(*len + 1);
        *arr = resized(*arr, ncap, sizeof **arr);
        *cap = ncap;
    }
    (*arr)[(*len)++] = (WaveSparse){.key = dst_u, .w = 1};
}

static bool tower_is_content_unit(const SeqTower *T, size_t u) {
    if (u >= T->n_units || T->unit_len[u] < PAIR_N) return false;
    if (T->total_u1 > SPAN_PLACES && T->unit_cnt[u] * SPAN_PLACES >= T->total_u1) return false;
    return true;
}

static void tower_win_push(SeqTower *T, size_t u) {
    if (!T->win_cap) {
        T->win_cap = WORD_PLACES;
        T->win_u = nought(T->win_cap, sizeof *T->win_u);
    }
    if (T->win_len < T->win_cap) T->win_u[T->win_len++] = u;
    else {
        T->win_u[T->win_pos] = u;
        T->win_pos = (T->win_pos + 1) % T->win_cap;
    }
}

void seq_tower_init(SeqTower *T, size_t rec_sym) {
    memset(T, 0, sizeof *T);
    T->rec_sym = rec_sym;
    T->sep_sym = NONE;
    (void)trie_new_node(T, 0);
    wave_port_init(&T->s0, 0);
    wave_port_init(&T->s1, 0);
    holon_logic_init(&T->logic);
}

void seq_tower_free(SeqTower *T) {
    free(T->t_sym), free(T->t_child), free(T->t_sib), free(T->t_unit);
    free(T->unit_off), free(T->unit_len), free(T->unit_cnt), free(T->unit_bytes);
    free(T->bnd_syms);
    wave_port_free(&T->s0);
    wave_port_free(&T->s1);
    for (size_t i = 0; i < T->topic_ucap; i++) free(T->topic_e[i]);
    free(T->topic_e), free(T->topic_len), free(T->topic_cap), free(T->topic_tot);
    free(T->win_u), free(T->cur_span);
    if (T->has_scope) holon_scope_free(&T->scope);
    holon_logic_free(&T->logic);
    memset(T, 0, sizeof *T);
}

void seq_tower_reset(SeqTower *T) {
    wave_port_reset(&T->s0);
    wave_port_reset(&T->s1);
    T->win_len = 0, T->win_pos = 0, T->cur_len = 0;
    if (T->has_scope) holon_scope_reset(&T->scope);
}

static void tower_discover_boundaries(SeqTower *T, const size_t *stream, size_t n, bool enable_logic) {
    size_t probe = (size_t)1 << (CHAR_BIT + CHAR_BIT + PAIR_N); /* 262,144 byte boundary probe */
    if (probe > n) probe = n;
    if (!T->logic.n_syms) {
        holon_logic_discover(&T->logic, stream, probe);
        if (enable_logic) holon_logic_learn(&T->logic, stream, probe, T->rec_sym), T->has_logic = true;
        holon_scope_init(&T->scope, &T->logic, T->rec_sym);
        T->has_scope = true;
    }
    /* Determine whether auto-discovered sep_sym is a true whitespace carrier:
     * it must dominate the 2nd most frequent non-record symbol by >= 4/3 (e.g. ' ' in prose/code vs uniform digits in arithmetic). */
    size_t sep = T->scope.sep_sym;
    T->sep_sym = NONE;
    if (sep != NONE) {
        size_t best_c = 0, second_c = 0;
        for (size_t i = 0; i < T->logic.n_syms; i++) {
            if (T->logic.syms[i] == T->rec_sym) continue;
            size_t c = T->logic.sym_cnt[i];
            if (c > best_c) second_c = best_c, best_c = c;
            else if (c > second_c) second_c = c;
        }
        if ((best_c * TRI_N) >= (second_c << PAIR_N)) T->sep_sym = sep;
    }
    tower_add_bnd(T, T->rec_sym);
    if (T->sep_sym != NONE) tower_add_bnd(T, T->sep_sym);
    for (size_t t = 0; t < T->logic.n_torsion; t++) {
        tower_add_bnd(T, T->logic.torsion[t].open_sym);
        tower_add_bnd(T, T->logic.torsion[t].close_sym);
    }
    /* Non-whitespace structural delimiters must touch sep/rec on >= 1/2 of their two sides (adj >= cnt),
     * cleanly excluding natural-language edge letters (Y/W/D/F <= 44%) while capturing operators (=, #, >, |). */
    size_t sep_i = NONE, rec_i = NONE;
    for (size_t i = 0; i < T->logic.n_syms; i++) {
        if (T->sep_sym != NONE && T->logic.syms[i] == T->sep_sym) sep_i = i;
        if (T->logic.syms[i] == T->rec_sym) rec_i = i;
    }
    for (size_t i = 0; i < T->logic.n_syms; i++) {
        size_t cnt = T->logic.sym_cnt[i];
        size_t adj = 0;
        for (size_t b = 0; b < T->logic.n_bg; b++) {
            size_t s = T->logic.bg_src[b], d = T->logic.bg_dst[b], c = T->logic.bg_cnt[b];
            if ((sep_i != NONE && ((s == sep_i && d == i) || (s == i && d == sep_i))) ||
                (rec_i != NONE && ((s == rec_i && d == i) || (s == i && d == rec_i)))) adj += c;
        }
        if (cnt >= PAIR_N && adj >= cnt) tower_add_bnd(T, T->logic.syms[i]);
        if (enable_logic && T->logic.is_neck[i]) tower_add_bnd(T, T->logic.syms[i]);
    }
}

static void tower_step_unit(SeqTower *T, size_t u, bool learn) {
    if (u == NONE) return;
    if (learn) {
        T->unit_cnt[u]++;
        T->total_u1++;
        (void)wave_port_step(&T->s1, u, true);
        if (tower_is_content_unit(T, u)) {
            /* Link this content unit to recent content units in Scale-2 standing-wave window (last 8 entries). */
            size_t link_lim = T->win_len < OCT_N ? T->win_len : OCT_N;
            for (size_t k = 0; k < link_lim; k++) {
                size_t idx = T->win_len < T->win_cap ? (T->win_len - 1 - k) : ((T->win_pos + T->win_cap - 1 - k) % T->win_cap);
                size_t prev_u = T->win_u[idx];
                if (tower_is_content_unit(T, prev_u)) {
                    tower_topic_add(T, prev_u, u);
                    tower_topic_add(T, u, prev_u);
                }
            }
            tower_win_push(T, u);
        }
    } else {
        (void)wave_port_step(&T->s1, u, false);
        if (tower_is_content_unit(T, u)) tower_win_push(T, u);
    }
}

void seq_tower_ingest(SeqTower *T, const size_t *stream, size_t n, bool enable_logic) {
    if (!n) return;
    if (!T->n_bnd) tower_discover_boundaries(T, stream, n, enable_logic);

    for (size_t i = 0; i < n; i++) {
        size_t s = stream[i];
        (void)wave_port_step(&T->s0, s, true);
        if (tower_is_bnd(T, s)) {
            if (T->cur_len > 0) {
                size_t u = trie_intern(T, T->cur_span, T->cur_len, true);
                tower_step_unit(T, u, true);
                T->cur_len = 0;
            }
            if (s != T->sep_sym) {
                size_t ub = trie_intern(T, &s, 1, true);
                tower_step_unit(T, ub, true);
            }
        } else {
            if (T->cur_len == T->cur_cap) {
                T->cur_cap = room_past(T->cur_len + 1);
                T->cur_span = resized(T->cur_span, T->cur_cap, sizeof *T->cur_span);
            }
            T->cur_span[T->cur_len++] = s;
        }
    }
    if (T->cur_len > 0) {
        size_t u = trie_intern(T, T->cur_span, T->cur_len, true);
        tower_step_unit(T, u, true);
        T->cur_len = 0;
    }
}

void seq_tower_eval_heldout(SeqTower *T, const size_t *stream, size_t n,
                            size_t *out_s0_hits, size_t *out_s0_tot, size_t *out_s1_hits, size_t *out_s1_tot) {
    seq_tower_reset(T);
    size_t h0 = 0, t0 = 0, h1 = 0, t1 = 0;
    for (size_t i = 0; i < n; i++) {
        size_t s = stream[i];
        size_t g0 = wave_port_step(&T->s0, s, false);
        if (g0 == s) h0++;
        t0++;
        if (tower_is_bnd(T, s)) {
            if (T->cur_len > 0) {
                size_t u = trie_intern(T, T->cur_span, T->cur_len, false);
                if (u != NONE) {
                    size_t g1 = wave_port_step(&T->s1, u, false);
                    if (g1 == u) h1++;
                }
                t1++;
                T->cur_len = 0;
            }
            if (s != T->sep_sym) {
                size_t ub = trie_intern(T, &s, 1, false);
                if (ub != NONE) {
                    size_t g1 = wave_port_step(&T->s1, ub, false);
                    if (g1 == ub) h1++;
                }
                t1++;
            }
        } else {
            if (T->cur_len == T->cur_cap) {
                T->cur_cap = room_past(T->cur_len + 1);
                T->cur_span = resized(T->cur_span, T->cur_cap, sizeof *T->cur_span);
            }
            T->cur_span[T->cur_len++] = s;
        }
    }
    if (out_s0_hits) *out_s0_hits = h0;
    if (out_s0_tot) *out_s0_tot = t0;
    if (out_s1_hits) *out_s1_hits = h1;
    if (out_s1_tot) *out_s1_tot = t1;
}

static bool tower_try_inline_binary(const SeqTower *T, const size_t *buf, size_t len, size_t *ans, size_t ans_cap, size_t *out_len) {
    if (!T->has_logic || !T->logic.n_ops || len < QUAD_N) return false;
    /* Check if trailing record ends right at a fold neck: `... [A] [op] [B] [fold]` (pure unsupervised operator check). */
    size_t fold = buf[len - 1];
    bool is_fold = false;
    for (size_t i = 0; i < T->logic.n_syms; i++)
        if (T->logic.syms[i] == fold && T->logic.is_neck[i]) { is_fold = true; break; }
    if (!is_fold) return false;
    /* Scan backward for B, op, A within the current line/record. */
    size_t b_end = len - 1;
    while (b_end > 0 && buf[b_end - 1] == T->sep_sym) b_end--;
    size_t b_start = b_end;
    while (b_start > 0 && !tower_is_bnd(T, buf[b_start - 1])) b_start--;
    if (b_start == b_end || !b_start) return false;
    size_t op_pos = b_start - 1;
    while (op_pos > 0 && buf[op_pos] == T->sep_sym) op_pos--;
    size_t op = buf[op_pos];
    bool known_op = false;
    for (size_t i = 0; i < T->logic.n_ops; i++)
        if (T->logic.ops[i].op_sym == op) { known_op = true; break; }
    if (!known_op || !op_pos) return false;
    size_t a_end = op_pos;
    while (a_end > 0 && buf[a_end - 1] == T->sep_sym) a_end--;
    size_t a_start = a_end;
    while (a_start > 0 && !tower_is_bnd(T, buf[a_start - 1])) a_start--;
    if (a_start == a_end) return false;
    size_t n_ans = holon_logic_infer_binary(&T->logic, buf + a_start, a_end - a_start, op,
                                            buf + b_start, b_end - b_start, ans, ans_cap);
    if (!n_ans) return false;
    *out_len = n_ans;
    return true;
}

size_t seq_tower_generate(SeqTower *T, const size_t *prompt, size_t n_prompt, size_t *out, size_t max_out) {
    if (!max_out || !T->s1.n_ports) return 0;
    seq_tower_reset(T);
    size_t written = 0, last_u = NONE, last2_u = NONE, last_ch = NONE;
    bool prev_was_word = false;

    /* 1. Prime Scales 0, 1, 2 (and Scope) from prompt if provided. */
    for (size_t i = 0; i < n_prompt && written < max_out; i++) {
        size_t s = prompt[i];
        out[written++] = s;
        last_ch = s;
        (void)wave_port_step(&T->s0, s, false);
        if (T->has_scope) holon_scope_step(&T->scope, s);
        if (tower_is_bnd(T, s)) {
            if (T->cur_len > 0) {
                size_t u = trie_intern(T, T->cur_span, T->cur_len, false);
                if (u != NONE) tower_step_unit(T, u, false), last_u = u;
                T->cur_len = 0;
                prev_was_word = true;
            }
            if (s != T->sep_sym) {
                size_t ub = trie_intern(T, &s, 1, false);
                if (ub != NONE) tower_step_unit(T, ub, false), last_u = ub;
                prev_was_word = false;
            }
        } else {
            if (T->cur_len == T->cur_cap) {
                T->cur_cap = room_past(T->cur_len + 1);
                T->cur_span = resized(T->cur_span, T->cur_cap, sizeof *T->cur_span);
            }
            T->cur_span[T->cur_len++] = s;
        }
    }

    /* Check if prompt ends right on a relational operator expression `A [op] B [=]` -> emit exact carry-borrow answer inline! */
    size_t ans_buf[SPAN_PLACES];
    size_t ans_len = 0;
    if (written && tower_try_inline_binary(T, out, written, ans_buf, SPAN_PLACES, &ans_len)) {
        for (size_t j = 0; j < ans_len && written < max_out; j++) {
            out[written++] = ans_buf[j];
            (void)wave_port_step(&T->s0, ans_buf[j], false);
        }
        return written;
    }

    /* Flush partial trailing prompt word into Scale 1 if any. */
    if (T->cur_len > 0) {
        size_t u = trie_intern(T, T->cur_span, T->cur_len, false);
        if (u != NONE) tower_step_unit(T, u, false), last_u = u;
        T->cur_len = 0, prev_was_word = true;
    }

    size_t *topic_f = nought(T->s1.n_ports, sizeof *topic_f);
    size_t unit = T->s1.unit;

    /* 2. Free-boundary multi-scale writing: Scale 2 topic -> Scale 1 unit -> Scale 0 symbols! */
    while (written < max_out) {
        wave_port_prepare_flow(&T->s1);

        /* Scale-2 standing-wave topic constructive interference (multiplicative so syntax is never violated!). */
        if (T->win_len > 0) {
            memset(topic_f, 0, T->s1.n_ports * sizeof *topic_f);
            size_t tsum = 0;
            for (size_t wi = 0; wi < T->win_len; wi++) {
                size_t wu = T->win_u[wi];
                if (wu >= T->topic_ucap || !T->topic_tot[wu]) continue;
                for (size_t e = 0; e < T->topic_len[wu]; e++) {
                    size_t dst_u = T->topic_e[wu][e].key;
                    if (dst_u >= T->s1.sym_map_cap) continue;
                    size_t pi = T->s1.sym_to_port[dst_u];
                    if (pi == NONE || pi >= T->s1.n_ports) continue;
                    size_t c = (size_t)(((unsigned __int128)T->topic_e[wu][e].w * unit) / T->topic_tot[wu]);
                    topic_f[pi] = t_sum(topic_f[pi], c, "scale-2 topic boost");
                    tsum = t_sum(tsum, c, "scale-2 topic sum");
                }
            }
            if (tsum > 0) {
                for (size_t pi = 0; pi < T->s1.n_ports; pi++) {
                    if (!T->s1.flow_comb[pi] || !topic_f[pi]) continue;
                    size_t nt = (size_t)(((unsigned __int128)topic_f[pi] * unit) / tsum);
                    size_t boost = (size_t)(((unsigned __int128)T->s1.flow_comb[pi] * nt) / (unit >> 1));
                    T->s1.flow_comb[pi] = t_sum(T->s1.flow_comb[pi], boost, "scale-1+2 constructive drive");
                }
            }
        }

        /* Destructive torsion gating on single-symbol boundary closer units if Scope active. */
        if (T->has_scope && T->logic.n_torsion) {
            for (size_t t = 0; t < T->logic.n_torsion; t++) {
                if (!T->scope.wind[t]) {
                    size_t cs = T->logic.torsion[t].close_sym;
                    size_t cu = trie_intern(T, &cs, 1, false);
                    if (cu != NONE && cu < T->s1.sym_map_cap) {
                        size_t pi = T->s1.sym_to_port[cu];
                        if (pi != NONE && pi < T->s1.n_ports) T->s1.flow_comb[pi] = 0;
                    }
                }
            }
        }

        /* Suppress immediate multi-char word stutter ("HIS HIS") and damp 2-step loops ("OF THE OF THE"). */
        if (last_u != NONE && last_u < T->n_units && T->unit_len[last_u] >= PAIR_N && last_u < T->s1.sym_map_cap) {
            size_t pi = T->s1.sym_to_port[last_u];
            if (pi != NONE && pi < T->s1.n_ports) T->s1.flow_comb[pi] = 0;
        }
        if (last2_u != NONE && last2_u < T->n_units && T->unit_len[last2_u] >= PAIR_N && last2_u < T->s1.sym_map_cap) {
            size_t pi = T->s1.sym_to_port[last2_u];
            if (pi != NONE && pi < T->s1.n_ports) T->s1.flow_comb[pi] >>= PAIR_N;
        }

        size_t u1 = wave_port_commit_free(&T->s1);
        if (u1 >= T->n_units) break;
        if (tower_is_content_unit(T, u1)) tower_win_push(T, u1);

        size_t ulen = T->unit_len[u1], uoff = T->unit_off[u1];
        bool is_word = !(ulen == 1 && tower_is_bnd(T, T->unit_bytes[uoff]));

        /* Emit implicit inter-word carrier gap sep_sym between adjacent words. */
        if (T->sep_sym != NONE && is_word && prev_was_word && last_ch != T->sep_sym && last_ch != T->rec_sym && written < max_out) {
            out[written++] = T->sep_sym;
            last_ch = T->sep_sym;
            (void)wave_port_step(&T->s0, T->sep_sym, false);
            if (T->has_scope) holon_scope_step(&T->scope, T->sep_sym);
        }
        for (size_t j = 0; j < ulen && written < max_out; j++) {
            size_t ch = T->unit_bytes[uoff + j];
            out[written++] = ch;
            last_ch = ch;
            (void)wave_port_step(&T->s0, ch, false);
            if (T->has_scope) holon_scope_step(&T->scope, ch);
        }
        last2_u = last_u, last_u = u1, prev_was_word = is_word;
    }

    free(topic_f);
    return written;
}

/* ==========================================================================================================================
 * 2. Spatial Vision Tower (Edges, Corners, T-Junction Occlusion Depth, Compositional Parts, Stereo Disparity)
 * ========================================================================================================================== */

void edge_field_init(EdgeField *ef, size_t width, size_t height, size_t channels) {
    memset(ef, 0, sizeof *ef);
    ef->width = width, ef->height = height, ef->channels = channels ? channels : 1;
    size_t n = width * height;
    if (!n) return;
    ef->gx = nought(n, sizeof *ef->gx);
    ef->gy = nought(n, sizeof *ef->gy);
    ef->gd1 = nought(n, sizeof *ef->gd1);
    ef->gd2 = nought(n, sizeof *ef->gd2);
    ef->mag = nought(n, sizeof *ef->mag);
    ef->ori = nought(n, sizeof *ef->ori);
    ef->junc = nought(n, sizeof *ef->junc);
    ef->t_front_r = nought(n, sizeof *ef->t_front_r);
    ef->t_front_c = nought(n, sizeof *ef->t_front_c);
    ef->t_back_r = nought(n, sizeof *ef->t_back_r);
    ef->t_back_c = nought(n, sizeof *ef->t_back_c);
}

void edge_field_free(EdgeField *ef) {
    free(ef->gx), free(ef->gy), free(ef->gd1), free(ef->gd2);
    free(ef->mag), free(ef->ori), free(ef->junc);
    free(ef->t_front_r), free(ef->t_front_c), free(ef->t_back_r), free(ef->t_back_c);
    memset(ef, 0, sizeof *ef);
}

/* Continuous 16-point radius-2 perimeter ring around center (r, c): zero gaps so no 1-px edge arm can slip between samples! */
enum { PERIM_N = CHAR_BIT << 1 };

static void perim_point(size_t r, size_t c, size_t k, size_t *or_, size_t *oc) {
    /* Walk clockwise around 5x5 perimeter: top (0..4), right (4..8), bottom (8..12), left (12..16). */
    size_t rad = PAIR_N, side = QUAD_N;
    if (k < side) *or_ = r - rad, *oc = c - rad + k;
    else if (k < OCT_N) *or_ = r - rad + (k - side), *oc = c + rad;
    else if (k < OCT_N + side) *or_ = r + rad, *oc = c + rad - (k - OCT_N);
    else *or_ = r + rad - (k - OCT_N - side), *oc = c - rad;
}

static size_t perim_dist(size_t a, size_t b) {
    size_t d = a >= b ? a - b : b - a;
    return d <= OCT_N ? d : PERIM_N - d;
}

static size_t perim_to_ring8(size_t k) {
    /* Map 16-point perimeter index to nearest 8-way compass direction (RING_N..RING_NW). */
    static const size_t map[PERIM_N] = {
        RING_NW, RING_N, RING_N, RING_N,
        RING_NE, RING_E, RING_E, RING_E,
        RING_SE, RING_S, RING_S, RING_S,
        RING_SW, RING_W, RING_W, RING_W,
    };
    return map[k % PERIM_N];
}

static void ring_point(size_t r, size_t c, size_t dir, size_t rad, size_t *or_, size_t *oc) {
    size_t rr = r, cc = c;
    if (dir == RING_N || dir == RING_NE || dir == RING_NW) rr -= rad;
    if (dir == RING_S || dir == RING_SE || dir == RING_SW) rr += rad;
    if (dir == RING_E || dir == RING_NE || dir == RING_SE) cc += rad;
    if (dir == RING_W || dir == RING_NW || dir == RING_SW) cc -= rad;
    *or_ = rr, *oc = cc;
}

void vision_extract_edges(const size_t *pixels, size_t width, size_t height, size_t channels, Card *card, EdgeField *ef) {
    size_t C = channels ? channels : 1;
    size_t n = width * height;
    if (!n) return;
    if (!ef->mag) edge_field_init(ef, width, height, C);

    if (card) {
        card_load(card, "tower", tower_lanes);
        size_t d_px = card_alloc(card, n * C * sizeof(size_t));
        size_t d_gx = card_alloc(card, n * sizeof(size_t));
        size_t d_gy = card_alloc(card, n * sizeof(size_t));
        size_t d_d1 = card_alloc(card, n * sizeof(size_t));
        size_t d_d2 = card_alloc(card, n * sizeof(size_t));
        size_t d_mg = card_alloc(card, n * sizeof(size_t));
        size_t d_or = card_alloc(card, n * sizeof(size_t));
        card_put(card, d_px, pixels, n * C * sizeof(size_t));
        TowerEdgeOps ops = {
            .width = width, .height = height, .channels = C, .pixels = d_px,
            .out_gx = d_gx, .out_gy = d_gy, .out_gd1 = d_d1, .out_gd2 = d_d2,
            .out_mag = d_mg, .out_ori = d_or,
        };
        void *args[] = {&ops};
        card_run(card, "tower_vision_edge_sweep", n, args);
        card_wait(card);
        card_get(card, ef->gx, d_gx, n * sizeof(size_t));
        card_get(card, ef->gy, d_gy, n * sizeof(size_t));
        card_get(card, ef->gd1, d_d1, n * sizeof(size_t));
        card_get(card, ef->gd2, d_d2, n * sizeof(size_t));
        card_get(card, ef->mag, d_mg, n * sizeof(size_t));
        card_get(card, ef->ori, d_or, n * sizeof(size_t));
        card_free(card, d_px), card_free(card, d_gx), card_free(card, d_gy);
        card_free(card, d_d1), card_free(card, d_d2), card_free(card, d_mg), card_free(card, d_or);
    } else {
        for (size_t idx = 0; idx < n; idx++) {
            size_t r = idx / width, c = idx % width;
            if (!r || !c || r + 1 >= height || c + 1 >= width) {
                ef->gx[idx] = 0, ef->gy[idx] = 0, ef->gd1[idx] = 0, ef->gd2[idx] = 0, ef->mag[idx] = 0, ef->ori[idx] = ORI_X;
                continue;
            }
            size_t gx = 0, gy = 0, gd1 = 0, gd2 = 0;
            for (size_t ch = 0; ch < C; ch++) {
                gx += t_udiff(pixels[(r * width + (c + 1)) * C + ch], pixels[(r * width + (c - 1)) * C + ch]);
                gy += t_udiff(pixels[((r + 1) * width + c) * C + ch], pixels[((r - 1) * width + c) * C + ch]);
                gd1 += t_udiff(pixels[((r + 1) * width + (c + 1)) * C + ch], pixels[((r - 1) * width + (c - 1)) * C + ch]);
                gd2 += t_udiff(pixels[((r + 1) * width + (c - 1)) * C + ch], pixels[((r - 1) * width + (c + 1)) * C + ch]);
            }
            gx /= C, gy /= C, gd1 /= C, gd2 /= C;
            ef->gx[idx] = gx, ef->gy[idx] = gy, ef->gd1[idx] = gd1, ef->gd2[idx] = gd2;
            ef->mag[idx] = gx + gy + gd1 + gd2;
            size_t bo = ORI_X, bv = gx;
            if (gy > bv) bv = gy, bo = ORI_Y;
            if (gd1 > bv) bv = gd1, bo = ORI_D1;
            if (gd2 > bv) bo = ORI_D2;
            ef->ori[idx] = bo;
        }
    }

    /* Self-calibrate active edge threshold: on sparse single-channel scenes use 1/4 mean non-zero flux (catches back
     * occluders cleanly); on dense multi-channel natural RGB fields use 3/2 mean flux so texture noise drops below contours! */
    unsigned __int128 msum = 0;
    size_t mcnt = 0;
    for (size_t i = 0; i < n; i++)
        if (ef->mag[i] > 0) msum += ef->mag[i], mcnt++;
    size_t mean_nz = mcnt ? (size_t)(msum / mcnt) : 1;
    ef->edge_thresh = C > 1 ? (mean_nz + (mean_nz >> 1)) : (mean_nz >> PAIR_N);
    if (!ef->edge_thresh) ef->edge_thresh = 1;

    /* Classify local wave topology on continuous 16-point 5x5 perimeter ring around every strong edge pixel. */
    memset(ef->junc, 0, n * sizeof *ef->junc);
    ef->n_end = 0, ef->n_edge = 0, ef->n_corner = 0, ef->n_t = 0, ef->n_x = 0;
    size_t rad = PAIR_N;
    for (size_t r = rad; r + rad < height; r++) {
        for (size_t c = rad; c + rad < width; c++) {
            size_t idx = r * width + c;
            if (ef->mag[idx] < ef->edge_thresh) continue;

            bool on[PERIM_N];
            for (size_t k = 0; k < PERIM_N; k++) {
                size_t rr = 0, cc = 0;
                perim_point(r, c, k, &rr, &cc);
                on[k] = ef->mag[rr * width + cc] >= ef->edge_thresh;
            }
            /* Extract connected angular arm midpoints around the gapless 16-point perimeter ring. */
            size_t arms[PERIM_N], n_arms = 0;
            bool all_on = true;
            for (size_t k = 0; k < PERIM_N; k++) if (!on[k]) all_on = false;
            if (!all_on) {
                size_t start = 0;
                while (start < PERIM_N && on[start]) start++;
                size_t i = 0;
                while (i < PERIM_N) {
                    size_t k = (start + i) % PERIM_N;
                    if (!on[k]) { i++; continue; }
                    size_t seg_start = i;
                    while (i < PERIM_N && on[(start + i) % PERIM_N]) i++;
                    size_t mid = (start + ((seg_start + i - 1) >> 1)) % PERIM_N;
                    arms[n_arms++] = mid;
                }
            }
            if (n_arms == 1) {
                ef->junc[idx] = JUNC_END, ef->n_end++;
            } else if (n_arms == PAIR_N) {
                if (perim_dist(arms[0], arms[1]) >= (OCT_N - PAIR_N)) ef->junc[idx] = JUNC_EDGE, ef->n_edge++;
                else ef->junc[idx] = JUNC_CORNER, ef->n_corner++;
            } else if (n_arms == TRI_N) {
                /* Identify the two collinear occluder arms (angular separation >= 6 of 16) and the terminating stem! */
                size_t d01 = perim_dist(arms[0], arms[1]);
                size_t d02 = perim_dist(arms[0], arms[PAIR_N]);
                size_t d12 = perim_dist(arms[1], arms[PAIR_N]);
                size_t stem = arms[PAIR_N], best_sep = d01;
                if (d02 > best_sep) best_sep = d02, stem = arms[1];
                if (d12 > best_sep) best_sep = d12, stem = arms[0];
                if (best_sep >= (OCT_N - PAIR_N)) {
                    ef->junc[idx] = JUNC_T, ef->n_t++;
                    size_t stem8 = perim_to_ring8(stem);
                    size_t opp8 = (stem8 + (RING_COUNT >> 1)) % RING_COUNT;
                    size_t fr = 0, fc = 0, br = 0, bc = 0;
                    ring_point(r, c, opp8, rad, &fr, &fc);
                    ring_point(r, c, stem8, rad, &br, &bc);
                    ef->t_front_r[idx] = fr, ef->t_front_c[idx] = fc;
                    ef->t_back_r[idx] = br, ef->t_back_c[idx] = bc;
                } else {
                    ef->junc[idx] = JUNC_CORNER, ef->n_corner++;
                }
            } else if (n_arms >= QUAD_N) {
                ef->junc[idx] = JUNC_X, ef->n_x++;
            }
        }
    }
}

static size_t sample_interior_region(const size_t *reg, size_t W, size_t H, size_t r, size_t c, size_t dir) {
    for (size_t step = 0; step < QUAD_N; step++) {
        size_t rr = r, cc = c;
        if (dir == RING_N || dir == RING_NE || dir == RING_NW) { if (rr < step) break; rr -= step; }
        if (dir == RING_S || dir == RING_SE || dir == RING_SW) { if (rr + step >= H) break; rr += step; }
        if (dir == RING_E || dir == RING_NE || dir == RING_SE) { if (cc + step >= W) break; cc += step; }
        if (dir == RING_W || dir == RING_NW || dir == RING_SW) { if (cc < step) break; cc -= step; }
        if (reg[rr * W + cc] != NONE) return reg[rr * W + cc];
    }
    return NONE;
}

size_t vision_occlusion_depth(const size_t *pixels, const EdgeField *ef, size_t *out_region, size_t *out_depth,
                              size_t *out_t_votes) {
    size_t W = ef->width, H = ef->height, C = ef->channels, n = W * H;
    if (!n) return 0;
    for (size_t i = 0; i < n; i++) out_region[i] = NONE, out_depth[i] = NONE;

    /* 1. Flood-fill coherent interior surface patches (pixels below edge threshold with matching intensity). */
    size_t *q = nought(n, sizeof *q);
    size_t n_regs = 0;
    size_t tol = (ef->edge_thresh >> TRI_N) + 1;

    for (size_t i = 0; i < n; i++) {
        if (out_region[i] != NONE || ef->mag[i] >= ef->edge_thresh) continue;
        size_t rid = n_regs++;
        size_t qh = 0, qt = 0;
        out_region[i] = rid, q[qt++] = i;
        while (qh < qt) {
            size_t cur = q[qh++];
            size_t cr = cur / W, cc = cur % W;
            size_t nbs[QUAD_N];
            size_t nn = 0;
            if (cr > 0) nbs[nn++] = (cr - 1) * W + cc;
            if (cr + 1 < H) nbs[nn++] = (cr + 1) * W + cc;
            if (cc > 0) nbs[nn++] = cr * W + (cc - 1);
            if (cc + 1 < W) nbs[nn++] = cr * W + (cc + 1);
            for (size_t k = 0; k < nn; k++) {
                size_t nb = nbs[k];
                if (out_region[nb] != NONE || ef->mag[nb] >= ef->edge_thresh) continue;
                size_t diff = 0;
                for (size_t ch = 0; ch < C; ch++) diff += t_udiff(pixels[cur * C + ch], pixels[nb * C + ch]);
                if (diff / C <= tol) out_region[nb] = rid, q[qt++] = nb;
            }
        }
    }
    free(q);
    if (!n_regs) return 0;

    /* 2. Identify canvas background region (most image-border pixels -> universal figure-ground prior). */
    size_t *border_cnt = nought(n_regs, sizeof *border_cnt);
    size_t *reg_area = nought(n_regs, sizeof *reg_area);
    for (size_t r = 0; r < H; r++) {
        for (size_t c = 0; c < W; c++) {
            size_t rid = out_region[r * W + c];
            if (rid == NONE) continue;
            reg_area[rid]++;
            if (r <= 1 || r + PAIR_N >= H || c <= 1 || c + PAIR_N >= W) border_cnt[rid]++;
        }
    }
    size_t bg_reg = 0;
    for (size_t r = 1; r < n_regs; r++)
        if (border_cnt[r] > border_cnt[bg_reg]) bg_reg = r;

    /* 3. Cast directed T-junction border-ownership votes: side opposite stem (FRONT) > stem flanks (BACK)! */
    size_t *dom = nought(n_regs * n_regs, sizeof *dom);
    size_t total_votes = 0;
    for (size_t r = PAIR_N; r + PAIR_N < H; r++) {
        for (size_t c = PAIR_N; c + PAIR_N < W; c++) {
            size_t idx = r * W + c;
            if (ef->junc[idx] != JUNC_T) continue;
            /* Recover stem & opposite directions from stored T-junction coords. */
            size_t fr = ef->t_front_r[idx], fc = ef->t_front_c[idx];
            size_t br = ef->t_back_r[idx], bc = ef->t_back_c[idx];
            size_t opp_dir = RING_N, stem_dir = RING_S;
            for (size_t d = 0; d < RING_COUNT; d++) {
                size_t tr = 0, tc = 0;
                ring_point(r, c, d, PAIR_N, &tr, &tc);
                if (tr == fr && tc == fc) opp_dir = d;
                if (tr == br && tc == bc) stem_dir = d;
            }
            size_t f_reg = sample_interior_region(out_region, W, H, fr, fc, opp_dir);
            if (f_reg == NONE || f_reg == bg_reg) continue;
            /* Check the two flanks of the terminating stem (stem +- 1 on the 8-point ring). */
            size_t flanks[PAIR_N] = {(stem_dir + 1) % RING_COUNT, (stem_dir + RING_COUNT - 1) % RING_COUNT};
            for (size_t fl = 0; fl < PAIR_N; fl++) {
                size_t sr = 0, sc = 0;
                ring_point(r, c, flanks[fl], PAIR_N, &sr, &sc);
                size_t b_reg = sample_interior_region(out_region, W, H, sr, sc, flanks[fl]);
                if (b_reg != NONE && b_reg != bg_reg && b_reg != f_reg) {
                    dom[f_reg * n_regs + b_reg]++;
                    total_votes++;
                }
            }
        }
    }

    /* 4. Topological depth order from directed T-junction precedence graph (0 = frontmost occluder!). */
    size_t *reg_depth = nought(n_regs, sizeof *reg_depth);
    for (size_t iter = 0; iter < n_regs; iter++) {
        bool changed = false;
        for (size_t a = 0; a < n_regs; a++) {
            if (a == bg_reg) continue;
            for (size_t b = 0; b < n_regs; b++) {
                if (b == bg_reg || a == b) continue;
                if (dom[a * n_regs + b] > dom[b * n_regs + a] && reg_depth[b] <= reg_depth[a]) {
                    reg_depth[b] = reg_depth[a] + 1;
                    changed = true;
                }
            }
        }
        if (!changed) break;
    }
    size_t max_fg = 0, n_fg = 0;
    for (size_t r = 0; r < n_regs; r++) {
        if (r != bg_reg && reg_area[r] >= QUAD_N) {
            n_fg++;
            if (reg_depth[r] > max_fg) max_fg = reg_depth[r];
        }
    }
    reg_depth[bg_reg] = max_fg + 1;

    /* Assign depth to every interior pixel, then fill boundary edge pixels from closest-intensity neighbor. */
    for (size_t i = 0; i < n; i++)
        if (out_region[i] != NONE) out_depth[i] = reg_depth[out_region[i]];
    for (size_t r = 0; r < H; r++) {
        for (size_t c = 0; c < W; c++) {
            size_t idx = r * W + c;
            if (out_depth[idx] != NONE) continue;
            size_t best_d = reg_depth[bg_reg], best_diff = NONE;
            for (size_t d = 0; d < RING_COUNT; d++) {
                size_t rr = r, cc = c;
                if (d == RING_N || d == RING_NE || d == RING_NW) { if (!rr) continue; rr--; }
                if (d == RING_S || d == RING_SE || d == RING_SW) { if (rr + 1 >= H) continue; rr++; }
                if (d == RING_E || d == RING_NE || d == RING_SE) { if (cc + 1 >= W) continue; cc++; }
                if (d == RING_W || d == RING_NW || d == RING_SW) { if (!cc) continue; cc--; }
                size_t nb = rr * W + cc;
                if (out_region[nb] == NONE) continue;
                size_t diff = 0;
                for (size_t ch = 0; ch < C; ch++) diff += t_udiff(pixels[idx * C + ch], pixels[nb * C + ch]);
                if (diff < best_diff) best_diff = diff, best_d = reg_depth[out_region[nb]];
            }
            out_depth[idx] = best_d;
        }
    }

    if (out_t_votes) *out_t_votes = total_votes;
    free(reg_depth), free(dom), free(reg_area), free(border_cnt);
    return n_fg;
}

void vision_stereo_depth(const size_t *left_px, const size_t *right_px, size_t width, size_t height,
                         size_t max_disp, Card *card, size_t *out_disp) {
    size_t n = width * height;
    if (!n) return;
    size_t rad = PAIR_N;
    if (card) {
        card_load(card, "tower", tower_lanes);
        size_t dl = card_alloc(card, n * sizeof(size_t));
        size_t dr = card_alloc(card, n * sizeof(size_t));
        size_t dd = card_alloc(card, n * sizeof(size_t));
        card_put(card, dl, left_px, n * sizeof(size_t));
        card_put(card, dr, right_px, n * sizeof(size_t));
        TowerStereoOps ops = {
            .width = width, .height = height, .max_disp = max_disp, .radius = rad,
            .left_px = dl, .right_px = dr, .out_disp = dd,
        };
        void *args[] = {&ops};
        card_run(card, "tower_stereo_depth_sweep", n, args);
        card_wait(card);
        card_get(card, out_disp, dd, n * sizeof(size_t));
        card_free(card, dl), card_free(card, dr), card_free(card, dd);
        return;
    }
    size_t win = (rad << 1) + 1;
    for (size_t r = 0; r < height; r++) {
        for (size_t c = 0; c < width; c++) {
            size_t idx = r * width + c;
            if (r < rad || r + rad >= height || c < rad || c + rad >= width) {
                out_disp[idx] = 0;
                continue;
            }
            size_t best_d = 0, best_h = NONE;
            for (size_t d = 0; d <= max_disp; d++) {
                if (c < rad + d) break;
                size_t heat = 0;
                for (size_t yr = 0; yr < win; yr++) {
                    size_t rr = r + yr - rad;
                    size_t bl = rr * width + (c - rad), br = rr * width + (c - rad - d);
                    for (size_t xc = 0; xc < win; xc++) heat += t_udiff(left_px[bl + xc], right_px[br + xc]);
                }
                if (heat < best_h) best_h = heat, best_d = d;
            }
            out_disp[idx] = best_d;
        }
    }
}

/* ---- Scale 1 & Scale 2 Compositional Visual Part Discovery & Constellation Matching ---- */

void vision_field_init(VisionField *vf, size_t width, size_t height, size_t channels, Card *card) {
    memset(vf, 0, sizeof *vf);
    vf->width = width, vf->height = height, vf->channels = channels ? channels : 1;
    vf->patch_sz = QUAD_N; /* 4x4 oriented edge patch */
    vf->stride = PAIR_N;   /* stride 2 overlapping tiling */
    vf->grid_dim = QUAD_N; /* 4x4 coarse spatial constellation grid */
    vf->card = card;
    size_t dim = vf->patch_sz * vf->patch_sz * ORI_COUNT;
    wave_cavity_init(&vf->part_cav, dim, 0, card);
}

void vision_field_free(VisionField *vf) {
    wave_cavity_free(&vf->part_cav);
    memset(vf, 0, sizeof *vf);
}

static bool extract_edge_patch(const EdgeField *ef, size_t r0, size_t c0, size_t psz, WavePair *out) {
    size_t peak = 0, energy = 0, k = 0;
    for (size_t dr = 0; dr < psz; dr++) {
        for (size_t dc = 0; dc < psz; dc++) {
            size_t idx = (r0 + dr) * ef->width + (c0 + dc);
            size_t vals[ORI_COUNT] = {ef->gx[idx], ef->gy[idx], ef->gd1[idx], ef->gd2[idx]};
            for (size_t o = 0; o < ORI_COUNT; o++) {
                if (vals[o] > peak) peak = vals[o];
                energy += vals[o];
                out[k++] = wp_fore(vals[o]);
            }
        }
    }
    if (!peak || energy < ef->edge_thresh * psz) return false;
    /* Divisive contrast normalization (scale-invariant V1 edge part representation!). */
    size_t scale = ((size_t)1 << CHAR_BIT) - 1;
    for (size_t i = 0; i < k; i++) out[i] = wp_fore((out[i].fore * scale) / peak);
    return true;
}

void vision_field_learn_parts(VisionField *vf, const size_t *frames, size_t n_frames) {
    if (!n_frames) return;
    size_t fsz = vf->width * vf->height * vf->channels;
    size_t psz = vf->patch_sz, st = vf->stride, dim = vf->part_cav.dim;
    EdgeField ef;
    edge_field_init(&ef, vf->width, vf->height, vf->channels);
    WavePair *patch = nought(dim, sizeof *patch);

    /* Self-calibrate patch stress threshold from active inter-patch dispersion (zero hardcoded thresholds!). */
    if (!vf->stress_thresh) {
        size_t cal_cap = SPAN_PLACES, cal_n = 0;
        WavePair *cal = nought(cal_cap * dim, sizeof *cal);
        for (size_t fi = 0; fi < n_frames && cal_n < cal_cap; fi++) {
            vision_extract_edges(frames + fi * fsz, vf->width, vf->height, vf->channels, vf->card, &ef);
            for (size_t r = 1; r + psz + 1 <= vf->height && cal_n < cal_cap; r += st) {
                for (size_t c = 1; c + psz + 1 <= vf->width && cal_n < cal_cap; c += st) {
                    if (extract_edge_patch(&ef, r, c, psz, cal + cal_n * dim)) cal_n++;
                }
            }
        }
        unsigned __int128 dsum = 0;
        size_t pairs = 0;
        for (size_t i = 0; i < cal_n; i++) {
            for (size_t j = i + 1; j < cal_n; j++) {
                size_t d = 0;
                for (size_t k = 0; k < dim; k++) d += wp_dist(cal[i * dim + k], cal[j * dim + k]);
                dsum += d, pairs++;
            }
        }
        size_t mean_d = pairs ? (size_t)(dsum / pairs) : (size_t)1 << CHAR_BIT;
        /* 5/8 of inter-patch dispersion -> ~40-100 crisp reusable stroke/curve/corner parts! */
        vf->stress_thresh = (mean_d >> 1) + (mean_d >> TRI_N);
        if (!vf->stress_thresh) vf->stress_thresh = 1;
        free(cal);
    }

    for (size_t fi = 0; fi < n_frames; fi++) {
        vision_extract_edges(frames + fi * fsz, vf->width, vf->height, vf->channels, vf->card, &ef);
        for (size_t r = 1; r + psz + 1 <= vf->height; r += st) {
            for (size_t c = 1; c + psz + 1 <= vf->width; c += st) {
                if (extract_edge_patch(&ef, r, c, psz, patch)) {
                    (void)wave_cavity_absorb(&vf->part_cav, patch, NULL, vf->stress_thresh, NULL);
                }
            }
        }
    }
    free(patch);
    edge_field_free(&ef);
}

void vision_field_encode(VisionField *vf, const size_t *frame, PartConstellation *out) {
    memset(out, 0, sizeof *out);
    if (!vf->part_cav.n_modes) return;
    size_t psz = vf->patch_sz, st = vf->stride, dim = vf->part_cav.dim;
    EdgeField ef;
    edge_field_init(&ef, vf->width, vf->height, vf->channels);
    vision_extract_edges(frame, vf->width, vf->height, vf->channels, vf->card, &ef);
    out->n_end = ef.n_end, out->n_corner = ef.n_corner, out->n_t = ef.n_t, out->n_x = ef.n_x;

    WavePair *patch = nought(dim, sizeof *patch);
    size_t *heats = nought(vf->part_cav.n_modes, sizeof *heats);
    for (size_t r = 1; r + psz + 1 <= vf->height; r += st) {
        for (size_t c = 1; c + psz + 1 <= vf->width; c += st) {
            if (!extract_edge_patch(&ef, r, c, psz, patch)) continue;
            wave_cavity_scan(&vf->part_cav, patch, NULL, heats);
            size_t bk = 0, bh = NONE;
            for (size_t k = 0; k < vf->part_cav.n_modes; k++)
                if (heats[k] < bh) bh = heats[k], bk = k;
            size_t gr = ((r + (psz >> 1)) * vf->grid_dim) / vf->height;
            size_t gc = ((c + (psz >> 1)) * vf->grid_dim) / vf->width;
            if (gr >= vf->grid_dim) gr = vf->grid_dim - 1;
            if (gc >= vf->grid_dim) gc = vf->grid_dim - 1;
            if (out->len == out->cap) {
                out->cap = room_past(out->len + 1);
                out->toks = resized(out->toks, out->cap, sizeof *out->toks);
            }
            out->toks[out->len++] = (PartToken){.part_id = bk, .gr = gr, .gc = gc};
        }
    }
    free(heats), free(patch);
    edge_field_free(&ef);
}

void part_constellation_free(PartConstellation *pc) {
    free(pc->toks);
    memset(pc, 0, sizeof *pc);
}

size_t vision_constellation_match(const PartConstellation *a, const PartConstellation *b) {
    if (!a->len || !b->len) return 0;
    size_t hit_ab = 0, hit_ba = 0;
    for (size_t i = 0; i < a->len; i++) {
        size_t best = 0;
        for (size_t j = 0; j < b->len; j++) {
            if (a->toks[i].part_id != b->toks[j].part_id) continue;
            size_t dr = t_udiff(a->toks[i].gr, b->toks[j].gr);
            size_t dc = t_udiff(a->toks[i].gc, b->toks[j].gc);
            size_t d = dr > dc ? dr : dc;
            if (!d) { best = TRI_N; break; }
            if (d == 1 && PAIR_N > best) best = PAIR_N;
        }
        hit_ab += best;
    }
    for (size_t j = 0; j < b->len; j++) {
        size_t best = 0;
        for (size_t i = 0; i < a->len; i++) {
            if (b->toks[j].part_id != a->toks[i].part_id) continue;
            size_t dr = t_udiff(b->toks[j].gr, a->toks[i].gr);
            size_t dc = t_udiff(b->toks[j].gc, a->toks[i].gc);
            size_t d = dr > dc ? dr : dc;
            if (!d) { best = TRI_N; break; }
            if (d == 1 && PAIR_N > best) best = PAIR_N;
        }
        hit_ba += best;
    }
    size_t scale = (size_t)1 << (CHAR_BIT + (CHAR_BIT >> 1));
    return (size_t)(((unsigned __int128)(hit_ab + hit_ba) * scale) / ((a->len + b->len) * TRI_N));
}

/* ==========================================================================================================================
 * 3. Multi-Scale Proper-Time Audio <-> Text Bridge (SeqTower + Vocal Tract + Exact Integer Monotonic DP Warping)
 * ========================================================================================================================== */

void cross_bridge_init(CrossBridge *B, Card *card) {
    memset(B, 0, sizeof *B);
    seq_tower_init(&B->text, (size_t)'\n');
    holon_speech2_init(&B->audio, card);
    B->pause_rms = NONE;
}

void cross_bridge_free(CrossBridge *B) {
    for (size_t v = 0; v < B->t2a_vcap; v++) free(B->t2a[v]);
    free(B->t2a), free(B->t2a_len), free(B->t2a_cap_e), free(B->t2a_tot);
    free(B->dwell_sum), free(B->dwell_cnt);
    seq_tower_free(&B->text);
    holon_speech2_free(&B->audio);
    memset(B, 0, sizeof *B);
}

static void bridge_ensure_t2a(CrossBridge *B, size_t need_v) {
    if (need_v <= B->t2a_vcap) return;
    size_t old = B->t2a_vcap, cap = room_past(need_v);
    B->t2a = resized(B->t2a, cap, sizeof *B->t2a);
    B->t2a_len = resized(B->t2a_len, cap, sizeof *B->t2a_len);
    B->t2a_cap_e = resized(B->t2a_cap_e, cap, sizeof *B->t2a_cap_e);
    B->t2a_tot = resized(B->t2a_tot, cap, sizeof *B->t2a_tot);
    B->dwell_sum = resized(B->dwell_sum, cap, sizeof *B->dwell_sum);
    B->dwell_cnt = resized(B->dwell_cnt, cap, sizeof *B->dwell_cnt);
    memset(B->t2a + old, 0, (cap - old) * sizeof *B->t2a);
    memset(B->t2a_len + old, 0, (cap - old) * sizeof *B->t2a_len);
    memset(B->t2a_cap_e + old, 0, (cap - old) * sizeof *B->t2a_cap_e);
    memset(B->t2a_tot + old, 0, (cap - old) * sizeof *B->t2a_tot);
    memset(B->dwell_sum + old, 0, (cap - old) * sizeof *B->dwell_sum);
    memset(B->dwell_cnt + old, 0, (cap - old) * sizeof *B->dwell_cnt);
    B->t2a_vcap = cap;
}

static void bridge_t2a_add(CrossBridge *B, size_t v, size_t mk, size_t w) {
    bridge_ensure_t2a(B, v + 1);
    WaveSparse **arr = &B->t2a[v];
    size_t *len = &B->t2a_len[v], *cap = &B->t2a_cap_e[v];
    B->t2a_tot[v] = t_sum(B->t2a_tot[v], w, "bridge t2a total");
    for (size_t i = 0; i < *len; i++) {
        if ((*arr)[i].key == mk) { (*arr)[i].w = t_sum((*arr)[i].w, w, "bridge t2a weight"); return; }
    }
    if (*len == *cap) {
        size_t ncap = room_past(*len + 1);
        *arr = resized(*arr, ncap, sizeof **arr);
        *cap = ncap;
    }
    (*arr)[(*len)++] = (WaveSparse){.key = mk, .w = w};
}

static size_t bridge_t2a_get(const CrossBridge *B, size_t v, size_t mk) {
    if (v >= B->t2a_vcap) return 0;
    for (size_t i = 0; i < B->t2a_len[v]; i++)
        if (B->t2a[v][i].key == mk) return B->t2a[v][i].w;
    return 0;
}

static void bridge_snap_s0(WavePortCavity *s0, const size_t *txt, size_t n_txt, size_t **out_off, size_t **out_verts) {
    wave_port_reset(s0);
    size_t *off = nought(n_txt + 1, sizeof *off);
    size_t vlen = 0, vcap = 0, *verts = NULL;
    for (size_t pos = 0; pos < n_txt; pos++) {
        (void)wave_port_step(s0, txt[pos], false);
        off[pos] = vlen;
        for (size_t i = 0; i < s0->act_len; i++) {
            size_t v = s0->act[i];
            if (!v) continue;
            if (vlen == vcap) vcap = room_past(vlen + 1), verts = resized(verts, vcap, sizeof *verts);
            verts[vlen++] = v;
        }
    }
    off[n_txt] = vlen;
    *out_off = off, *out_verts = verts;
}

void cross_bridge_feed_audio(CrossBridge *B, const size_t *pcm, size_t n_pcm) {
    if (!n_pcm) return;
    bool first = !B->audio.fast.stress_thresh;
    wave_ingest(&B->audio.fast, pcm, n_pcm);
    /* Calibrate stress to 5/8 dispersion after first utterance so modes stay dense (~350-600) yet formant-sharp! */
    if (first && B->audio.fast.stress_thresh) {
        B->audio.fast.stress_thresh += (B->audio.fast.stress_thresh >> PAIR_N);
    }
}

void cross_bridge_pair_energy(CrossBridge *B, const size_t *pcm, size_t n_pcm, const size_t *txt, size_t n_txt) {
    if (!n_pcm || !n_txt || !B->audio.fast.cavity.n_modes || !B->audio.fast.packet_len) return;
    /* Ingest utterance transcript into multi-scale SeqTower (with newline record delimiter). */
    size_t *tline = nought(n_txt + 1, sizeof *tline);
    memcpy(tline, txt, n_txt * sizeof *txt);
    tline[n_txt] = B->text.rec_sym;
    seq_tower_ingest(&B->text, tline, n_txt + 1, false);
    free(tline);

    size_t n_pack = n_pcm / B->audio.fast.packet_len;
    if (!n_pack) return;
    size_t *m_seq = nought(n_pack, sizeof *m_seq);
    size_t *rms_seq = nought(n_pack, sizeof *rms_seq);
    n_pack = wave_map_continuous_modes(&B->audio.fast, pcm, n_pcm, m_seq, rms_seq);
    if (!n_pack) { free(m_seq), free(rms_seq); return; }

    wave_port_reset(&B->audio.slow);
    unsigned __int128 rsum = 0;
    size_t best_on_i = 0, best_on_r = 0;
    for (size_t t = 0; t < n_pack; t++) {
        rsum += rms_seq[t];
        if (rms_seq[t] < B->pause_rms) B->pause_rms = rms_seq[t], B->pause_mode = m_seq[t];
        bool lm = holon_rod_step(&B->audio.rod, rms_seq[t]);
        if (lm && rms_seq[t] > best_on_r && t > OCT_N) best_on_r = rms_seq[t], best_on_i = t;
        (void)wave_port_step(&B->audio.slow, m_seq[t], true);
    }
    if (!B->audio.seed_len && n_pack >= OCT_N) {
        B->audio.seed_len = OCT_N;
        B->audio.seed_modes = resized(B->audio.seed_modes, OCT_N, sizeof *B->audio.seed_modes);
        size_t s0 = best_on_i >= OCT_N ? best_on_i - OCT_N : 0;
        for (size_t i = 0; i < OCT_N; i++) B->audio.seed_modes[i] = m_seq[s0 + i];
    }

    size_t *pos_off = NULL, *pos_verts = NULL;
    bridge_snap_s0(&B->text.s0, txt, n_txt, &pos_off, &pos_verts);

    size_t r_floor = (size_t)(rsum / n_pack) >> PAIR_N;
    size_t *ecum = nought(n_pack, sizeof *ecum);
    size_t etot = 0, n_act = 0;
    for (size_t t = 0; t < n_pack; t++) {
        size_t act = rms_seq[t] > r_floor ? rms_seq[t] - r_floor : 0;
        if (act) n_act++;
        etot = t_sum(etot, act, "bridge proper-time energy");
        ecum[t] = etot;
    }
    B->total_active_pkts = t_sum(B->total_active_pkts, n_act, "bridge active pkts");
    B->total_text_chars = t_sum(B->total_text_chars, n_txt, "bridge text chars");

    if (etot > 0) {
        bridge_ensure_t2a(B, B->text.s0.n_v);
        for (size_t t = 0; t < n_pack; t++) {
            if (rms_seq[t] <= r_floor && (!ecum[t] || ecum[t] >= etot)) continue;
            size_t pos = (size_t)(((unsigned __int128)ecum[t] * (n_txt - 1)) / etot);
            size_t pos_c = pos + 1 < n_txt ? pos + 1 : n_txt - 1;
            for (size_t vi = pos_off[pos_c]; vi < pos_off[pos_c + 1]; vi++) {
                size_t v = pos_verts[vi], dep = B->text.s0.v_depth[v];
                bridge_t2a_add(B, v, m_seq[t], dep ? dep : 1);
            }
        }
    }
    free(ecum), free(pos_off), free(pos_verts), free(m_seq), free(rms_seq);
}

static size_t bridge_pkt_char_score(const CrossBridge *B, size_t mk, const size_t *pos_off, const size_t *pos_verts,
                                    size_t pos, size_t n_txt) {
    size_t pos_c = pos + 1 < n_txt ? pos + 1 : n_txt - 1;
    size_t unit = B->audio.fast.unit;
    unsigned __int128 num = 0, den = 0;
    for (size_t vi = pos_off[pos_c]; vi < pos_off[pos_c + 1]; vi++) {
        size_t v = pos_verts[vi];
        if (v >= B->t2a_vcap || !B->t2a_tot[v]) continue;
        size_t dep = B->text.s0.v_depth[v];
        size_t sw = (size_t)1 << (dep < OCT_N ? dep : OCT_N);
        size_t w = bridge_t2a_get(B, v, mk);
        num += ((unsigned __int128)w * unit * sw) / B->t2a_tot[v];
        den += sw;
    }
    return den ? (size_t)((num * unit) / den) : 0;
}

/* Exact integer causal monotonic DP aligning active acoustic packets [t0..t1] to transcript chars [0..L-1]. */
static size_t bridge_monotonic_align(const CrossBridge *B, const size_t *m_seq, size_t t0, size_t t1,
                                     const size_t *pos_off, const size_t *pos_verts, size_t L, size_t *out_path) {
    size_t T_act = t1 - t0 + 1;
    if (!T_act || !L) return 0;
    size_t *dp_prev = nought(L, sizeof *dp_prev);
    size_t *dp_cur = nought(L, sizeof *dp_cur);
    bool *bp = out_path ? nought(T_act * L, sizeof *bp) : NULL;

    /* At t = 0 only pos = 0 is reachable (valid causal start of utterance!). */
    for (size_t p = 0; p < L; p++) dp_prev[p] = 0;
    dp_prev[0] = bridge_pkt_char_score(B, m_seq[t0], pos_off, pos_verts, 0, L) + 1;

    for (size_t ti = 1; ti < T_act; ti++) {
        size_t mk = m_seq[t0 + ti];
        size_t max_p = ti < L ? ti : L - 1;
        size_t rem_t = T_act - 1 - ti;
        size_t min_p = L > rem_t + 1 ? L - 1 - rem_t : 0;
        memset(dp_cur, 0, L * sizeof *dp_cur);
        for (size_t p = min_p; p <= max_p; p++) {
            size_t sc = bridge_pkt_char_score(B, mk, pos_off, pos_verts, p, L) + 1;
            size_t stay = dp_prev[p];
            size_t adv = p > 0 ? dp_prev[p - 1] : 0;
            if (!stay && !adv) continue;
            if (adv > stay) {
                dp_cur[p] = adv + sc;
                if (bp) bp[ti * L + p] = true;
            } else {
                dp_cur[p] = stay + sc;
            }
        }
        memcpy(dp_prev, dp_cur, L * sizeof *dp_prev);
    }
    size_t best_tot = dp_prev[L - 1];
    if (out_path && bp) {
        size_t p = L - 1;
        for (size_t ti = T_act; ti > 0; ti--) {
            size_t idx = ti - 1;
            out_path[idx] = p;
            if (idx > 0 && bp[idx * L + p] && p > 0) p--;
        }
    }
    free(bp), free(dp_cur), free(dp_prev);
    return best_tot / T_act;
}

void cross_bridge_refine_monotonic(CrossBridge *B, const size_t *const *pcms, const size_t *n_pcms,
                                   const size_t *const *txts, const size_t *n_txts, size_t n_utts) {
    if (!n_utts || !B->audio.fast.cavity.n_modes || !B->audio.fast.packet_len) return;
    /* Accumulate refined t2a and per-vertex dwell statistics in a fresh snapshot using current t2a as DP scorer! */
    CrossBridge tmp;
    memset(&tmp, 0, sizeof tmp);
    bridge_ensure_t2a(&tmp, B->text.s0.n_v);

    for (size_t u = 0; u < n_utts; u++) {
        size_t n_pack = n_pcms[u] / B->audio.fast.packet_len;
        if (!n_pack || !n_txts[u]) continue;
        size_t *m_seq = nought(n_pack, sizeof *m_seq);
        size_t *rms_seq = nought(n_pack, sizeof *rms_seq);
        n_pack = wave_map_continuous_modes(&B->audio.fast, pcms[u], n_pcms[u], m_seq, rms_seq);
        if (!n_pack) { free(m_seq), free(rms_seq); continue; }

        unsigned __int128 rsum = 0;
        for (size_t t = 0; t < n_pack; t++) rsum += rms_seq[t];
        size_t r_floor = (size_t)(rsum / n_pack) >> PAIR_N;
        size_t t0 = 0, t1 = n_pack - 1;
        while (t0 < t1 && rms_seq[t0] <= r_floor) t0++;
        while (t1 > t0 && rms_seq[t1] <= r_floor) t1--;
        size_t T_act = t1 - t0 + 1;

        if (T_act >= n_txts[u]) {
            size_t *pos_off = NULL, *pos_verts = NULL;
            bridge_snap_s0(&B->text.s0, txts[u], n_txts[u], &pos_off, &pos_verts);
            size_t *path = nought(T_act, sizeof *path);
            (void)bridge_monotonic_align(B, m_seq, t0, t1, pos_off, pos_verts, n_txts[u], path);

            size_t *char_pkts = nought(n_txts[u], sizeof *char_pkts);
            for (size_t ti = 0; ti < T_act; ti++) {
                size_t pos = path[ti];
                char_pkts[pos]++;
                size_t pos_c = pos + 1 < n_txts[u] ? pos + 1 : n_txts[u] - 1;
                for (size_t vi = pos_off[pos_c]; vi < pos_off[pos_c + 1]; vi++) {
                    size_t v = pos_verts[vi], dep = B->text.s0.v_depth[v];
                    bridge_t2a_add(&tmp, v, m_seq[t0 + ti], dep ? dep : 1);
                }
            }
            for (size_t pos = 0; pos < n_txts[u]; pos++) {
                size_t pos_c = pos + 1 < n_txts[u] ? pos + 1 : n_txts[u] - 1;
                for (size_t vi = pos_off[pos_c]; vi < pos_off[pos_c + 1]; vi++) {
                    size_t v = pos_verts[vi];
                    if (v < tmp.t2a_vcap) tmp.dwell_sum[v] += char_pkts[pos], tmp.dwell_cnt[v]++;
                }
            }
            free(char_pkts), free(path), free(pos_off), free(pos_verts);
        }
        free(m_seq), free(rms_seq);
    }

    for (size_t v = 0; v < B->t2a_vcap; v++) free(B->t2a[v]);
    free(B->t2a), free(B->t2a_len), free(B->t2a_cap_e), free(B->t2a_tot), free(B->dwell_sum), free(B->dwell_cnt);
    B->t2a = tmp.t2a, B->t2a_len = tmp.t2a_len, B->t2a_cap_e = tmp.t2a_cap_e, B->t2a_tot = tmp.t2a_tot;
    B->dwell_sum = tmp.dwell_sum, B->dwell_cnt = tmp.dwell_cnt, B->t2a_vcap = tmp.t2a_vcap;
}

size_t cross_bridge_score(CrossBridge *B, const size_t *pcm, size_t n_pcm, const size_t *txt, size_t n_txt) {
    if (!n_pcm || !n_txt || !B->audio.fast.cavity.n_modes || !B->audio.fast.packet_len) return 0;
    size_t n_pack = n_pcm / B->audio.fast.packet_len;
    if (!n_pack) return 0;
    size_t *m_seq = nought(n_pack, sizeof *m_seq);
    size_t *rms_seq = nought(n_pack, sizeof *rms_seq);
    n_pack = wave_map_continuous_modes(&B->audio.fast, pcm, n_pcm, m_seq, rms_seq);
    if (!n_pack) { free(m_seq), free(rms_seq); return 0; }

    unsigned __int128 rsum = 0;
    for (size_t t = 0; t < n_pack; t++) rsum += rms_seq[t];
    size_t r_floor = (size_t)(rsum / n_pack) >> PAIR_N;
    size_t t0 = 0, t1 = n_pack - 1;
    while (t0 < t1 && rms_seq[t0] <= r_floor) t0++;
    while (t1 > t0 && rms_seq[t1] <= r_floor) t1--;

    size_t sc = 0;
    if (t1 >= t0 && (t1 - t0 + 1) >= n_txt) {
        size_t *pos_off = NULL, *pos_verts = NULL;
        bridge_snap_s0(&B->text.s0, txt, n_txt, &pos_off, &pos_verts);
        sc = bridge_monotonic_align(B, m_seq, t0, t1, pos_off, pos_verts, n_txt, NULL);
        free(pos_off), free(pos_verts);
    }
    free(m_seq), free(rms_seq);
    return sc;
}

size_t cross_bridge_generate(CrossBridge *B, const size_t *prompt, size_t n_prompt,
                             size_t *out_txt, size_t max_txt, size_t *out_pcm, size_t n_out_pcm) {
    if (!n_out_pcm || !B->audio.fast.cavity.n_modes || !B->audio.fast.packet_len) return 0;
    size_t plen = B->audio.fast.packet_len;
    size_t n_packs = (n_out_pcm + plen - 1) / plen;
    size_t def_ppc = B->total_text_chars ? (B->total_active_pkts + (B->total_text_chars >> 1)) / B->total_text_chars : QUAD_N;
    if (def_ppc < PAIR_N) def_ppc = PAIR_N;

    /* 1. Multi-scale SeqTower generates coherent grammatical text! */
    size_t target_chars = n_packs / def_ppc + OCT_N;
    if (target_chars > max_txt) target_chars = max_txt;
    size_t n_chars = seq_tower_generate(&B->text, prompt, n_prompt, out_txt, target_chars);
    if (!n_chars) return 0;

    /* 2. Snapshot Scale-0 text vertices & compute learned per-context dwell duration for every char position! */
    size_t *pos_off = NULL, *pos_verts = NULL;
    bridge_snap_s0(&B->text.s0, out_txt, n_chars, &pos_off, &pos_verts);

    size_t *pkt_to_char = nought(n_packs, sizeof *pkt_to_char);
    size_t cur_t = 0;
    size_t max_dw = OCT_N + QUAD_N;
    for (size_t pos = 0; pos < n_chars && cur_t < n_packs; pos++) {
        size_t pos_c = pos + 1 < n_chars ? pos + 1 : n_chars - 1;
        size_t dw_num = 0, dw_den = 0;
        for (size_t vi = pos_off[pos_c]; vi < pos_off[pos_c + 1]; vi++) {
            size_t v = pos_verts[vi];
            if (v >= B->t2a_vcap || !B->dwell_cnt[v]) continue;
            size_t dep = B->text.s0.v_depth[v];
            dw_num += (B->dwell_sum[v] * dep) / B->dwell_cnt[v];
            dw_den += dep;
        }
        size_t dw = dw_den ? dw_num / dw_den : def_ppc;
        if (dw < PAIR_N) dw = PAIR_N;
        if (dw > max_dw) dw = max_dw;
        for (size_t k = 0; k < dw && cur_t < n_packs; k++) pkt_to_char[cur_t++] = pos;
    }
    while (cur_t < n_packs) pkt_to_char[cur_t++] = n_chars - 1;

    /* 3. Constructively steer vocal-tract syllable cavity along refined monotonic t2a bridge! */
    wave_port_reset(&B->audio.slow);
    size_t cur_mode = 0;
    for (size_t i = 0; i < B->audio.seed_len; i++) {
        cur_mode = B->audio.seed_modes[i];
        (void)wave_port_step(&B->audio.slow, cur_mode, false);
    }
    size_t n_aud = B->audio.fast.cavity.n_modes, unit = B->audio.fast.unit;
    size_t *seq = nought(n_packs, sizeof *seq);
    size_t *cross_drive = nought(n_aud, sizeof *cross_drive);

    for (size_t t = 0; t < n_packs; t++) {
        size_t pos = pkt_to_char[t];
        size_t pos_c = pos + 1 < n_chars ? pos + 1 : n_chars - 1;
        memset(cross_drive, 0, n_aud * sizeof *cross_drive);
        size_t csum = 0;
        for (size_t vi = pos_off[pos_c]; vi < pos_off[pos_c + 1]; vi++) {
            size_t v = pos_verts[vi];
            if (v >= B->t2a_vcap || !B->t2a_tot[v]) continue;
            size_t dep = B->text.s0.v_depth[v];
            size_t sw = (size_t)1 << (dep < OCT_N ? dep : OCT_N);
            for (size_t j = 0; j < B->t2a_len[v]; j++) {
                size_t mk = B->t2a[v][j].key;
                if (mk >= n_aud) continue;
                size_t contrib = (size_t)(((unsigned __int128)B->t2a[v][j].w * unit * sw) / B->t2a_tot[v]);
                cross_drive[mk] = t_sum(cross_drive[mk], contrib, "bridge steering drive");
                csum = t_sum(csum, contrib, "bridge steering sum");
            }
        }
        wave_port_prepare_flow(&B->audio.slow);
        if (csum > 0) {
            for (size_t pi = 0; pi < B->audio.slow.n_ports; pi++) {
                size_t mk = B->audio.slow.port_sym[pi];
                size_t nc = mk < n_aud ? (size_t)(((unsigned __int128)cross_drive[mk] * unit) / csum) : 0;
                size_t base = B->audio.slow.flow_comb[pi];
                size_t prod = (size_t)(((unsigned __int128)(base + (unit >> PAIR_N)) * nc) / (unit >> 1));
                B->audio.slow.flow_comb[pi] = (base >> 1) + prod;
            }
        }
        size_t nxt_mode = wave_port_commit_free(&B->audio.slow);
        if (nxt_mode >= n_aud) nxt_mode = cur_mode;
        seq[t] = nxt_mode, cur_mode = nxt_mode;
    }

    wave_synth_mode_seq(&B->audio.fast, seq, n_packs, out_pcm, n_out_pcm);
    free(cross_drive), free(seq), free(pkt_to_char), free(pos_verts), free(pos_off);
    return n_chars;
}
