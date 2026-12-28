/* joint.c: Epoch 2.0 contract stub for CoupledJoint (implemented in Track T2). */
#include "holarchy/joint.h"

#include <stdlib.h>

struct JointBody {
    size_t place;
};

struct JointSnapBody {
    size_t place;
};

static void joint_hear_cb(void *self, size_t sym) {
    CoupledJoint *j = self;
    (void)sym;
    if (j && j->enabled) j->heard++;
}

static void joint_follow_cb(void *self, size_t sym) {
    (void)self, (void)sym;
}

static void joint_heed_cb(void *self, size_t sym) {
    (void)self, (void)sym;
}

static void joint_rest_cb(void *self) {
    CoupledJoint *j = self;
    joint_reset(j);
}

static bool joint_says_cb(void *self, size_t *tilt, size_t n_sym, size_t *state) {
    (void)self, (void)tilt, (void)n_sym, (void)state;
    return false;
}

void joint_init(CoupledJoint *j, Holarchy *h, size_t kinds) {
    *j = (CoupledJoint){.h = h, .kinds = kinds, .enabled = true};
    j->body = nought(1, sizeof *j->body);
}

void joint_free(CoupledJoint *j) {
    if (!j) return;
    free(j->body);
    *j = (CoupledJoint){0};
}

void joint_reset(CoupledJoint *j) {
    if (!j || !j->body) return;
    j->body->place = 0;
}

void joint_weigh(CoupledJoint *j) {
    (void)j;
}

Knower joint_knower(CoupledJoint *j) {
    return (Knower){
        .self = j,
        .hear = joint_hear_cb,
        .follow = joint_follow_cb,
        .heed = joint_heed_cb,
        .rest = joint_rest_cb,
        .says = joint_says_cb,
    };
}

void joint_io(Io *io, CoupledJoint *j) {
    io_word(io, "joint");
    io_size(io, &j->kinds);
    io_size(io, &j->heard);
    io_size(io, &j->frames);
    io_size(io, &j->laws_perm);
    io_size(io, &j->laws_alu);
    io_size(io, &j->laws_action);
    io_size(io, &j->hits);
    io_size(io, &j->tries);
    io_bool(io, &j->enabled);
    io_bool(io, &j->settled);
}

void joint_snap_take(const CoupledJoint *j, JointSnap *snap) {
    *snap = (JointSnap){0};
    if (!j || !j->body) return;
    snap->body = nought(1, sizeof *snap->body);
    snap->body->place = j->body->place;
}

void joint_snap_restore(CoupledJoint *j, const JointSnap *snap) {
    if (!j || !j->body || !snap || !snap->body) return;
    j->body->place = snap->body->place;
}

void joint_snap_free(JointSnap *snap) {
    if (!snap) return;
    free(snap->body);
    *snap = (JointSnap){0};
}
