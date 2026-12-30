/* joint.h: Coupled-Joint Cayley Action, Chart-Equivariant Positional Move, and Bit-Plane/Linear
 * Algebra Organ (Epoch 2: Holon/Cayley, HNN/GroupKeys, NormalPhases, Mathematics/Unfolding).
 *
 * Bridges already-built algebraic modules into one BoundaryDuality-faithful Knower:
 *   1. Chart-equivariant positional moves (helical.move-is-identity-on-symbols: symbol-relabelling-
 *      invariant role/position copy, swap, and permutation maps over structured frames/tuples).
 *   2. Bijective & non-commuting Cayley actions + causal preconditions (actions.h + prerequisites.h).
 *   3. Exact bit-plane XOR / carry-tower & linear relation solvers (planes.h + relation.h).
 *
 * Opaque JointBody isolates internal tables so parallel tracks never conflict on header layout.
 * Zero floats, zero signed types, zero bare literals > 1, symmetric across hear/ask/say. */
#ifndef HOLARCHY_JOINT_H
#define HOLARCHY_JOINT_H

#include "holarchy/holarchy.h"

struct JointBody;
struct JointSnapBody;

typedef struct CoupledJoint {
    Holarchy *h;
    size_t kinds;
    size_t heard;
    size_t frames;
    size_t laws_perm;
    size_t laws_alu;
    size_t laws_action;
    size_t hits;
    size_t tries;
    bool enabled;
    bool settled;
    struct JointBody *body;
} CoupledJoint;

typedef struct JointSnap {
    struct JointSnapBody *body;
} JointSnap;

void joint_init(CoupledJoint *j, Holarchy *h, size_t kinds);
void joint_free(CoupledJoint *j);
void joint_reset(CoupledJoint *j);
void joint_weigh(CoupledJoint *j);
void joint_set_lane_binary(CoupledJoint *j, const bool *lane_binary, size_t n_places);
bool joint_is_binary(const CoupledJoint *j);
Knower joint_knower(CoupledJoint *j);
void joint_io(Io *io, CoupledJoint *j);

void joint_snap_take(const CoupledJoint *j, JointSnap *snap);
void joint_snap_restore(CoupledJoint *j, const JointSnap *snap);
void joint_snap_free(JointSnap *snap);

#endif
