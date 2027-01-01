#!/usr/bin/env python3
"""Binding with nothing told: she points by the landmarks she finds and by what she has just echoed.

An exterior instrument beside Athena (research/RETURNS_OF_THREE_KINDS.md, sections 16 and 17), after
research/binding_paths.py, which was told where a line ends. Here nothing is told. It is a context model of the
classical kind with pointing added, for finding which counts bind; it is not a design.

The base: the cell economy (cells founded the second time they are heard, with their counts) and two unit knowers
(the unit begun, the unit before by its ports), at one door. Units are runs between the separators found.

Pointing. An echo is a run of three or more octets that repeats an earlier run; its source is where that earlier
run began. When an echo begins, the model looks back at where it came from and counts, for the frame it began at
(the last one, two or three octets before it), each way it could have been pointed to:

  a landmark   the source is where the last occurrence of a short context (one to three octets) ended:
               "what followed the last newline", "what followed the last `to `";
  an anchor    the source lies a fixed number of octets from the start or the end of the source of one of the two
               echoes before it, among those whose own sources lie after the place this frame was last stood at:
               "what stood four octets after the thing just named". An anchor's count is weighed against the times
               the model stood at the frame with such an echo to point from.

A way of pointing counted at least twice at a frame, and at an eighth or more of the times the model stood at
that frame, says, when the model stands there again, the octet it points to. It is heard at its own rate there (its
count over its standings) times what the door has learned to give pointing of that rate. A run once begun again says each next octet of itself.
Nothing says which frame points where, nor what a line is: the counts do.

    python3 research/binding_marks.py OUT --arms DIR [--data DATA] [--jobs J]

Four crossed tests, each two streams alike but for what one kind of line is taught to answer, each heard once and
in order, then read with nothing more learned by the share dealt to each candidate answer:

  lines     the crossed-convention streams of DIR (first.bin, last.bin): the giver or the receiver.
  two       two gifts in one line and a question about one of them, laid into the same background.
  code      two variables set, then a call naming them in either order: the first argument's value or the second's;
            the probes use variables and values never heard.
  sight     (with --data) two runs of rows of drawn digits, a mark, then one of them again: the first or the
            second; the probes use drawings never heard.
  sound     (with --data) the same with runs of samples of spoken digits.
  mixed     (with --mixed) the chosen tests laid in turn into one stream for each arm, in 64 pieces each, and
            every test's probes asked of the one learner.
  changed   (with --data) sight and sound, the run returning with every third octet moved one step: a point of the
            drawing turned, a sample one level up or down. With --near the model may also point by pools: an echo
            is three octets as heard before or, where there is none, three of the same pools as three heard before, a run begun again is followed through octets
            of the pool of the one pointed to and held through misses while they are fewer than half, and a
            pointing says, apart, any octet of the pool of the octet it points to. The pools are the
            periodic table's (research/periodic_table.py), learned from the stream's first 2^18 octets. With --gap
            an echo may also be three of the last four octets as heard before at the same spacing, one place
            passed over, and a run begun again is held through misses while they are fewer than half; a run held
            through a miss is heard at the door by the two octets before the place it began. With --span an echo is
            founded instead by agreement over a span: every recent place the last two octets stood (the last
            eight) is a source on trial, followed for eight octets and founded if it agreed in more places than it
            missed by two or more; and a pointing begins a run even where its first octet misses. The same, by
            saving: a source on trial is founded when what it would have saved, said at an even share with the
            door, passes the price of naming it among the sources tried at that place (at least one bit), and
            dropped when it has lost as much; a run begun again is released when what it has saved (the share
            dealt with it over the share without it) falls from its peak by more than the price of naming one run
            among those kept.
Logarithms are read in floating point, for reading only.
"""
import argparse
import collections
import json
import math
import re
from multiprocessing import Pool
from pathlib import Path

import morpheme_table as M

CAP, FRAMES, MARKS, REACH, NEAR, COPIES, SPAN, PAIRS = 16, 3, 3, 32, 64, 4, 8, 8
FILT = 3                                # the levels of the filtration: a half, a quarter, an eighth
KEEP_PRICE = math.log2(COPIES)          # the price of naming one run among those kept
KIND_SEED = 64                          # the last octets from which a new kind is founded


class Model:
    def __init__(self, seps, point=True, near=None, gap=False, hold=None, span=False, saving=False, keep=None,
                 begin_missed=True, learned=False, backoff=False, by_pointer=False, agreed_first=False, deepest=False,
                 deep_hold_only=False, kinds=False, hold_by_saving=False, door_by=None, return_kind=False,
                 priced=False, anchors_by=None, sure_runs=False, window=False, twofold=False, speak_by_saving=False,
                 ways_kept=False, copy_by_start=False, knowers_by_kind=False, by_distance=False, horizon=False,
                 hold_by_agreement=False, hold_backoff=False, hold_levels=False, self_account=False, offreach=False,
                 crossed=False, no_half=False, close=False, close_speak=False, close_by_kind=False, close_gate=False,
                 kinds_at_seps=False, filt=False, filt_levels=False, class_own=False, rkinds=False, filt_echoes=True,
                 kind_join=False, kinds_bigram=False):
        self.seps, self.point = seps, point
        self.near = near              # by octet, its pool (research/periodic_table.py), or None: octets alike by counts
        self.size = None if near is None else collections.Counter(near)
        self.gap = gap                # an echo may also be three of the last four octets as heard before
        self.span = span              # an echo may also be founded by agreement over a span
        self.saving = saving          # ... founded by what it saves against a price
        self.begin_missed = begin_missed   # under a span, a pointing begins a run even where its first octet misses
        self.learned = learned        # hold through a miss only where held runs begun there have agreed again
        self.held = {}                # (where a run began, misses so far) -> [agreed again, tried]
        self.backoff = backoff        # ... read at the longest of two octets, one or none with four records
        self.by_pointer = by_pointer  # ... kept by how sure the pointing that began the run was, not where it began
        self.agreed_first = agreed_first   # ... counted only of runs that have agreed at least once
        self.deep_hold_only = deep_hold_only   # ... but every frame speaks: only the record of holding deepens
        self.hold_by_saving = hold_by_saving   # the record of holding sums what held runs saved, not how often they agreed
        self.door_by = door_by        # the door's rate for pointing learned within the kind held, or at each frame
        self.rk_on = return_kind      # a kind of return held: 0, returns come back as heard; 1, they come back changed,
        self.rk, self.rkev = 0, 0.0   # changed when what held runs save gives a bit of evidence for the other
        self.priced = priced          # an echo is one only when the octets it returns cost the knowers alone (without
                                      # ("anchors": only to be pointed from; every return still teaches the ways)
        self.pend = None              # pointing or runs) more than naming its source among the places heard since
        self.tri_n = {}               # ("count": back at least twice as soon as its three octets come back on the whole)
        self.anchors_by = anchors_by  # anchors named by where they began ("the thing named after `(`"), not by how lately:
        self.began = {}               # one to three octets -> where the last echo begun after them began
        self.sure_runs = sure_runs    # a run is heard by how sure the pointing that began it was
        self.window = window          # the echoes pointed from: every one ended within reach, not the last six
        self.twofold = twofold        # two lists pointed from: every return, and the returns that carry information
        self.speak_by_saving = speak_by_saving   # a way speaks where what it saved passes the price of naming it
                                                 # (the octets of its run credited: 1 or 3; 0, the gate by count)
        self.wsave = {}               # (frame, way) -> what the octets it pointed to cost the plain knowers
        self.copy_by_start = copy_by_start   # a run is trusted as runs begun where it began have earned, missed or not
        self.knowers_by_kind = knowers_by_kind   # the cells' and units' trust learned within the kind held
        self.by_distance = by_distance   # anchors counted among the returns whose sources lie as far back
        self.hold_by_agreement = hold_by_agreement   # a held run's record kept also by how often it has agreed
        self.hold_backoff = hold_backoff   # ... read only once counted twice, else the record of where it began
        self.hold_levels = hold_levels     # records at every level, read at the finest counted twice (hlevels)
        self.crossed = crossed        # returns crossed backward: found, pointed to, and followed down
        self.no_half = no_half        # a run past half misses is kept while its own account holds it
        self.close_on = close         # close octets, learned from what runs met where they expected another
        self.subst, self.subst_n, self.hit_n = {}, {}, {}
        self.close_speak = close_speak   # ... and a run speaks them, by the counts
        self.close_by_kind = close_by_kind   # ... learned within the kind held
        self.close_gate = close_gate  # ... followed only where runs that followed them, begun there, went on to save
        self.crec = {}                # where a run began -> [what close-following runs saved after, times]
        self.becho = None             # the return crossed backward going on: [where it began, its first octet's source,
        self.bcopies = []             # length]; runs crossed backward: (where the next octet is, followed, missed, where
                                      # it began, what it has saved)
        self.offreach = offreach      # how far from its anchor a way may point grows from what has come true
        self.oreach = {}              # frame -> {binary places of the offset: ways counted twice there}
        self.self_account = self_account   # a run is also held through a miss while what it has saved, the miss
                                           # included, is above nothing: its own account beside the record of its place
        self.horizon = horizon        # a frame points only from returns that came back from no farther than its
        self.dh = {}                  # anchors have when right: frame -> {binary places of the distance: times}
        self.anchor = None
        self.ways_kept = ways_kept    # a way founded by count is kept while what it saved, heard among the rest, is not
        self.wkeep = {}               # below the price of naming it: (frame, way) -> what it saved while speaking
        self.pechoes = []
        self.elen = {}                # where an echo began -> (its source, its length), for those ended lately
        self.cost = []                # (log2 of how far back it lies); the echo on trial: [where it began, its source,
                                      # length, octets' cost, its ways]
        self.kinds_on = kinds         # kinds: classes of stretches founded by the octets they use, one held at a time
        self.kinds_at_seps = kinds_at_seps   # ... changed only at a separator
        self.filt = filt              # closeness as a learned filtration of nested classes of octets (rebuild)
        self.filt_levels = filt_levels   # ... followed at a level only where following at that level has paid
        self.class_own = class_own    # ... and only while the run's own account is in credit
        self.filt_echoes = filt_echoes   # returns founded by agreement at a coarser level
        self.rkinds_on = rkinds       # kinds founded by which returns hold (rk_step), naming where runs begin
        self.kind_join = kind_join    # kinds joined where keeping them apart does not pay (join_kinds)
        self.kinds_bigram = kinds_bigram   # a kind speaks an octet by the octet before it too (kshare)
        self.kpairs = []              # for each kind: (pairs -> count, octet -> [times followed, distinct followers])
        self.kgone, self.k2gone = {}, {}
        self.next_join = 1 << 12
        self.k2s, self.kind2, self.kev2 = [], None, {}
        self.recent2, self.rcount2 = [], {}
        self.cls = [list(range(256)) for _ in range(FILT + 1)]
        self.next_rebuild = 1 << 12   # rebuilt each time what has been heard doubles
        self.cechoes = []             # returns of one class at a coarser level: [where it began, its source, length]
        self.kinds = []               # each kind's counts of octets, and their total
        self.kind = None              # the kind held
        self.kev = {}                 # evidence since the last change, for each other kind, and for a new one (-1)
        self.recent = bytearray()     # the last octets heard, from which a new kind is founded
        self.rcount = {}              # ... and their counts
        self.deepest = deepest        # frames deepen: only the deepest with a speaking way speaks, and a run's record
                                      # of holding is kept at the longest frame stood at twice
        self.keep_by_saving = saving if keep is None else keep   # a run kept by what it has saved
        self.pairs = {}               # two octets -> the last places they stood
        self.trials = []              # alignments on trial: [where it began, where its source began, agreed, missed]
        self.hold = (near is not None or gap or span) if hold is None else hold   # a run begun again is held through
                                                                                   # misses
                                                                          # while they are fewer than half
        self.U, self.tot = [1] * 256, 256
        self.nodes, self.root = {}, {}
        self.R, self.N = {}, {}
        self.tabs = {"begun": {}, "ported": {}}
        self.cands = {"begun": {}, "ported": {}}
        self.counts, self.words = {}, 0
        self.S = bytearray()          # all that was heard, and a probe's octets after it
        self.cur = bytearray()
        self.prev_name = b""
        self.last = {}                # a short context -> (where it last ended, where it ended before that)
        self.tri = {}                 # three octets -> where they last began
        self.tries = {}               # a frame -> the times stood at it
        self.ways = {}                # a frame -> {a way of pointing: its count}
        self.speak = {}               # a frame -> the ways counted twice or more and an eighth of its standings (a dict,
                                      # so that they are heard in the order they were founded and every run repeats)
        self.echoes = []              # the last echoes: [where it began, where its source began, its length]
        self.gechoes = []             # the last echoes that passed over a place, kept apart
        self.copies = []              # runs begun again: (where the next octet of the source is, octets followed,
                                      # octets missed)
        self.undo = None
        self.bits, self.heard = 0.0, 0
        self.trace = None             # for reading only: each step's sayers, pointings and live echoes, when a list

    def rate(self, key):
        return (self.R.get(key, 0.0) + 1.0) / (self.N.get(key, 0.0) + 2.0)

    def since(self, f, t, echoes=None):
        """The echoes that ended lately and whose sources lie after the place this frame was last stood at."""
        e = self.last.get(f)
        hz = (e[1] or 0) if e and e[0] == t else 0
        return [x for x in (self.echoes if echoes is None else echoes)
                if x[0] + x[2] <= t and t - (x[0] + x[2]) <= NEAR and x[1] >= hz]

    def standings(self, f, key):
        """The times stood at the frame with something for this way to point from."""
        if key[0] in ("m", "gm", "rm", "cm"):
            return self.tries.get(f, 0)
        if key[0] == "pe":
            return self.tries.get((f, "p", key[1]) + tuple(key[4:]), 0)
        if len(key) > 4:                                # an anchor counted among returns from as far back
            return self.tries.get((f, key[1], key[4]), 0)
        if key[0] in ("a", "ga"):
            return self.tries.get((f, "a", key[1]), 0)
        return self.tries.get((f, key[1]), 0)

    def alive(self, f, t):
        """The echoes that ended lately, whose sources lie after the place this frame was last stood at, each with
        the octets before it that name it (it is the last echo begun after them)."""
        e = self.last.get(f)
        hz = (e[1] or 0) if e and e[0] == t else 0
        S, out = self.S, []
        for te, (q, L) in self.elen.items():
            if te + L <= t and t - (te + L) <= NEAR and q >= hz:
                for d in range(1, MARKS + 1):
                    if te >= d:
                        g = bytes(S[te - d:te])
                        if self.began.get(g) == te:
                            out.append((g, te, q, L))
        return out

    def pointed(self, key, t, live, f=None):
        """Where a way of pointing points now, or None."""
        if key[0] == "rm":                              # what stood before the last occurrence of the context
            e = self.last.get(key[1])
            if not e:
                return None
            end = e[0] if e[0] < t else e[1]
            if end is None:
                return None
            at = end - len(key[1]) - 1
            return at if 0 <= at < t else None
        if key[0] in ("a", "ga"):
            te = self.began.get(key[1])
            if te is None or te not in self.elen:
                return None
            q, L = self.elen[te]
            e = self.last.get(f)
            hz = (e[1] or 0) if e and e[0] == t else 0
            if not (te + L <= t and t - (te + L) <= NEAR and q >= hz):
                return None
            at = (q if key[2] == "s" else q + L) + key[3]
            return at if 0 <= at < t else None
        if key[0] in ("m", "gm", "cm"):
            e = self.last.get(key[1])
            if not e:
                return None
            at = e[0] if e[0] < t else e[1]          # where it last ended before now
            return at if at is not None and at < t else None
        idx, kind, off = key[1], key[2], key[3]
        if key[0] == "pe":                              # from the returns that carry information
            live = self.since(f, t, self.pechoes)
        if len(key) > 4:                                # among the returns that came back from as far
            live = [x for x in live if (x[0] - x[1]).bit_length() == key[4]]
        if self.horizon:                                # from no farther than this frame's anchors have lain
            live = self.within(f, live)
        if len(live) < idx:
            return None
        e = live[-idx]
        self.anchor = e
        at = (e[1] if kind == "s" else e[1] + e[2]) + off
        return at if 0 <= at < t else None

    def within(self, f, live):
        """The live echoes whose sources lie no farther back than one binary place beyond the farthest the anchors of
        this frame's ways have lain, twice or more, when they pointed right; all of them before there is a record. The
        reach so grows by a place each time the farthest place allowed has come true twice."""
        rec = self.dh.get(f)
        if not rec:
            return live
        top = max((c for c, n in rec.items() if n >= 2), default=None)
        if top is None:
            return live
        return [x for x in live if (x[0] - x[1]).bit_length() <= top + 1]

    def step(self, b, learn):
        S = self.S
        t = len(S)
        path = []
        d = 1
        while d <= t and d <= CAP:
            node = self.nodes.get(bytes(S[t - d:]))
            if node is None:
                break
            path.append(node)
            d += 1
        deepest = d - 1
        says = []
        plain = None
        dd = 0
        for node in path:
            dd += 1
            nn = node[0]
            if nn:
                key = (dd, nn.bit_length()) if not self.knowers_by_kind else (dd, nn.bit_length(), self.kind)
                says.append((key, self.rate(key), node[1].get(b, 0) / nn))
        pre = bytes(self.cur)
        ukeys = {"begun": pre, "ported": (self.prev_name, pre)}
        for u, k in ukeys.items():
            ent = self.tabs[u].get(k)
            if ent is not None:
                key = (u, ent[0].bit_length()) if not self.knowers_by_kind else (u, ent[0].bit_length(), self.kind)
                says.append((key, self.rate(key), ent[1].get(b, 0) / ent[0]))
        frames = [bytes(S[t - d:]) for d in range(1, FRAMES + 1) if t >= d]
        starts = []
        bstarts = []
        bsaid = []
        missed = []
        said = []
        begun = {}                                      # where a run begins -> the eighths of the best pointing there
        lives = []
        plives = []
        dlives = []
        points = []
        pdetail = []
        if self.point:
            spoken = False                               # deepest first: only the deepest frame with a way that speaks
            for f in (frames[::-1] if self.deepest and not self.deep_hold_only else frames):
                live = self.since(f, t)
                if self.horizon:
                    live = self.within(f, live)
                lives.append((f, len(live)))
                if self.by_distance:
                    dlives.append((f, "", [(x[0] - x[1]).bit_length() for x in live]))
                if self.twofold:
                    pl = self.since(f, t, self.pechoes)
                    if self.horizon:
                        pl = self.within(f, pl)
                    plives.append((f, len(pl)))
                    if self.by_distance:
                        dlives.append((f, "p", [(x[0] - x[1]).bit_length() for x in pl]))
                sp = self.speak.get(f)
                if spoken:
                    continue
                if sp and self.deepest and not self.deep_hold_only:
                    spoken = True
                if not sp:
                    continue
                ways = self.ways[f]
                best = {}                               # one say for each place pointed to: its best-counted way
                bestk = {}
                for key in list(sp):
                    hcount = ways[key]
                    tr = self.standings(f, key)
                    if tr < hcount:
                        tr = hcount
                    if not self.pays(f, key, hcount, tr):
                        sp.pop(key, None)
                        continue
                    self.anchor = None
                    at = self.pointed(key, t, live, f)
                    if at is None:
                        continue
                    if self.horizon and learn and self.anchor is not None and S[at] == b:
                        c = self.anchor[0] - self.anchor[1]
                        rec = self.dh.setdefault(f, {})
                        rec[c.bit_length()] = rec.get(c.bit_length(), 0) + 1
                    if self.trace is not None:
                        pdetail.append((f, key, hcount, tr, at, S[at]))
                    r = hcount / (tr + 1.0)
                    g = "r" if key[0] == "rm" else "c" if key[0] in ("cm", "ce") else key[0] in ("gm", "ge")
                    if best.get((at, g), 0.0) < r:
                        best[(at, g)] = r
                        bestk[(at, g)] = (f, key)
                for (at, g), r in best.items():         # its own rate here, times what the door gives such pointing
                    dk = ("point", int(r * 8), g)
                    if self.door_by == "kind":          # ... learned within the kind held
                        dk = dk + (self.kind,)
                    elif self.door_by == "frame":       # ... learned at this frame
                        dk = dk + (f,)
                    tgt = S[at]
                    points.append((dk, r, 1.0 if tgt == b else 0.0, bestk[(at, g)]))
                    alike = (self.near is not None and self.near[tgt] == self.near[b]) or \
                        (self.close_on and tgt != b and self.close(tgt, b, self.begun_at(t)) and
                         (not self.close_gate or self.close_paid((self.begun_at(t), self.level(tgt, b)) if self.filt_levels
                                                                 else self.begun_at(t))))
                    if self.near is not None:           # and, apart, any octet of the pointed octet's pool
                        c = self.near[tgt]
                        points.append((("pnear", int(r * 8)), r, 1.0 / self.size[c] if alike else 0.0, None))
                    if g == "r":                        # what stood before a context: a run crossed backward
                        if tgt == b and at >= 1:
                            bstarts.append(at - 1)
                    elif tgt == b or alike:
                        starts.append(at + 1)
                        begun[at + 1] = max(begun.get(at + 1, 0), int(r * 8))
                    elif self.span and self.begin_missed:
                        missed.append(at + 1)           # begun on a miss: agreement over the span will tell
                        begun[at + 1] = max(begun.get(at + 1, 0), int(r * 8))
            plain = len(says)
            for (at, j, miss, fr, cs, pk, sv) in self.copies:
                if at < t:                              # a run held through a miss is heard by where it began
                    dk = ("copy", min(j, 8), min(miss, 3), fr if miss or self.copy_by_start else None)
                    if self.sure_runs:                  # ... and by how sure the pointing that began it was
                        dk = dk + (sv,)
                    says.append((dk, self.rate(dk), self.run_says(S[at], b, pk > 0 if self.close_gate else True, fr)))
                    said.append((at, len(says) - 1))
                    if self.near is not None:
                        c = self.near[S[at]]
                        dn = ("cnear", min(j, 8), min(miss, 3), fr if miss else None)
                        says.append((dn, self.rate(dn), 1.0 / self.size[c] if self.near[b] == c else 0.0))
            for (at, j, miss, fr, cs) in self.bcopies:   # runs crossed backward, trusted apart
                if 0 <= at < t:
                    dk = ("bcopy", min(j, 8), min(miss, 3), fr)
                    says.append((dk, self.rate(dk), self.run_says(S[at], b, True, fr)))
                    bsaid.append((at, len(says) - 1))
        kb = (0, len(says)) if not self.knowers_by_kind else (0, len(says), self.kind)
        r0 = self.rate(kb)
        pts = [(dk, 2.0 * self.rate(dk) * r, own) for dk, r, own, _ in points]
        total = r0 + sum(r for _, r, _ in says) + sum(w for _, w, _ in pts)
        g = self.U[b] / self.tot
        p = (r0 * g + sum(r * own for _, r, own in says) + sum(w * own for _, w, own in pts)) / total
        if self.priced:                                 # what the octet costs the knowers alone, without pointing or runs
            ps = says if plain is None else says[:plain]
            pp = (r0 * g + sum(r * own for _, r, own in ps)) / (r0 + sum(r for _, r, _ in ps))
        if self.trace is not None:
            self.trace.append({"b": b, "p": p, "r0": r0, "g": g, "total": total, "says": says, "pts": pts,
                               "lives": lives, "pdetail": pdetail,
                               "echoes": [list(e) for e in self.echoes], "copies": list(self.copies)})
        csav = {}
        bsav = {}
        if self.keep_by_saving or self.hold_by_saving or self.rk_on:   # what each run saved here: with it over without
            for at, i in said:
                _, r, own = says[i]
                without = (p * total - r * own) / (total - r)
                csav[at] = math.log2(p / without) if without > 0 else 0.0
            for at, i in bsaid:
                _, r, own = says[i]
                without = (p * total - r * own) / (total - r)
                bsav[at] = math.log2(p / without) if without > 0 else 0.0
        if learn:
            self.bits -= math.log2(p)
            self.heard += 1
            self.R[kb] = self.R.get(kb, 0.0) + r0 * g / (total * p)
            self.N[kb] = self.N.get(kb, 0.0) + 1.0
            for key, r, own in says:
                self.R[key] = self.R.get(key, 0.0) + r * own / (total * p)
                self.N[key] = self.N.get(key, 0.0) + 1.0
            for dk, w, own in pts:                      # what pointing of this standing earned, and the times it spoke
                self.R[dk] = self.R.get(dk, 0.0) + w * own / (total * p)
                self.N[dk] = self.N.get(dk, 0.0) + 1.0
            if self.ways_kept:                          # what each way saved here: the share with it over without
                for (dk, w, own), (_, _, _, wk) in zip(pts, points):
                    if wk is not None and total > w:
                        without = (p * total - w * own) / (total - w)
                        if without > 0:
                            self.wkeep[wk] = self.wkeep.get(wk, 0.0) + math.log2(p / without)
            for node in path:
                node[0] += 1
                node[1][b] = node[1].get(b, 0) + 1
            self.U[b] += 1
            self.tot += 1
            nd = deepest + 1
            if t - nd >= 0 and nd <= CAP:
                cd = path[-1][2] if path else self.root
                key = S[t - nd]
                ent = cd.get(key)
                if ent is None:
                    ent = cd[key] = [0, {}]
                ent[0] += 1
                ent[1][b] = ent[1].get(b, 0) + 1
                if ent[0] > 1:
                    self.nodes[bytes(S[t - nd:])] = [ent[0], ent[1], {}]
                    del cd[key]
            for u, k in ukeys.items():
                ent = self.tabs[u].get(k)
                if ent is None:
                    c = self.cands[u].get(k)
                    if c is None:
                        self.cands[u][k] = {b: 1}
                    else:
                        c[b] = c.get(b, 0) + 1
                        self.tabs[u][k] = [2, c]
                        del self.cands[u][k]
                else:
                    ent[0] += 1
                    ent[1][b] = ent[1].get(b, 0) + 1
            if self.point:
                for f, n_live in lives:                 # stood at the frame; and with one, or two, echoes to point from
                    self.tries[f] = self.tries.get(f, 0) + 1
                    for idx in range(1, min(n_live, 2) + 1):
                        self.tries[(f, idx)] = self.tries.get((f, idx), 0) + 1
                    if self.twofold and not self.by_distance:
                        for pf, pn in plives:
                            if pf == f:
                                for idx in range(1, min(pn, 2) + 1):
                                    self.tries[(f, "p", idx)] = self.tries.get((f, "p", idx), 0) + 1
                    if self.by_distance:
                        for df, tag, cls in dlives:
                            if df == f:
                                for dc, cnt in collections.Counter(cls).items():
                                    for idx in range(1, min(cnt, 2) + 1):
                                        k = (f, "p", idx, dc) if tag else (f, idx, dc)
                                        self.tries[k] = self.tries.get(k, 0) + 1
                    if self.anchors_by in ("both", "only"):
                        for g, _, _, _ in self.alive(f, t):
                            self.tries[(f, "a", g)] = self.tries.get((f, "a", g), 0) + 1
        if self.kind_join and learn and t >= self.next_join:   # kinds joined each time what is heard doubles
            if self.kinds_on:
                self.join_kinds(self.kinds, self.kgone)
            if self.rkinds_on:
                self.join_kinds(self.k2s, self.k2gone)
            self.next_join *= 2
        if self.kinds_on:
            self.kind_step(b, learn)
        if self.rkinds_on:                              # which kind of return was right here: a run as heard, a run
            live = [c for c in self.copies if c[0] < t]   # of one class, a run crossed backward, runs that all missed,
            if any(S[c[0]] == b for c in live):         # or none
                sym = 0
            elif self.filt and any(self.level(S[c[0]], b) is not None for c in live):
                sym = 1
            elif any(0 <= c[0] < t and S[c[0]] == b for c in self.bcopies):
                sym = 2
            elif live or self.bcopies:
                sym = 3
            else:
                sym = 4
            if self.rkinds_on == "octet":               # ... with the octet heard
                sym = sym * 256 + b
            elif self.rkinds_on == "class":             # ... with its class at the filtration's coarsest level
                sym = sym * 256 + self.cls[FILT][b]
            self.rk_step(sym, learn)
        # the place moves on, learned or not; a probe's moves are undone after it
        log = self.undo
        if self.point:
            nxt = {}
            for (at, j, miss, fr, cs, pk, sv) in self.copies:
                if at >= t:
                    continue
                if self.keep_by_saving:                 # released when what it has saved falls from its peak by more
                    cs2 = cs + csav.get(at, 0.0)        # than the price of naming one run among those kept
                    pk2 = max(pk, cs2)
                    if cs2 < pk2 - KEEP_PRICE:
                        continue
                    old = nxt.get(at + 1)
                    if old is None or old[0] < j + 1:
                        nxt[at + 1] = (j + 1, miss + (S[at] != b), fr, cs2, pk2, sv)
                    continue
                if self.rk_on and miss and (j > miss or not self.agreed_first):
                    x = csav.get(at, 0.0)               # what a held run saved: for returns that come back changed
                    other = 1 - self.rk
                    self.rkev = max(0.0, self.rkev + (x if other == 1 else -x))
                    if self.rkev > 1.0:
                        self.rk, self.rkev = other, 0.0
                if self.learned and miss and learn and (j > miss or not self.agreed_first) and self.hold_by_saving:
                    hk = self.hkey(fr, miss, j - miss)  # what a held run saved here, summed where it began
                    ks = self.hlevels(fr, miss, j - miss) if self.hold_levels else \
                        ((hk, (fr, min(miss, 3))) if self.hold_backoff else (hk,))
                    for k2 in ks:
                        rec = self.held.get(k2)
                        if rec is None:
                            rec = self.held[k2] = [0.0, 0]
                        rec[0] += csav.get(at, 0.0)
                        rec[1] += 1
                elif self.learned and miss and learn and (j > miss or not self.agreed_first):
                    # a run held through a miss (that has agreed at least once): did it agree again here?
                    for L in ((2, 1, 0) if self.backoff else (2,)):
                        hk = (fr[len(fr) - L:] if L else b"", min(miss, 3))
                        rec = self.held.get(hk)
                        if rec is None:
                            rec = self.held[hk] = [0, 0]
                        rec[1] += 1
                        if S[at] == b:
                            rec[0] += 1
                if self.self_account:                   # what this run has saved, this octet included
                    cs = cs + csav.get(at, 0.0)
                if self.close_on and learn and S[at] == b and j > miss:
                    self.hit_n[self.ckey(b, fr)] = self.hit_n.get(self.ckey(b, fr), 0) + 1
                if self.close_on and learn and S[at] != b and j > miss:   # what came where this run's octet was
                    self.note_subst(S[at], b, fr)       # expected, in a run that has agreed
                if self.close_gate and learn and pk > 0:   # what runs that followed a close octet go on to save,
                    rec = self.crec.setdefault((fr, int(pk)) if self.filt_levels else fr, [0.0, 0])   # summed where
                                                        # they began (and, by levels, at the coarsest level they used)
                    rec[0] += csav.get(at, 0.0)
                    rec[1] += 1
                closed = False
                if S[at] == b or (self.near is not None and self.near[S[at]] == self.near[b]):
                    m2 = miss                           # followed: the same octet, or one of its pool
                elif self.filt_levels and S[at] != b and self.level(S[at], b) is not None and \
                        self.close_paid((fr, max(int(pk), self.level(S[at], b)))) and \
                        (not self.class_own or cs > 0.0):       # ... and, by its own account, while it is in credit
                    m2 = miss                           # ... or one of its class at a level that has paid here
                    closed = self.level(S[at], b)
                elif self.close_on and not self.filt_levels and self.close(S[at], b, fr) and \
                        (not self.close_gate or self.close_paid(fr)):
                    m2 = miss                           # ... or a close one, where following close ones has paid
                    closed = True
                elif self.hold and (not self.learned or self.tolerated(fr, miss + 1, j - miss)
                                    or (self.self_account and cs > 0.0)):
                    m2 = miss + 1                       # held through a miss, while misses are fewer than half
                else:
                    continue
                if 2 * m2 > j + 1 and not (self.no_half and self.self_account and cs > 0.0):
                    continue                            # misses past half, unless its own account still holds it
                old = nxt.get(at + 1)
                if old is None or old[0] < j + 1:       # (with the gate, pk counts the close octets followed)
                    npk = (max(pk, closed) if self.filt_levels else pk + 1) if closed and self.close_gate else pk
                    nxt[at + 1] = (j + 1, m2, fr, cs, npk, sv)
            fresh = [at for at in starts if at not in nxt]
            if self.anchors_by:                         # the runs begun by the surest pointing first
                fresh.sort(key=lambda a: -begun.get(a, 0))
            for at in fresh:                            # what began it: the two octets before it, or how sure the
                fr = ("by", begun.get(at, 0)) if self.by_pointer else self.begun_at(t)   # pointing was
                nxt[at] = (1, 0, fr, 0.0, 0.0, begun.get(at, 0))
            for at in missed:
                fr = ("by", begun.get(at, 0)) if self.by_pointer else self.begun_at(t)
                if at not in nxt and (not self.learned or self.tolerated(fr, 1, 0)):
                    nxt[at] = (1, 1, fr, 0.0, 0.0, begun.get(at, 0))
                    fresh.append(at)
            if len(nxt) > COPIES:                       # runs pointing has just begun are kept; then those missed least,
                keep = fresh[:COPIES]                   # then the longest (by saving, those that saved most)
                if self.keep_by_saving:
                    rest = sorted((a for a in nxt if a not in keep), key=lambda a: -nxt[a][3])
                else:
                    rest = sorted((a for a in nxt if a not in keep), key=lambda a: (2 * nxt[a][1] > nxt[a][0] // 2,
                                                                                    nxt[a][1], -nxt[a][0]))
                nxt = {a: nxt[a] for a in keep + rest[:COPIES - len(keep)]}
            self.copies = [(at, j, m, fr, cs, pk, sv) for at, (j, m, fr, cs, pk, sv) in nxt.items()]
            if self.crossed:                            # runs crossed backward: followed down, held as forward ones
                bn = {}
                for (at, j, miss, fr, cs) in self.bcopies:
                    if not 0 <= at < t:
                        continue
                    cs2 = cs + bsav.get(at, 0.0)
                    if learn and miss and j > miss and self.hold_by_saving:
                        rec = self.held.setdefault(self.hkey(fr, miss, j - miss), [0.0, 0])
                        rec[0] += bsav.get(at, 0.0)
                        rec[1] += 1
                    if self.close_on and learn and S[at] != b and j > miss:
                        self.note_subst(S[at], b, fr)
                    if S[at] == b or (self.close_on and not self.close_gate and self.close(S[at], b, fr)):
                        m2 = miss
                    elif self.tolerated(fr, miss + 1, j - miss) or (self.self_account and cs2 > 0.0):
                        m2 = miss + 1
                    else:
                        continue
                    if (2 * m2 > j + 1 and not (self.no_half and self.self_account and cs2 > 0.0)) or at < 1:
                        continue
                    if at - 1 not in bn or bn[at - 1][0] < j + 1:
                        bn[at - 1] = (j + 1, m2, fr, cs2)
                bfresh = []
                for at in bstarts:
                    if at not in bn:
                        bn[at] = (1, 0, ("b", self.begun_at(t)), 0.0)
                        bfresh.append(at)
                if len(bn) > COPIES:
                    keep = bfresh[:COPIES]
                    rest = sorted((a for a in bn if a not in keep), key=lambda a: (bn[a][1], -bn[a][0]))
                    bn = {a: bn[a] for a in keep + rest[:COPIES - len(keep)]}
                self.bcopies = [(a, j, m, fr, cs) for a, (j, m, fr, cs) in bn.items()]
        if b in self.seps:
            if self.cur:
                w = bytes(self.cur)
                if learn:
                    self.counts[w] = self.counts.get(w, 0) + 1
                    self.words += 1
                c = self.counts.get(w, 0)
                self.prev_name = w if c > self.words.bit_length() else (w[:1], w[-1:])
                self.cur = bytearray()
        else:
            self.cur.append(b)
        S.append(b)
        if self.priced:
            self.cost.append(-math.log2(pp))
        t += 1
        if self.point:
            for d in range(1, MARKS + 1):
                if t >= d:
                    c = bytes(S[t - d:])
                    old = self.last.get(c)
                    if log is not None:
                        log.append((self.last, c, old))
                    self.last[c] = (t, old[0] if old else None)
            if t >= 3:                                  # an echo: three octets as heard before, or else of the same pools
                g3 = bytes(S[t - 3:])
                q = self.tri.get(g3)
                if log is not None:
                    log.append((self.tri, g3, q))
                self.tri[g3] = t - 3
                if self.filt:                           # returns of one class at a coarser level, as heard before
                    if learn and t >= self.next_rebuild:
                        self.rebuild()
                        self.next_rebuild *= 2
                if self.filt and self.filt_echoes:
                    qc = None
                    for lv in range(1, FILT + 1):
                        c = self.cls[lv]
                        ck = ("c", lv, c[S[t - 3]], c[S[t - 2]], c[S[t - 1]])
                        qq = self.tri.get(ck)
                        if log is not None:
                            log.append((self.tri, ck, qq))
                        self.tri[ck] = t - 3
                        if qc is None and qq is not None and q is None:
                            qc = qq
                    if qc is not None:
                        ce = self.cechoes[-1] if self.cechoes else None
                        if ce is not None and ce[0] - ce[1] == (t - 3) - qc and ce[0] + ce[2] >= t - 4:
                            ce[2] = max(ce[2], t - ce[0])
                        else:
                            if learn:
                                self.count_ways(t - 3, qc, "c")
                            self.cechoes.append([t - 3, qc, 3])
                            if len(self.cechoes) > 6:
                                del self.cechoes[0]
                n3 = self.tri_n.get(g3, 0)              # the times these three octets were heard before
                if learn and self.priced:
                    self.tri_n[g3] = n3 + 1
                te = t - 3
                if self.near is not None:
                    n3 = (0,) + tuple(self.near[x] for x in S[t - 3:])
                    qn = self.tri.get(n3)
                    if log is not None:
                        log.append((self.tri, n3, qn))
                    self.tri[n3] = t - 3
                    if q is None:
                        q = qn
                if self.gap and t >= 4:                 # three of the last four as heard before, one place passed over
                    found = None
                    for k in range(4):
                        g4 = (1 + k,) + tuple(-1 if i == k else S[t - 4 + i] for i in range(4))
                        qg = self.tri.get(g4)
                        if log is not None:
                            log.append((self.tri, g4, qg))
                        self.tri[g4] = t - 4
                        if found is None and qg is not None:
                            found = qg
                    if q is None and found is not None:  # kept apart: its ways carry a tag, and no anchor counts from it
                        tg = t - 4
                        e = self.gechoes[-1] if self.gechoes else None
                        if e is not None and e[0] - e[1] == tg - found and e[0] + e[2] >= tg - 1:
                            e[2] = max(e[2], t - e[0])
                        else:
                            if learn:
                                self.count_ways(tg, found, "g")
                            self.gechoes.append([tg, found, 4])
                            if len(self.gechoes) > 6:
                                del self.gechoes[0]
                if self.span:
                    self.agree(t, learn, log, p)
                if q is not None:
                    e = self.echoes[-1] if self.echoes else None
                    pe = self.pend
                    if e is not None and e[0] - e[1] == te - q and e[0] + e[2] >= te - 1:
                        e[2] = max(e[2], t - e[0])      # the echo goes on
                        if self.anchors_by in ("both", "only") and e[0] in self.elen:
                            self.note(self.elen, e[0], (e[1], e[2]), log)
                    elif self.priced and not self.twofold:   # on trial until what it returns pays for naming its source
                        by_count = self.priced in ("count", "count-anchors")
                        anchors_only = self.priced in ("anchors", "count-anchors")
                        if pe is not None and pe[0] - pe[1] == te - q and pe[0] + pe[2] >= te - 1:
                            pe = [pe[0], pe[1], t - pe[0],
                                  min(pe[3], n3) if by_count else pe[3] + sum(self.cost[pe[0] + pe[2]:t]), pe[4]]
                        else:
                            pe = [te, q, 3, n3 if by_count else sum(self.cost[te:t]),
                                  self.ways_for(te, q) if learn else None]
                            if learn and anchors_only:  # every return teaches how pointing goes
                                self.add_ways(pe[4], pe[0])
                        if by_count:                    # back at least twice as soon as its rarest three octets
                            paid = 2 * (pe[0] - pe[1]) * pe[3] <= t     # come back on the whole
                        else:
                            paid = pe[3] >= math.log2(pe[0] - pe[1])
                        if paid:
                            if learn and not anchors_only:
                                self.add_ways(pe[4], pe[0])
                            self.echoes.append(pe[:3])
                            self.trim_echoes(t)
                            self.found(pe[0], pe[1], pe[2], t, log)
                            pe = None
                        self.pend = pe
                    else:
                        if learn:
                            self.count_ways(te, q)
                        self.echoes.append([te, q, 3])
                        self.trim_echoes(t)
                        self.found(te, q, 3, t, log)
                    if self.twofold:                    # beside them, the returns that carry information: on trial
                        pe = self.pend                  # until what they return costs the knowers more than naming
                        f0 = self.pechoes[-1] if self.pechoes else None   # their source among the places since
                        if f0 is not None and f0[0] - f0[1] == te - q and f0[0] + f0[2] >= te - 1:
                            f0[2] = max(f0[2], t - f0[0])
                        else:
                            if pe is not None and pe[0] - pe[1] == te - q and pe[0] + pe[2] >= te - 1:
                                pe = [pe[0], pe[1], t - pe[0], pe[3] + sum(self.cost[pe[0] + pe[2]:t]), None]
                            else:
                                pe = [te, q, 3, sum(self.cost[te:t]), None]
                            if pe[3] >= math.log2(pe[0] - pe[1]):
                                self.pechoes.append(pe[:3])
                                if len(self.pechoes) > 6:
                                    del self.pechoes[0]
                                pe = None
                            self.pend = pe
            if self.crossed and t >= 4:                 # a return crossed backward: the octets heard lately, read
                be = self.becho                         # back to front, as heard before
                if be is not None and be[0] + be[2] == t - 1 and be[1] - be[2] >= 0 and S[t - 1] == S[be[1] - be[2]]:
                    self.becho = [be[0], be[1], be[2] + 1]
                else:
                    qr = self.tri.get(bytes(S[t - 3:t][::-1]))
                    if qr is not None and qr + 2 < t - 3:
                        self.becho = [t - 3, qr + 2, 3]
                        if learn:
                            self.add_ways(self.rways(t - 3, qr + 2), t - 3)
                    else:
                        self.becho = None
        return p

    def rways(self, te, s0):
        """A return crossed backward began at te, its first octet heard before at s0: the ways it could have been
        pointed to, what stood before the last occurrence of a short context (one to three octets) beginning at s0 + 1."""
        S, found = self.S, []
        for d in range(1, MARKS + 1):
            if s0 + 1 + d <= te:
                c = bytes(S[s0 + 1:s0 + 1 + d])
                e = self.last.get(c)
                if e is not None:
                    end = e[0] if e[0] < te else e[1]
                    if end is not None and end - d == s0 + 1:
                        found.append(("rm", c))
        return [(bytes(S[te - d:te]), k) for d in range(1, FRAMES + 1) if te >= d for k in found]

    def ckey(self, x, fr=None):
        """Where closeness is counted: for the octet alone; within the kind held; or within the place a run began
        (its kind and the octet before it)."""
        if self.close_by_kind == "mark" and isinstance(fr, tuple) and len(fr) == 2 and isinstance(fr[1], bytes):
            return (fr[1][-1:], x)                  # the octet before where the run began, whatever kind is held
        if self.close_by_kind == "mark" and isinstance(fr, tuple) and len(fr) == 2 and fr[0] == "b":
            return ("b",) + self.ckey(x, fr[1])
        if self.close_by_kind == "place" and isinstance(fr, tuple) and len(fr) == 2 and isinstance(fr[1], bytes):
            return (fr[0], fr[1][-1:], x)
        if self.close_by_kind == "place" and isinstance(fr, tuple) and len(fr) == 2 and fr[0] == "b":
            return ("b",) + self.ckey(x, fr[1])[:-1] + (x,)
        if self.close_by_kind:
            return (self.kind, x)
        return x

    def run_says(self, x, b, spread=True, fr=None):
        """The share a run expecting x deals to b: all of it to x; or, speaking close octets, x and each octet close to
        it by the times runs expecting x met it, out of the times runs expecting x were heard (with the gate, only a
        run that has followed a close octet speaks so)."""
        if not self.close_speak or not spread:
            return 1.0 if x == b else 0.0
        kx = self.ckey(x, fr)
        n = self.hit_n.get(kx, 0) + self.subst_n.get(kx, 0)
        if n == 0:
            return 1.0 if x == b else 0.0
        if x == b:
            return (self.hit_n.get(kx, 0) + 1) / (n + 1)
        return self.subst.get((kx, self.ckey(b, fr)), 0) / (n + 1) if self.close(x, b, fr) else 0.0

    def rebuild(self):
        """The filtration: at each level, octets joined where one has taken at least a half (level one), a quarter
        (two) or an eighth (three) of the other's substitutions, twice or more; a level's classes are the joins
        connected, so each is a true class and each coarser level holds the finer."""
        for lv in range(1, FILT + 1):
            up = list(range(256))

            def root(a):
                while up[a] != a:
                    up[a] = up[up[a]]
                    a = up[a]
                return a
            for (x, y), n in self.subst.items():
                if isinstance(x, int) and n >= 2 and (1 << lv) * n >= self.subst_n.get(x, 0):
                    ra, rb = root(x), root(y)
                    if ra != rb:
                        up[max(ra, rb)] = min(ra, rb)
            self.cls[lv] = [root(a) for a in range(256)]

    def level(self, x, y):
        """The finest level of the filtration at which x and y are of one class, or None."""
        for lv in range(1, FILT + 1):
            if self.cls[lv][x] == self.cls[lv][y]:
                return lv
        return None

    def close(self, x, y, fr=None):
        """Whether y is close to x: put where x was expected, in runs that had agreed, twice or more and at least an
        eighth of the times x was missed (counts only); by kind, within the kind held; by place, where the run began;
        by the filtration, of one class at some level."""
        if self.filt:
            return x != y and self.level(x, y) is not None
        x, y = self.ckey(x, fr), self.ckey(y, fr)
        n = self.subst.get((x, y), 0)
        return n >= 2 and 8 * n >= self.subst_n.get(x, 0)

    def close_paid(self, fr):
        """Whether following close octets has paid for runs begun where this one began: what such runs went on to
        save, summed, is at least nothing; or there is no record yet."""
        rec = self.crec.get(fr)
        return rec is None or rec[0] >= 0.0

    def note_subst(self, x, y, fr=None):
        x, y = self.ckey(x, fr), self.ckey(y, fr)
        self.subst[(x, y)] = self.subst.get((x, y), 0) + 1
        self.subst_n[x] = self.subst_n.get(x, 0) + 1

    def off_ok(self, f, off, came=None):
        """Whether a way may point this far from its anchor: within REACH; or, growing, within one binary place beyond
        the farthest at which ways at this frame have been counted twice; or no farther than the anchor's own return
        came from (the distance from its source to where it came back)."""
        if self.offreach == "came":
            return came is not None and abs(off) <= came
        if not self.offreach:
            return -REACH <= off <= REACH
        rec = self.oreach.get(f)
        top = max(rec) if rec else 0
        if self.offreach == "from-reach":           # grown from the fixed reach, never below it
            top = max(top, REACH.bit_length() - 1)
        return abs(off).bit_length() <= top + 1

    def classed(self, live):
        """The live echoes to count anchors among: all of them; or, by distance, each set of those whose sources lie
        as far back (the same binary places of the distance), with that class."""
        if not self.by_distance:
            return [((), live)]
        out = {}
        for x in live:
            out.setdefault((x[0] - x[1]).bit_length(), []).append(x)
        return [((c,), g) for c, g in out.items()]

    def trim_echoes(self, t):
        """The last six echoes; or, in a window, every echo that ended within the reach of pointing."""
        if self.window:
            while self.echoes and self.echoes[0][0] + self.echoes[0][2] < t - NEAR and len(self.echoes) > 1:
                del self.echoes[0]
        elif len(self.echoes) > 6:
            del self.echoes[0]

    def note(self, table, key, val, log):
        if log is not None:
            log.append((table, key, table.get(key)))
        table[key] = val

    def found(self, te, q, L, t, log):
        """An echo founded: named by the octets before it, and kept while it is recent."""
        if self.anchors_by not in ("both", "only"):
            return
        self.note(self.elen, te, (q, L), log)
        for d in range(1, MARKS + 1):
            if te >= d:
                self.note(self.began, bytes(self.S[te - d:te]), te, log)
        for k in [k for k, (_, L2) in self.elen.items() if k + L2 < t - NEAR]:
            if log is not None:
                log.append((self.elen, k, self.elen[k]))
            del self.elen[k]

    def count_ways(self, te, q, tag=""):
        self.add_ways(self.ways_for(te, q, tag), te)

    def add_ways(self, pairs, te=None):
        for f, key in pairs:
            ways = self.ways.setdefault(f, {})
            h = ways[key] = ways.get(key, 0) + 1
            if self.offreach and h == 2 and key[0] in ("e", "ge", "pe", "a", "ga"):
                c = abs(key[3]).bit_length()                # the reach from an anchor grows as it comes true
                rec = self.oreach.setdefault(f, {})
                rec[c] = rec.get(c, 0) + 1
            if self.speak_by_saving and te is not None and te < len(self.cost):
                # what the run it begins returns: its first octet, or its first three, as the plain knowers heard them
                self.wsave[(f, key)] = self.wsave.get((f, key), 0.0) + sum(self.cost[te:te + self.speak_by_saving])
            if self.pays(f, key, h, self.standings(f, key)):
                self.speak.setdefault(f, {})[key] = True

    def pays(self, f, key, h, tr):
        """Whether a way speaks: counted twice, at an eighth or more of its standings; or, by saving, where what the
        runs it pointed to returned (their first three octets, as the plain knowers heard them), less what saying them
        at its rate costs on its right and wrong standings, passes the price of naming it among the ways at its frame."""
        if not self.speak_by_saving:
            if self.ways_kept and self.wkeep.get((f, key), 0.0) < -max(1.0, math.log2(len(self.ways[f]))):
                return False                            # it has cost more than naming it is worth: silent for good
            return h >= 2 and h * 8 >= tr
        tr = max(tr, h)
        r = h / (tr + 1.0)
        sav = self.wsave.get((f, key), 0.0) + h * math.log2(r) + (tr - h) * math.log2(1.0 - r)
        return sav >= max(1.0, math.log2(len(self.ways[f])))

    def ways_for(self, te, q, tag=""):
        """An echo began at te whose source began at q: count each way it could have been pointed to. Ways learned
        from an echo that passed over a place carry the tag "g" and are counted, and heard, apart."""
        S = self.S
        found, out = [], []
        for d in range(1, MARKS + 1):
            if q >= d:
                c = bytes(S[q - d:q])
                e = self.last.get(c)
                if e is not None and (e[0] if e[0] < te else e[1]) == q:
                    found.append((tag + "m", c))
        for d in range(1, FRAMES + 1):
            if te >= d:
                f = bytes(S[te - d:te])
                lf = self.last.get(f)
                hz = (lf[1] or 0) if lf and lf[0] == te else 0
                live = [x for x in self.echoes if x[0] + x[2] <= te and te - (x[0] + x[2]) <= NEAR and x[1] >= hz]
                if self.horizon:
                    live = self.within(f, live)
                mine = list(found)
                if self.anchors_by in ("both", "only"):   # from the echo last begun after these octets
                    for g, ae, aq, aL in self.alive(f, te):
                        for kind, base in (("s", aq), ("e", aq + aL)):
                            off = q - base
                            if self.off_ok(f, off, ae - aq):
                                mine.append((tag + "a", g, kind, off))
                if self.twofold:
                    plive = [x for x in self.pechoes if x[0] + x[2] <= te and te - (x[0] + x[2]) <= NEAR and x[1] >= hz]
                    if self.horizon:
                        plive = self.within(f, plive)
                    for cls, grp in self.classed(plive):
                        for idx in (1, 2):
                            if len(grp) >= idx:
                                e = grp[-idx]
                                for kind, base in (("s", e[1]), ("e", e[1] + e[2])):
                                    off = q - base
                                    if self.off_ok(f, off, e[0] - e[1]):
                                        mine.append(("pe", idx, kind, off) + cls)
                for cls, grp in self.classed(live) if self.anchors_by != "only" else ():
                    for idx in (1, 2):
                        if len(grp) >= idx:
                            e = grp[-idx]
                            for kind, base in (("s", e[1]), ("e", e[1] + e[2])):
                                off = q - base
                                if self.off_ok(f, off, e[0] - e[1]):
                                    mine.append((tag + "e", idx, kind, off) + cls)
                out.extend((f, key) for key in mine)
        return out

    def kind_step(self, b, learn):
        """The kind held. Each kind speaks its share of the octet (its counts, half an octet's count added to each),
        and a new kind would speak as the last KIND_SEED octets do. The evidence for every other kind, and for a new
        one, against the kind held is summed since the last change, and never taken below nought (what is not yet
        for another kind is not against it). Another kind is taken up when its evidence passes the price of naming one
        kind among those founded; a new one is founded from the last KIND_SEED octets when its evidence passes the
        price of founding, the binary places of the octets heard. Only the kind held learns."""
        log2 = math.log2
        if self.kind is None:
            self.kinds.append([[0] * 256, 0])
            self.kpairs.append(({}, {}))
            self.kind, self.kev = 0, {}
        while self.kind in self.kgone:
            self.kind = self.kgone[self.kind]
        a = self.S[-1] if self.S else None
        here = log2(self.kshare(self.kind, a, b))
        for i in range(len(self.kinds)):
            if i != self.kind and i not in self.kgone:
                self.kev[i] = max(0.0, self.kev.get(i, 0.0) + log2(self.kshare(i, a, b)) - here)
        rc = self.rcount
        new = log2((rc.get(b, 0) + 0.5) / (len(self.recent) + 128.0))
        self.kev[-1] = max(0.0, self.kev.get(-1, 0.0) + new - here)
        price = max(1.0, log2(len(self.kinds) - len(self.kgone)))
        best = max((i for i in self.kev if i >= 0 and i not in self.kgone), key=lambda i: self.kev[i], default=None)
        if self.kinds_at_seps and b not in self.seps:
            pass                                        # a stretch changes only where a unit ends
        elif best is not None and self.kev[best] > price:
            self.kind, self.kev = best, {}
        elif self.kev[-1] > max(1, len(self.S).bit_length()):
            c = [0] * 256
            for x in self.recent:
                c[x] += 1
            self.kinds.append([c, len(self.recent)])
            self.kpairs.append(({}, {}))
            if self.kinds_bigram:                   # ... and its pairs, from the same last octets
                for x, y in zip(self.recent, self.recent[1:]):
                    self.kpair_note(len(self.kinds) - 1, x, y)
            self.kind, self.kev = len(self.kinds) - 1, {}
        if learn:
            c = self.kinds[self.kind]
            c[0][b] += 1
            c[1] += 1
            if self.kinds_bigram and a is not None:
                self.kpair_note(self.kind, a, b)
        self.recent.append(b)
        rc[b] = rc.get(b, 0) + 1
        if len(self.recent) > KIND_SEED:
            x = self.recent.pop(0)
            rc[x] -= 1

    @staticmethod
    def join_kinds(kinds, gone):
        """Kinds joined where keeping them apart saves less than it costs: the code length saved by telling two apart
        (their counts each by their own shares, against both by the joined shares), against the price of the counts a
        kind carries (half a binary place for each octet it has heard, per doubling of what the two have heard). The
        cheapest such pair is joined first, and again, until none is left. A joined kind answers to the other."""
        def bits(c, n):
            return sum(x * math.log2(x / n) for x in c if x) if n else 0.0
        while True:
            act = [i for i in range(len(kinds)) if i not in gone and kinds[i][1] > 0]
            best = None
            for a in range(len(act)):
                for z in range(a + 1, len(act)):
                    i, j = act[a], act[z]
                    ci, ni = kinds[i]
                    cj, nj = kinds[j]
                    m = [x + y for x, y in zip(ci, cj)]
                    saving = bits(ci, ni) + bits(cj, nj) - bits(m, ni + nj)
                    cost = (sum(1 for x in m if x) - 1) / 2 * math.log2(ni + nj)
                    if saving < cost and (best is None or saving - cost < best[0]):
                        best = (saving - cost, i, j)
            if best is None:
                return
            _, i, j = best
            keep, lose = (i, j) if kinds[i][1] >= kinds[j][1] else (j, i)
            kinds[keep] = [[x + y for x, y in zip(kinds[keep][0], kinds[lose][0])], kinds[keep][1] + kinds[lose][1]]
            gone[lose] = keep

    def rk_step(self, sym, learn):
        """Kinds of returns: as kind_step, over the stream of which kind of return was right at each octet (five
        outcomes) in place of the octets."""
        log2, A = math.log2, (5 if self.rkinds_on is True else 5 * 256)
        if self.kind2 is None:
            self.k2s.append([[0] * A, 0])
            self.kind2, self.kev2 = 0, {}
        while self.kind2 in self.k2gone:
            self.kind2 = self.k2gone[self.kind2]
        c0, n0 = self.k2s[self.kind2]
        here = log2((c0[sym] + 0.5) / (n0 + A / 2))
        for i in range(len(self.k2s)):
            if i != self.kind2 and i not in self.k2gone:
                c, n = self.k2s[i]
                self.kev2[i] = max(0.0, self.kev2.get(i, 0.0) + log2((c[sym] + 0.5) / (n + A / 2)) - here)
        rc = self.rcount2
        new = log2((rc.get(sym, 0) + 0.5) / (len(self.recent2) + A / 2))
        self.kev2[-1] = max(0.0, self.kev2.get(-1, 0.0) + new - here)
        price = max(1.0, log2(len(self.k2s) - len(self.k2gone)))
        best = max((i for i in self.kev2 if i >= 0 and i not in self.k2gone), key=lambda i: self.kev2[i], default=None)
        if best is not None and self.kev2[best] > price:
            self.kind2, self.kev2 = best, {}
        elif self.kev2[-1] > max(1, len(self.S).bit_length()):
            c = [0] * A
            for x in self.recent2:
                c[x] += 1
            self.k2s.append([c, len(self.recent2)])
            self.kind2, self.kev2 = len(self.k2s) - 1, {}
        if learn:
            c = self.k2s[self.kind2]
            c[0][sym] += 1
            c[1] += 1
        self.recent2.append(sym)
        rc[sym] = rc.get(sym, 0) + 1
        if len(self.recent2) > KIND_SEED:
            x = self.recent2.pop(0)
            rc[x] -= 1

    def kshare(self, k, a, b):
        """The share kind k deals to octet b: by its counts of octets (half an octet's count added to each); or, by
        pairs, by its counts of b after a, falling back to its counts of octets as often as a has been followed by an
        octet new after it in this kind (counts only)."""
        c, n = self.kinds[k]
        uni = (c[b] + 0.5) / (n + 128.0)
        if not self.kinds_bigram or a is None:
            return uni
        pairs, succ = self.kpairs[k]
        e = succ.get(a)
        if e is None:
            return uni
        return (pairs.get((a, b), 0) + e[1] * uni) / (e[0] + e[1])

    def kpair_note(self, k, a, b):
        pairs, succ = self.kpairs[k]
        e = succ.setdefault(a, [0, 0])
        if (a, b) not in pairs:
            e[1] += 1
        pairs[(a, b)] = pairs.get((a, b), 0) + 1
        e[0] += 1

    def begun_at(self, t):
        """The place a run begins, named for its record of holding: the two octets before it, or (deepening) the
        longest frame before it, of up to FRAMES octets, that has been stood at twice; with kinds, and the kind held."""
        S = self.S
        if self.rk_on:
            return (self.rk, self.kind, bytes(S[t - 2:t]))
        if self.rkinds_on:                              # named by the kind of returns held
            return (("r", self.kind2), bytes(S[t - 2:t]))
        if self.kinds_on and not self.deepest:
            return (self.kind, bytes(S[t - 2:t]))
        if not self.deepest:
            return bytes(S[t - 2:t])
        best = bytes(S[t - 1:t])
        for d in range(2, FRAMES + 1):
            if t >= d and self.tries.get(bytes(S[t - d:t]), 0) >= 2:
                best = bytes(S[t - d:t])
        return best

    def hkey(self, fr, miss, agreed):
        """Where a held run's record is kept: where it began and its misses; by agreement, also how often it has
        agreed (by binary places)."""
        if self.hold_by_agreement and agreed is not None:
            return (fr, min(miss, 3), agreed.bit_length())
        return (fr, min(miss, 3))

    def hlevels(self, fr, miss, agreed):
        """A held run's records, coarse to fine: by its misses alone; with the kind held; with the octet before where
        it began; with the two (where it began, as before); and with how often it has agreed."""
        m = min(miss, 3)
        kind, oc = (fr[0], fr[1]) if isinstance(fr, tuple) and len(fr) == 2 else (None, fr)
        if self.hold_levels == "agreed":        # the run's own agreement kept at every level; only where it began backs off
            a = agreed.bit_length() if agreed is not None else None
            return [("L", m, a), ("L", m, a, kind), ("L", m, a, kind, oc[-1:]), (fr, m, a)]
        keys = [("L", m), ("L", m, kind), ("L", m, kind, oc[-1:]), (fr, m)]
        if agreed is not None:
            keys.append((fr, m, agreed.bit_length()))
        return keys

    def tolerated(self, fr, miss, agreed=None):
        if self.hold_levels:                        # the finest record counted twice; held where there is none
            for k in reversed(self.hlevels(fr, miss, agreed)):
                rec = self.held.get(k)
                if rec is not None and rec[1] >= 2:
                    return rec[0] >= 0.0
            return True
        if self.hold_by_saving:                     # held where held runs begun there have saved at least nothing
            rec = self.held.get(self.hkey(fr, miss, agreed))
            if self.hold_backoff and (rec is None or rec[1] < 2):   # by agreement, until counted twice: where it began
                rec = self.held.get((fr, min(miss, 3)))
            return rec is None or rec[0] >= 0.0
        return self.tolerated_by_count(fr, miss)

    def tolerated_by_count(self, fr, miss):
        """Whether runs begun where this one began, held through as many misses, have agreed again at least as often
        as not in what was heard (one agreeing and one not, before anything is heard, so that a run is held and the
        count begins)."""
        if self.backoff:                            # the longest place with a record of its own; else a shorter one
            for L in (2, 1, 0):
                rec = self.held.get((fr[len(fr) - L:] if L else b"", min(miss, 3)))
                if rec and rec[1] >= 4:
                    return 2 * (rec[0] + 1) >= rec[1] + 2
            return True
        rec = self.held.get((fr, min(miss, 3)))
        a, n = (rec if rec else (0, 0))
        return 2 * (a + 1) >= n + 2

    def agree(self, t, learn, log, p=None):
        """Agreement over a span. Every recent place the last two octets stood is a source on trial; each trial is
        followed octet by octet, and after SPAN octets it is founded as an echo if it agreed in more places than it
        missed by two or more, the one that agreed most where several began at one place. Its ways carry the tag
        "g" and no anchor counts from it."""
        S = self.S
        live, done = [], {}
        for c in self.trials:
            te, q, ag, mi, sav, price = c
            k = t - 1 - te
            if q + k >= te:
                continue
            hit = S[q + k] == S[t - 1]
            if hit:
                ag += 1
            else:
                mi += 1
            if self.saving:                             # said at an even share with the door: what it would have saved
                sav += math.log2((p + 1.0) / (2.0 * p)) if hit else -1.0
                if sav >= price and ag + mi >= 3:
                    if te not in done or done[te][2] < sav:
                        done[te] = (te, q, sav)
                elif sav >= -price and ag + mi < 2 * SPAN:
                    live.append([te, q, ag, mi, sav, price])
                continue
            if ag + mi >= SPAN:
                if ag - mi >= 2 and (te not in done or done[te][2] < ag):
                    done[te] = (te, q, ag)
            elif 2 * mi <= ag + mi + 1:
                live.append([te, q, ag, mi, sav, price])
        for te, q, ag in done.values():
            e = self.gechoes[-1] if self.gechoes else None
            if e is not None and e[0] - e[1] == te - q and e[0] + e[2] >= te - 1:
                e[2] = max(e[2], t - e[0])
                continue
            if any(x[0] - x[1] == te - q and x[0] + x[2] >= te for x in self.echoes):
                continue                             # an exact echo is there already
            if learn:
                self.add_ways(self.ways_for(te, q, "g"), te)
            self.gechoes.append([te, q, t - te])
            if len(self.gechoes) > 6:
                del self.gechoes[0]
        if t >= 2:
            k2 = bytes(S[t - 2:t])
            old = self.pairs.get(k2)
            offs = {c[0] - c[1] for c in live}
            new = [q for q in (old or ())[::-1] if (t - 2) - q not in offs]
            price = max(1.0, math.log2(len(new))) if new else 1.0   # the price of naming one source among those tried
            for q in new:
                live.append([t - 2, q, 2, 0, 0.0, price])
            if log is not None:
                log.append((self.pairs, k2, old))
            self.pairs[k2] = ((old or []) + [t - 2])[-PAIRS:]
        self.trials = live

    def read(self, prompt, answers):
        """The share dealt to each answer after the prompt, nothing learned, and the place put back."""
        mark = (len(self.S), bytes(self.cur), self.prev_name, [list(e) for e in self.echoes], list(self.copies),
                [list(e) for e in self.gechoes], [list(c) for c in self.trials],
                (self.kind, dict(self.kev), bytes(self.recent), dict(self.rcount), self.rk, self.rkev, self.pend,
                 [list(e) for e in self.pechoes], self.becho, list(self.bcopies), [list(e) for e in self.cechoes],
                 (self.kind2, dict(self.kev2), list(self.recent2), dict(self.rcount2))))
        self.undo = []
        for b in prompt:
            self.step(b, False)
        out = []
        for ans in answers:
            inner = (len(self.S), bytes(self.cur), self.prev_name, [list(e) for e in self.echoes], list(self.copies),
                     [list(e) for e in self.gechoes], [list(c) for c in self.trials],
                     (self.kind, dict(self.kev), bytes(self.recent), dict(self.rcount), self.rk, self.rkev, self.pend,
                      [list(e) for e in self.pechoes], self.becho, list(self.bcopies), [list(e) for e in self.cechoes],
                      (self.kind2, dict(self.kev2), list(self.recent2), dict(self.rcount2))), len(self.undo))
            p = 1.0
            for b in ans:
                p *= self.step(b, False)
            out.append(p)
            self.back(inner[:8], inner[8])
        self.back(mark, 0)
        self.undo = None
        return out

    def back(self, mark, upto):
        while len(self.undo) > upto:
            table, key, old = self.undo.pop()
            if old is None:
                table.pop(key, None)
            else:
                table[key] = old
        del self.S[mark[0]:]
        del self.cost[mark[0]:]
        self.cur, self.prev_name = bytearray(mark[1]), mark[2]
        self.echoes, self.copies = [list(e) for e in mark[3]], list(mark[4])
        self.gechoes = [list(e) for e in mark[5]]
        self.trials = [list(c) for c in mark[6]]
        if len(mark) > 7:
            self.kind, self.kev, self.recent = mark[7][0], dict(mark[7][1]), bytearray(mark[7][2])
            self.rcount = dict(mark[7][3])
            self.rk, self.rkev = mark[7][4], mark[7][5]
            if len(mark[7]) > 6:
                self.pend = mark[7][6]
            if len(mark[7]) > 7:
                self.pechoes = [list(e) for e in mark[7][7]]
            if len(mark[7]) > 9:
                self.becho, self.bcopies = mark[7][8], list(mark[7][9])
            if len(mark[7]) > 10:
                self.cechoes = [list(e) for e in mark[7][10]]
            if len(mark[7]) > 11:
                self.kind2, self.kev2 = mark[7][11][0], dict(mark[7][11][1])
                self.recent2, self.rcount2 = list(mark[7][11][2]), dict(mark[7][11][3])


# ---------------------------------------------------------------- the crossed tests

PATTERN = re.compile(rb"^(\w+) gave the (\w+) to (\w+)\. (.+) holder\(\2\)=(\w+)\n$")


def parts(raw):
    lines = raw.splitlines(keepends=True)
    taught = [m for line in lines if (m := PATTERN.fullmatch(line))]
    names = sorted({m[1] for m in taught} | {m[3] for m in taught})
    things = sorted({m[2] for m in taught})
    fillers = sorted({w for m in taught for w in m[4].split()})
    return lines, taught, names, things, fillers


def test_lines(arms):
    """The crossed-convention streams as they are."""
    a, b = (Path(arms) / "first.bin").read_bytes(), (Path(arms) / "last.bin").read_bytes()
    _, taught, names, things, fillers = parts(a)
    probes = []
    for m in taught:
        line = m[0]
        probes.append(("taught", line[:line.rindex(b"=") + 1], {"first": m[1] + b"\n", "last": m[3] + b"\n"}))
    for lag in (1, 63):
        for i, s in enumerate(names):
            r = names[(i + 1) % len(names)]
            thing = things[i % len(things)]
            tail = b" ".join(fillers[(i + j + 3) % len(fillers)] for j in range(lag))
            for g_, r_ in ((s, r), (r, s)):
                p = g_ + b" gave the " + thing + b" to " + r_ + b". " + tail + b" holder(" + thing + b")="
                if p not in a and p.split(b". ")[0] not in a:
                    probes.append((f"new, {lag} between", p, {"first": g_ + b"\n", "last": r_ + b"\n"}))
    return {"first": a, "last": b}, probes, ("first", "last")


def background(arms):
    raw = (Path(arms) / "first.bin").read_bytes()
    lines, taught, names, things, fillers = parts(raw)
    return [l for l in lines if not PATTERN.fullmatch(l)], names, things, fillers


def laid(bg, rows):
    """The rows laid into the background at even steps."""
    step = max(1, len(bg) // (len(rows) + 1))
    out = []
    k = 0
    for i, line in enumerate(bg):
        out.append(line)
        if i % step == step - 1 and k < len(rows):
            out.append(rows[k])
            k += 1
    out.extend(rows[k:])
    return b"".join(out)


def test_two(arms):
    """Two gifts in one line, and a question about one of them."""
    bg, names, things, fillers = background(arms)

    import itertools
    combos = [(q, xy, asked) for q in itertools.permutations(range(len(names)), 4)
              for xy in itertools.permutations(range(len(things)), 2) for asked in (0, 1)]

    def line(k):
        """The k-th line: four names, two things and the gift asked about, taken at a stride through every choice,
        so that in the lines taught no thing, name or position tells the answer."""
        (a, b, c, d), (xi, yi), asked = combos[(k * 7919) % len(combos)]
        g1, r1, g2, r2 = names[a], names[b], names[c], names[d]
        x, y = things[xi], things[yi]
        tail = b" ".join(fillers[(k * 3 + j) % len(fillers)] for j in range(1 + k % 5))
        p = (g1 + b" gave the " + x + b" to " + r1 + b". " + g2 + b" gave the " + y + b" to " + r2 + b". " + tail +
             b" holder(" + (x if asked == 0 else y) + b")=")
        return p, ((g1, r1), (g2, r2)), asked

    rows = {"first": [], "last": []}
    for k in range(224):
        p, pairs, asked = line(k)
        rows["first"].append(p + pairs[asked][0] + b"\n")
        rows["last"].append(p + pairs[asked][1] + b"\n")
    streams = {arm: laid(bg, rows[arm]) for arm in rows}
    probes = []
    for k in range(50000, 50064):
        p, pairs, asked = line(k)
        if True:
            if p in streams["first"]:
                continue
            probes.append((f"asked of the {'first' if asked == 0 else 'second'} gift", p,
                           {"first": pairs[asked][0] + b"\n", "last": pairs[asked][1] + b"\n",
                            "other first": pairs[1 - asked][0] + b"\n", "other last": pairs[1 - asked][1] + b"\n"}))
    return streams, probes, ("first", "last")


def test_far(arms):
    """Two gifts in one line, each thing described at length before the one it was given to, and a question about
    one of them: the receiver lies some fifty octets past the thing."""
    bg, names, things, fillers = background(arms)
    import itertools
    combos = [(q, xy, asked) for q in itertools.permutations(range(len(names)), 4)
              for xy in itertools.permutations(range(len(things)), 2) for asked in (0, 1)]
    desc = b", wrapped in old paper and tied with a long red string,"

    def line(k):
        (a, b, c, d), (xi, yi), asked = combos[(k * 7919) % len(combos)]
        g1, r1, g2, r2 = names[a], names[b], names[c], names[d]
        x, y = things[xi], things[yi]
        tail = b" ".join(fillers[(k * 3 + j) % len(fillers)] for j in range(1 + k % 5))
        p = (g1 + b" gave the " + x + desc + b" to " + r1 + b". " + g2 + b" gave the " + y + desc + b" to " + r2 +
             b". " + tail + b" holder(" + (x if asked == 0 else y) + b")=")
        return p, ((g1, r1), (g2, r2)), asked

    rows = {"first": [], "last": []}
    for k in range(224):
        p, pairs, asked = line(k)
        rows["first"].append(p + pairs[asked][0] + b"\n")
        rows["last"].append(p + pairs[asked][1] + b"\n")
    streams = {arm: laid(bg, rows[arm]) for arm in rows}
    probes = []
    for k in range(50000, 50064):
        p, pairs, asked = line(k)
        if p in streams["first"]:
            continue
        probes.append((f"asked of the {'first' if asked == 0 else 'second'} gift", p,
                       {"first": pairs[asked][0] + b"\n", "last": pairs[asked][1] + b"\n"}))
    return streams, probes, ("first", "last")


LETTERS = b"bcdfghjklmnpqrstvwxz"
VOWELS = b"aeiou"


def word(i):
    """A made name of four letters, the i-th of one well-mixed pool of ten thousand."""
    j = (i * 7919 + 104729) % 10000
    return bytes([LETTERS[j % 20], VOWELS[(j // 20) % 5], LETTERS[(j // 100) % 20], VOWELS[(j // 2000) % 5]])


def test_code(arms):
    """Two variables set and a call naming them in either order: the first argument's value or the second's."""
    bg, _, _, _ = background(arms)

    def line(i, salt):
        """Two made names and two made values at strides that share no step, so that no letter of one tells
        another, and the order of the call at a third."""
        base = salt * 100003
        u, v, a, c = word(base + 3 * i), word(base + 7 * i + 1), word(base + 11 * i + 2), word(base + 13 * i + 3)
        swap = ((i * 37) // 7) % 2 == 1
        x, y = ((v, c), (u, a)) if swap else ((u, a), (v, c))
        p = b"let " + u + b" = " + a + b"; let " + v + b" = " + c + b"; pick(" + x[0] + b", " + y[0] + b") -> "
        return p, x[1], y[1], swap

    rows = {"first": [], "last": []}
    for i in range(224):
        p, fa, la, _ = line(i, 1)
        if len({p[4:8], p[p.index(b"; let ") + 6:p.index(b"; let ") + 10], fa, la}) < 4:
            continue
        rows["first"].append(p + fa + b"\n")
        rows["last"].append(p + la + b"\n")
    streams = {arm: laid(bg, rows[arm]) for arm in rows}
    probes = []
    i = 500
    while len(probes) < 32 and i < 5000:
        p, fa, la, swap = line(i, 9)
        i += 1
        made = (p[4:8], p[p.index(b"; let ") + 6:p.index(b"; let ") + 10], fa, la)
        if len(set(made)) < 4 or any(w in streams["first"] for w in made):
            continue                       # every name and value of a probe is one never heard
        probes.append(("named in the order set" if not swap else "named in the other order", p,
                       {"first": fa + b"\n", "last": la + b"\n"}))
    return streams, probes, ("first", "last")


def glyph_pool(data, kind):
    """Runs from the senses, one of each and no two beginning alike. Sight: four rows of a drawn digit, each row's
    middle sixteen points as four octets of four. Sound: sixteen samples at a spoken digit's loudest place, cut to six
    bits. Colour: sixteen points of a photograph's middle row (CIFAR-10), two bits of each of red, green and blue."""
    import wave

    import numpy as np

    import periodic_table as P
    if kind == "color":
        import io

        from PIL import Image
        raw = (Path(data) / "athena-sensory-world-tube/cifar10-test/plain_text/test-00000-of-00001.parquet").read_bytes()
        sig, end, i, glyphs = b"\x89PNG\r\n\x1a\n", b"IEND\xaeB`\x82", 0, []
        while len(glyphs) < 6000:                   # the pictures read straight from the file, as the PNGs it holds
            a = raw.find(sig, i)
            b = raw.find(end, a) if a >= 0 else -1
            if b < 0:
                break
            i = b + 8
            try:
                im = Image.open(io.BytesIO(raw[a:i])).convert("RGB")
            except Exception:
                continue
            px = im.load()
            glyphs.append(bytes(128 + (px[x, 16][0] >> 6) * 16 + (px[x, 16][1] >> 6) * 4 + (px[x, 16][2] >> 6)
                                for x in range(8, 24)))
    if kind == "sight":
        ink, _ = P.mnist(Path(data) / "mnist", 6000)
        count = 6000

        def glyph(k):
            out = bytearray()
            for r in ink[k][10:14]:
                for j in range(8, 24, 4):
                    out.append(16 + int(r[j]) * 8 + int(r[j + 1]) * 4 + int(r[j + 2]) * 2 + int(r[j + 3]))
            return bytes(out)
    else:
        files = sorted((Path(data) / "fsdd/src/free-spoken-digit-dataset-master/recordings").glob("*.wav"))
        count = min(900, len(files))

        def glyph(k):
            w = wave.open(str(files[k]))
            x = np.frombuffer(w.readframes(w.getnframes()), dtype="<i2").astype(np.int64)
            i = int(np.argmax(np.abs(x[:len(x) - 16])))
            return bytes(int(64 + ((v >> 10) + 32)) & 127 | 64 for v in x[i:i + 16])

    if kind != "color":
        glyphs = [glyph(k) for k in range(count)]
    seen, pool = set(), []
    for g in glyphs:                      # one of each, and no two beginning alike
        if g[:3] not in seen:
            seen.add(g[:3])
            pool.append(g)
    return pool


def test_senses(data, kind, changed=False, reversed_=False):
    """Two runs from the senses (glyph_pool), a mark, then one of them again: as heard, changed, or crossed back to
    front (a drawing turned end to end, a sound played backward)."""
    pool = glyph_pool(data, kind)

    def change(g, o):
        """The run as it returns changed: every third octet moved one step, a point of the drawing turned or a
        sample one level up or down."""
        out = bytearray(g)
        for j in range(len(out)):
            if ((j + o) % 3 == 0) if changed != 2 else ((j + o) % 3 != 0):   # heavily: two octets of three
                v = out[j]
                if kind == "sight":
                    out[j] = 16 + ((v - 16) ^ (1 << ((j + o) % 4)))
                elif kind == "color":             # one step of one of its colours
                    out[j] = 128 + ((v - 128) ^ (1 << (2 * ((j + o) % 3))))
                else:
                    out[j] = v + 1 if ((j + o) % 2 == 0 and v < 127) or v <= 64 else v - 1
        return bytes(out)

    back = (lambda g, o: change(g, o)) if changed else (lambda g, o: g[::-1]) if reversed_ else (lambda g, o: g)
    third = len(pool) // 3
    taught, fresh, bg = pool[:third], pool[third:2 * third], pool[2 * third:]
    rows = {"first": [], "last": []}
    for i in range(min(112, len(taught) // 2)):
        a, c = taught[2 * i], taught[2 * i + 1]
        p = a + b"\xff" + c + b"\xfe"
        rows["first"].append(p + back(a, i % 3) + b"\xfd")
        rows["last"].append(p + back(c, i % 3) + b"\xfd")
    streams = {}
    for arm in rows:
        out = []
        for k, r in enumerate(rows[arm]):
            out.append(r)
            out.extend(bg[(3 * k + j) % len(bg)] + b"\xfb" for j in range(3))
        streams[arm] = b"".join(out)
    probes = []
    for i in range(min(32, len(fresh) // 2)):
        a, c = fresh[2 * i], fresh[2 * i + 1]
        if changed:
            probes.append((f"{kind}: runs never heard, returned changed" + (" in two of three" if changed == 2 else ""),
                           a + b"\xff" + c + b"\xfe",
                           {"first": change(a, (i + 1) % 3) + b"\xfd", "last": change(c, (i + 1) % 3) + b"\xfd"}))
        elif reversed_:
            probes.append((f"{kind}: runs never heard, returned reversed", a + b"\xff" + c + b"\xfe",
                           {"first": a[::-1] + b"\xfd", "last": c[::-1] + b"\xfd"}))
        else:
            probes.append((f"{kind}: runs never heard", a + b"\xff" + c + b"\xfe",
                           {"first": a + b"\xfd", "last": c + b"\xfd"}))
    return streams, probes, ("first", "last")


def test_naming(arms, data, kind="sight"):
    """Three made names and two drawings set between them, then one drawing asked again: the name set before it, or
    the name after. The probes use names and drawings never heard."""
    bg, _, _, _ = background(arms)
    pool = glyph_pool(data, kind)
    third = len(pool) // 3
    taught, fresh = pool[:third], pool[third:2 * third]

    def row(i, salt, glyphs):
        base = salt * 100019
        ns = (word(base + 3 * i), word(base + 7 * i + 1), word(base + 11 * i + 2))
        g1, g2 = glyphs[(2 * i) % len(glyphs)], glyphs[(2 * i + 1) % len(glyphs)]
        ask = ((i * 37) // 7) % 2
        p = ns[0] + b":" + g1 + b" " + ns[1] + b":" + g2 + b" " + ns[2] + b". which " + (g1, g2)[ask] + b" -> "
        return p, ns[ask], ns[ask + 1], ask, ns

    rows = {"first": [], "last": []}
    for i in range(224):
        p, fa, la, _, ns = row(i, 2, taught)
        if len(set(ns)) < 3:
            continue
        rows["first"].append(p + fa + b"\n")
        rows["last"].append(p + la + b"\n")
    streams = {arm: laid(bg, rows[arm]) for arm in rows}
    probes, i = [], 0
    while len(probes) < 32 and i < 5000:
        p, fa, la, ask, ns = row(i, 11, fresh)
        i += 1
        if len(set(ns)) < 3 or any(w in streams["first"] for w in ns):
            continue
        probes.append(("the first drawing asked" if ask == 0 else "the second drawing asked", p,
                       {"first": fa + b"\n", "last": la + b"\n"}))
    return streams, probes, ("first", "last")


def test_world(raw, limit):
    """A stretch of the world with nothing asked of it, the same in both arms: written Python, or word problems."""
    raw = raw[:limit]
    raw = raw[:raw.rfind(b"\n") + 1]
    return {"first": raw, "last": raw}, [], ("first", "last")


def test_mixed(tests):
    """All the tests at once: each arm's streams cut into 64 pieces at their own ends of line (or of record), and
    laid in turn into one stream, so that one learner hears text, code, drawings and voices together and is asked
    every test's probes."""
    ends = {"lines": b"\n", "two": b"\n", "code": b"\n", "naming": b"\n", "python": b"\n", "words": b"\n",
            "far": b"\n", "naming-sound": b"\n", "naming-color": b"\n"}
    streams, probes = {}, []
    for arm in ("first", "last"):
        pieces = []
        for name, (st, _, _) in tests.items():
            raw = st[arm]
            end = ends.get(name, b"\xfd")
            cut, n, out = [0], len(raw), []
            for k in range(1, 64):
                j = raw.find(end, k * n // 64)
                cut.append(j + 1 if j >= 0 else n)
            cut.append(n)
            pieces.append([raw[a:b] for a, b in zip(cut, cut[1:]) if b > a])
        mixed = []
        for k in range(max(len(x) for x in pieces)):
            for x in pieces:
                if k < len(x):
                    mixed.append(x[k])
        streams[arm] = b"".join(mixed)
    primers = {}
    for name, (st, _, _) in tests.items():               # the last three lines taught of each test, in each arm
        primers[name] = {}
        for arm in ("first", "last"):
            raw = st[arm]
            if name in ends:
                mark = b"pick(" if name == "code" else b"holder("
                rows = [ln + b"\n" for ln in raw.split(b"\n") if mark in ln]
            else:
                rows = [r + b"\xfd" for r in raw.split(b"\xfd") if b"\xfe" in r]
                rows = [r[r.rfind(b"\xfb") + 1:] for r in rows]
            primers[name][arm] = b"".join(rows[-3:])
    for name, (_, pr, _) in tests.items():
        probes.extend((f"{name}: {g}", prompt, ans, primers[name]) for g, prompt, ans in pr)
    return streams, probes, ("first", "last")


def run(job):
    global FRAMES
    name, arm, raw, probes, mode, frames, primed = job
    FRAMES = frames
    point = mode > 0
    head = raw[:1 << 18]
    try:
        groups, _ = M.octet_groups(head, len(head).bit_length())
        seps = set(M.separators(head, groups, len(head).bit_length()))
    except Exception:
        seps = set()
    near = None
    if mode in (2, 4):                     # octets alike are those her pools join (separators stand alone)
        near = list(range(256))
        for g in groups:
            mem = sorted(x for x in g if x not in seps)
            if len(mem) > 1:
                for x in mem:
                    near[x] = mem[0]
    m = Model(seps, point, near, gap=mode in (3, 4, 5), hold=False if mode in (5, 10, 12) else None,
              span=mode >= 6, saving=mode >= 7 and mode != 9,
              keep={7: True, 9: True}.get(mode, False), begin_missed=mode not in (11, 12),
              learned=mode in (13, 14, 15, 16, 17) or mode >= 19, backoff=mode == 14,
              by_pointer=mode == 15,
              agreed_first=mode in (16, 17) or mode >= 19, deepest=mode in (17, 18, 19),
              deep_hold_only=mode == 19,
              kinds=mode in (20, 21, 23, 24, 25, 26, 28) or 30 <= mode <= 39 or 41 <= mode <= 88, hold_by_saving=mode >= 21,
              door_by={23: "kind", 24: "frame", 25: "frame", 26: "frame", 28: "frame", 30: "frame", 31: "frame",
                       32: "frame", 33: "frame", 34: "frame", 35: "frame", 36: "frame", 37: "frame", 38: "frame",
                       39: "frame", 41: "frame", 42: "frame", 43: "frame", 44: "frame", 45: "frame", 46: "frame",
                       47: "frame", 48: "frame", 49: "frame", 50: "frame", 51: "frame", 52: "frame", 53: "frame",
                       54: "frame", 55: "frame", 56: "frame", 57: "frame", 58: "frame", 59: "frame", 60: "frame", 61: "frame", 62: "frame", 63: "frame", 64: "frame", 65: "frame", 66: "frame", 67: "frame", 68: "frame", 69: "frame",
                       70: "frame", 71: "frame", 72: "frame", 73: "frame", 74: "frame", 75: "frame", 76: "frame",
                       77: "frame", 78: "frame", 79: "frame", 80: "frame", 81: "frame", 82: "frame", 83: "frame",
                       84: "frame", 85: "frame", 86: "frame", 87: "frame", 88: "frame"}.get(mode),
              return_kind=mode == 25,
              priced={26: True, 27: True, 28: "anchors", 29: "anchors", 30: "count", 31: "count-anchors",
                      39: True, 40: True, 41: True, 42: True, 43: True, 44: True, 45: True, 46: True,
                      47: True, 48: True, 49: True, 50: True, 51: True, 52: True, 53: True, 54: True, 55: True,
                      56: True, 57: True, 58: True, 59: True, 60: True, 61: True, 62: True, 63: True, 64: True, 65: True, 66: True, 67: True, 68: True, 69: True, 70: True, 71: True, 72: True, 73: True, 74: True, 75: True, 76: True, 77: True, 78: True, 79: True, 80: True, 81: True, 82: True, 83: True, 84: True, 85: True, 86: True, 87: True, 88: True}.get(mode, False),
              anchors_by={32: "both", 33: "only", 34: "sure", 35: "only", 36: "sure", 38: "sure"}.get(mode),
              sure_runs=mode in (35, 36, 38), window=mode in (37, 38), twofold=mode in (39, 40) or 41 <= mode <= 88,
              speak_by_saving={41: 1, 43: 3}.get(mode, 0), ways_kept=mode in (42, 44) or 45 <= mode <= 88,
              copy_by_start=44 <= mode <= 88,
              knowers_by_kind=mode in (45, 47, 49, 51, 54, 56),
              by_distance=mode in (46, 47), horizon=mode in (48, 49) or 50 <= mode <= 88,
              hold_by_agreement=mode in (50, 51, 52, 57), hold_backoff=mode in (52, 57), self_account=57 <= mode <= 88,
              offreach={59: True, 60: "from-reach", 61: "came", 62: "came", 63: "came", 64: "came", 65: "came",
                        66: "came", 67: "came", 68: "came", 69: "came", 70: "came", 71: "came", 72: "came",
                        73: "came", 74: "came", 75: "came", 76: "came", 77: "came", 78: "came", 79: "came", 80: "came",
                        81: "came", 82: "came", 83: "came", 84: "came", 85: "came", 86: "came", 87: "came", 88: "came"}.get(mode, False),
              crossed=62 <= mode <= 88, no_half=mode == 63, close=64 <= mode <= 88,
              close_speak=mode in (65, 69, 88) or 70 <= mode <= 79,   # (80, 81: followed, not spoken)
              close_by_kind={66: True, 68: True, 70: True, 71: "place", 72: "mark", 73: True, 88: True}.get(mode, False),
              close_gate=67 <= mode <= 88, kinds_at_seps=mode == 73, filt=74 <= mode <= 87,
              filt_levels=75 <= mode <= 87, class_own=mode in (76, 77, 79, 81),
              rkinds={77: True, 82: True, 83: "octet", 84: "class", 86: "class"}.get(mode, False), kind_join=mode in (85, 86),
              kinds_bigram=mode in (87, 88),
              filt_echoes=mode not in (78, 79),
              hold_levels={53: True, 54: True, 55: "agreed", 56: "agreed"}.get(mode, False))
    for b in raw:
        m.step(b, True)
    rows = []
    for probe in probes:
        group, prompt, answers = probe[:3]
        if primed and len(probe) > 3:                    # the question heard after the last lines of its own stream
            prompt = probe[3][arm] + prompt
        keys = list(answers)
        rows.append((group, dict(zip(keys, m.read(prompt, [answers[k] for k in keys])))))
    ways = []
    if point:                              # the ways counted at the frames where the first probe's question ends
        end = probes[0][1]
        for d in range(1, FRAMES + 1):
            f = end[-d:]
            tr = m.tries.get(f, 0)
            for key, h in sorted(m.ways.get(f, {}).items(), key=lambda kv: -kv[1])[:3]:
                ways.append((h, tr, repr(f), repr(key)))
    pools = [] if near is None else sorted({tuple(x for x in range(256) if near[x] == c) for c in set(near)
                                            if sum(1 for x in range(256) if near[x] == c) > 1})
    return {"test": name, "arm": arm, "point": mode, "bits": m.bits / m.heard, "seps": sorted(seps), "rows": rows,
            "ways": ways, "pools": pools,
            "kinds": (len(m.kinds) - len(m.kgone), len(m.k2s) - len(m.k2gone))}


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("out", type=Path)
    ap.add_argument("--arms", type=Path, required=True)
    ap.add_argument("--data", type=Path)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--only", default="")
    ap.add_argument("--near", action="store_true", help="also point by the octets her pools join")
    ap.add_argument("--gap", action="store_true", help="also let an echo pass over one octet in four")
    ap.add_argument("--span", action="store_true", help="also found echoes by agreement over a span")
    ap.add_argument("--modes", default="", help="the hearings to run, by number, in place of those the flags give")
    ap.add_argument("--mixed", action="store_true", help="the chosen tests laid into one stream for each arm")
    ap.add_argument("--frames", type=int, default=FRAMES, help="the longest frame a way of pointing is counted at")
    ap.add_argument("--senses-named", dest="senses_named", action="store_true", help="with --data, names set "
                    "beside spoken digits and photographs, asked by the sound or the photograph")
    ap.add_argument("--heavy", action="store_true", help="with --data, drawings and sounds returned with two octets "
                    "of three moved one step")
    ap.add_argument("--reversed", action="store_true", help="with --data, drawings and sounds returned back to front")
    ap.add_argument("--far", action="store_true", help="also far gifts: each thing described at length before its "
                    "receiver")
    ap.add_argument("--wide", action="store_true", help="with --data, the wider kinds: naming, colour, and in the "
                    "mixed stream written Python and word problems with nothing asked of them")
    ap.add_argument("--primed", action="store_true", help="with --mixed, each question heard after the last three "
                    "lines taught of its own stream")
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    tests = {"lines": test_lines(args.arms), "two": test_two(args.arms), "code": test_code(args.arms)}
    if args.data:
        tests["sight"] = test_senses(args.data, "sight")
        tests["sound"] = test_senses(args.data, "sound")
        tests["sight-changed"] = test_senses(args.data, "sight", changed=True)
        tests["sound-changed"] = test_senses(args.data, "sound", changed=True)
    if args.data and args.wide:                 # wider kinds: names set beside drawings, photographs, and the world
        tests["naming"] = test_naming(args.arms, args.data)
        tests["color"] = test_senses(args.data, "color")
        tests["color-changed"] = test_senses(args.data, "color", changed=True)
        if args.mixed:
            tests["python"] = test_world((args.data / "python-codes-25k/passage/TRAIN.txt").read_bytes(), 1 << 18)
            words = b"".join((json.loads(ln)["question"] + "\n" + json.loads(ln)["answer"] + "\n").encode()
                             for ln in (args.data / "gsm8k-test/test.jsonl").read_text().splitlines() if ln.strip())
            tests["words"] = test_world(words, 1 << 18)
    if args.far:                                # gifts whose receivers lie far past the thing
        tests["far"] = test_far(args.arms)
    if args.data and args.senses_named:         # names set beside sounds and photographs
        tests["naming-sound"] = test_naming(args.arms, args.data, "sound")
        tests["naming-color"] = test_naming(args.arms, args.data, "color")
    if args.data and args.heavy:                # drawings and sounds returned with two octets of three moved
        tests["sight-changed2"] = test_senses(args.data, "sight", changed=2)
        tests["sound-changed2"] = test_senses(args.data, "sound", changed=2)
    if args.data and args.reversed:             # drawings and sounds returned back to front
        tests["sight-reversed"] = test_senses(args.data, "sight", reversed_=True)
        tests["sound-reversed"] = test_senses(args.data, "sound", reversed_=True)
    if args.only:
        tests = {k: v for k, v in tests.items() if k in args.only.split(",")}
    if args.mixed:
        tests = {"mixed": test_mixed(tests)}
    modes = (0, 1) + ((2,) if args.near else ()) + ((3, 5) if args.gap else ()) + \
        ((4,) if args.near and args.gap else ()) + ((6, 7, 8, 9) if args.span else ())
    if args.modes:
        modes = tuple(int(x) for x in args.modes.split(","))
    jobs = [(name, arm, streams[arm], probes, mode, args.frames, args.primed)
            for name, (streams, probes, _) in tests.items()
            for arm in ("first", "last") for mode in modes]
    with Pool(args.jobs) as pool:
        res = pool.map(run, jobs)
    by = {(r["test"], r["arm"], r["point"]): r for r in res}
    rep = ["# Binding with nothing told\n\nEach test is two streams alike but for what one kind of line is taught to "
           "answer: the first of two things, or the last. Each is heard once, then read with nothing more learned."]
    num = {}
    for name in tests:
        a = by[(name, "first", next(md for md in modes if md > 0) if any(md > 0 for md in modes) else modes[0])]
        label = {0: "without", 1: "with", 2: "with, by pools", 3: "with, passing over one in four",
                 4: "with, by pools and passing over", 5: "with, passing over, runs not held",
                 6: "with, by agreement over a span", 7: "with, by saving over a span",
                 8: "with, founded by saving, runs held by misses", 9: "with, founded by agreement, runs kept by saving",
                 10: "with, founded by saving, runs not held", 11: "with, founded by saving, held, none begun on a miss",
                 12: "with, founded by saving, not held, none begun on a miss",
                 13: "with, founded by saving, held where holding has come true",
                 14: "with, founded by saving, held where holding has come true, backing off",
                 15: "with, founded by saving, held where holding after such pointing has come true",
                 16: "with, founded by saving, held where holding has come true, counting runs that agreed",
                 17: "with, deepening frames, held where holding has come true",
                 18: "with, deepening frames, held while misses are fewer than half",
                 19: "with, every frame speaking, held where holding has come true at the deepest frame",
                 20: "with, held where holding has come true within the kind held",
                 21: "with, held where holding has saved within the kind held",
                 22: "with, held where holding has saved",
                 23: "with, held where holding has saved, the door's pointing by kind",
                 24: "with, held where holding has saved, the door's pointing by frame",
                 25: "with, held where holding has saved, the door's pointing by frame, within the kind of return held",
                 26: "with, held where holding has saved, the door's pointing by frame, echoes priced",
                 27: "with, held where holding has saved, echoes priced",
                 28: "with, held where holding has saved, the door's pointing by frame, anchors priced",
                 29: "with, held where holding has saved, anchors priced",
                 30: "with, held where holding has saved, the door's pointing by frame, echoes priced by count",
                 31: "with, held where holding has saved, the door's pointing by frame, anchors priced by count",
                 32: "with, held where holding has saved, the door's pointing by frame, anchors also named by where they began",
                 33: "with, held where holding has saved, the door's pointing by frame, anchors named by where they began",
                 34: "with, held where holding has saved, the door's pointing by frame, surest runs kept first",
                 35: "with, held where holding has saved, the door's pointing by frame, anchors named, runs heard by their pointing",
                 36: "with, held where holding has saved, the door's pointing by frame, runs heard by their pointing",
                 37: "with, held where holding has saved, the door's pointing by frame, echoes pointed from within reach",
                 38: "with, held where holding has saved, the door's pointing by frame, echoes within reach, runs by pointing",
                 39: "with, held where holding has saved, the door's pointing by frame, anchors twofold",
                 40: "with, held where holding has saved, anchors twofold",
                 41: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways speak by saving",
                 42: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving",
                 43: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways speak by saving "
                     "three octets",
                 44: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began",
                 45: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, knowers trusted within the kind held",
                 46: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors by distance",
                 47: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, knowers trusted within the kind held, anchors by distance",
                 48: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon",
                 49: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, knowers trusted within the kind held, anchors within the frame's horizon",
                 50: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, held by agreement",
                 51: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, knowers trusted within the kind held, anchors within the frame's horizon, "
                     "held by agreement",
                 52: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, held by agreement backing off",
                 53: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, holding at every level",
                 54: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, knowers trusted within the kind held, anchors within the frame's horizon, "
                     "holding at every level",
                 55: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, holding at every level by agreement",
                 56: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, knowers trusted within the kind held, anchors within the frame's horizon, "
                     "holding at every level by agreement",
                 57: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, held by agreement backing off, "
                     "or by the run's own account",
                 58: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account",
                 59: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor growing",
                 60: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor growing from REACH",
                 61: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came",
                 62: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward",
                 63: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, kept past half on its own account",
                 64: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, close octets learned",
                 65: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, close octets learned and spoken",
                 66: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, close octets learned within the kind",
                 67: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, close octets where they have paid",
                 68: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, close octets within the kind where "
                     "they have paid",
                 69: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, close octets where they have paid, "
                     "spoken by runs that met one",
                 70: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, close octets where they have paid, "
                     "spoken by runs that met one, learned within the kind",
                 71: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, close octets where they have paid, "
                     "spoken by runs that met one, learned where runs began",
                 72: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, close octets where they have paid, "
                     "spoken by runs that met one, learned after the octet before runs",
                 73: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, close octets where they have paid, "
                     "spoken by runs that met one, learned within the kind, kinds changed at separators",
                 74: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, close octets where they have paid, "
                     "spoken by runs that met one, closeness a learned filtration with returns of one class",
                 75: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, close octets where they have paid, "
                     "spoken by runs that met one, closeness a learned filtration with returns of one class, each level paid",
                 76: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, close octets where they have paid, "
                     "spoken by runs that met one, closeness a learned filtration, each level paid and on the run's account",
                 77: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, close octets where they have paid, "
                     "spoken by runs that met one, closeness a learned filtration, each level paid and on the run's account, "
                     "kinds of returns",
                 78: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, close octets where they have paid, "
                     "spoken by runs that met one, closeness a learned filtration, each level paid, no returns of one class",
                 79: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, close octets where they have paid, "
                     "spoken by runs that met one, closeness a learned filtration, each level paid and on the run's account, "
                     "no returns of one class",
                 80: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, closeness a learned filtration, "
                     "each level paid, followed not spoken",
                 81: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, closeness a learned filtration, "
                     "each level paid and on the run's account, followed not spoken",
                 82: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, closeness a learned filtration, "
                     "each level paid, followed not spoken, kinds of returns",
                 83: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, closeness a learned filtration, "
                     "each level paid, followed not spoken, kinds of returns with octets",
                 84: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, closeness a learned filtration, "
                     "each level paid, followed not spoken, kinds of returns with classes",
                 85: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, closeness a learned filtration, "
                     "each level paid, followed not spoken, kinds joined",
                 86: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, closeness a learned filtration, "
                     "each level paid, followed not spoken, kinds of returns with classes, kinds joined",
                 87: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, closeness a learned filtration, "
                     "each level paid, followed not spoken, kinds by pairs",
                 88: "with, held where holding has saved, the door's pointing by frame, anchors twofold, ways kept by saving, "
                     "runs trusted by where they began, anchors within the frame's horizon, or by the run's own account, "
                     "the reach from an anchor as far as it came, returns crossed backward, close octets where they have paid, "
                     "spoken by runs that met one, learned within the kind, kinds by pairs"}
        rep.append(f"\n## {name}\n\nSeparators found: {bytes(a['seps'])!r}. Bits an octet " +
                   "; ".join(f"{label[md]} pointing: first-arm {by[(name, 'first', md)]['bits']:.3f}, last-arm "
                             f"{by[(name, 'last', md)]['bits']:.3f}" for md in modes) + ". " +
                   (f"Pools she pointed by: {[bytes(g) for g in by[(name, 'first', 2)]['pools']]!r}. "
                    if 2 in modes else "") + "\n\n"
                   "Kinds left at the end, of octets and of returns (first arm): " +
                   "; ".join(f"{label[md]}: {by[(name, 'first', md)].get('kinds')}" for md in modes) + ". " +
                   "The odds are the binary logarithm of the share dealt to the first answer over the share dealt "
                   "to the last, meaned; the crossed effect is half the difference of the two arms' odds.\n\n"
                   "| Probes | Count | Pointing | Odds, first-arm | last-arm | Crossed effect | Probes crossed the "
                   "right way | Taught answer has the largest share: first-arm | last-arm |\n"
                   "| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |")
        groups = list(dict.fromkeys(g for g, _ in a["rows"]))
        for point in modes:
            for grp in groups:
                f = [s for g, s in by[(name, "first", point)]["rows"] if g == grp]
                l = [s for g, s in by[(name, "last", point)]["rows"] if g == grp]
                n = len(f)
                of = [math.log2(s["first"] / s["last"]) for s in f]
                ol = [math.log2(s["first"] / s["last"]) for s in l]
                j = sum(x - y for x, y in zip(of, ol)) / (2 * n)
                topf = sum(1 for s in f if max(s, key=s.get) == "first")
                topl = sum(1 for s in l if max(s, key=s.get) == "last")
                rep.append(f"| {grp} | {n} | {label[point]} | {sum(of) / n:+.2f} | {sum(ol) / n:+.2f} | "
                           f"{j:+.2f} | {sum(1 for x, y in zip(of, ol) if x > y)} | {topf} | {topl} |")
                num[f"{name}.{grp}.{point}"] = [n, sum(of) / n, sum(ol) / n, j, topf, topl]
        for arm in ("first", "last"):
            w = sorted(a["ways"] if arm == "first" else by[(name, arm, next((md for md in modes if md > 0), 0))]["ways"],
                       key=lambda x: -x[0] / max(1, x[1]))[:4]
            rep.append(f"\nWhere the question ends, the ways of pointing she counted most often in the {arm}-arm "
                       "(count of standings at the frame: frame, way): " +
                       "; ".join(f"{h} of {tr}: {f} {k}" for h, tr, f, k in w) + ".")
    (args.out / "report.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "numbers.json").write_text(json.dumps(num, indent=1), encoding="utf-8")
    print("\n".join(rep))


if __name__ == "__main__":
    main()
