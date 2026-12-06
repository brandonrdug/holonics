# The level: the recomposed machine's law on one page

Athena is recomposed as a tower of identical levels (the recomposition plan of December 5, its step 0). This page is the law of one
level as it runs: each line is stated at its consumer, the code that holds it is named, and what the law does not hold yet is said at
the end. The law crate is `crates/hnn` (`holonics-hnn`, integers only); the card's realization and the commands are `crates/hnn-card`
(`holonics-hnn-card`, the binary `hnn`). The engine of line L (`crates/engine`, `crates/engine-cuda`, `crates/athena`) takes no new
code and stays as the control until the level writes better than line L on the whole panel.

## The objects of a level

| Object | What it is here | Code |
|---|---|---|
| unit | an octet at level 0; a run of a level's units that closed, one level up (not built) | `boundary` |
| word | the unit named by one site on each of three rings of coprime length, 5, 7 and 9 (its residues) | `boundary::word` |
| delay ring | a ring of length `n` (1 to 512) driven by the stream: it presents the unit `n` places behind; its charge is the run of places the stream agreed with it | `level::History`, `push` |
| locked ring | the delay ring of most charge (the nearest on a tie): the lag at which the stream closes on itself | `level::locked` |
| particle | a run of units closed where the level's news peaks (prose's syllables), named by the chain of its units; the last two closed and the open one are base sources | `level::push`, `open_word` |
| level 1 | the level above over particles: its word on rings 5, 7, 9, 11, 13, its own face and receipt at each closure, contacts over the particles behind (by command), and its released word for the open particle, read by level 0 with the place in it (`INTENT`); a particle named by its spelling, or by its future (the octet its future store most often releases after it), the last two names readable at level 0 (`NAME1`, `NAME2`) | `upper::Upper` |
| navigator | an initial configuration set at a landmark and a walk: when its trigger unit arrives it is set at the last anchor unit before it (at the trigger where the anchor is the trigger and it walks back), one place on, and walks a place a tick, on (the shift) or back (the dilation by -1); the unit it stands on is a base source (`NAV`), within the delay rings' 512 places; drawn into founding by what its walk names on the last lap's stream (`navigators=1`); a contact may read two (the junction), and the card keeps the level's navigators as one bank of sixteen | `level::Navigator` |
| contact | a product of base sources: a site of a ring of a unit behind (lag 1 to 8), the locked ring's unit and charge octave, or a navigator's unit; its site at a place is their tuple | `level::Contact` |
| site store | a slot of integer counts of which site of the next unit followed the contact's site | `level::Sites` |
| face | each ring of the next unit's word released in turn, reading the sites already released | `level::Level::place` |
| receipt | `t = q - p` at that ring's face | `level::Level::place` |
| founding | trials of products of standing contacts beside the machine, founded or rested by the balance of their net saving | `level::Level::decide` |

## The law

```text
unit            u in 0..256, its word (u mod 5, u mod 7, u mod 9), released ring by ring in that order
delay ring n    presents u(t-n); charge a_n <- a_n + 1 where u(t) = u(t-n), else 0 (to 255)
lock            n* = the ring of most charge, the nearest on a tie; while a_n* > 0 it presents u(t-n*) with the octave of a_n*
closure         where news(t-1) > news(t-2) and news(t-1) >= news(t), the octet at t-1 opens the next particle and the open one closes
contact s       a set of base sources: (lag, ring) sites of the units behind, and the locked ring; its site at a place: their tuple
                (a contact that reads the locked ring has no site where no ring holds charge)
site key        hash(contact, its site, the sites of this unit already released, the ring)        the word released site by site
site store      c_s[r] += 1 where site r of the next unit arrived; every count of the site halves when one fills at 255; counts are
                16 bits, two to a word (a plain atomic add needs the room above a count), and the high half of a site's last
                count word (every ring is odd) holds the lap of its last deposit where `fade=1`
                charge in  =  charge held  +  charge released by halving                         (test: a_site_store_balances...)
upkeep          a site not held when reached is founded in an empty slot of its window, else in the slot of least charge,
                whose site is displaced; where `fade=1` a site's charge is read through (1 - 2^-7)^n over its n idle laps
row's charge    (`cycle=R`) where a read deposits nothing (the held rows, the panel, the writer), each stream holds its own sites, 2^R
                slots a ring, emptied at the row's start: each standing contact that holds the place charges its site there by the
                unit that arrived (the writer by the digit it released), and a read adds those counts to the store's; a contact
                the stores do not hold reads its row's site alone. A row so reads its own cycles back; learning is unchanged
release         (`release=owed`) the writer releases on each ring the open residue most owed at the row's site of the deepest
                standing contact holding the place: (N + 1) e_r / s - n_r, n_r the row's counts there over N visits, e_r/s the
                face's share; the lowest residue among equals. Off, a clock's phase falls on the face's mass (`level::Clocks`)
face            ell_s(r)  =  log2( (8 c_s[r] + 1) / (8 C_s + n) )                  the site's ratio, a count of zero at an eighth of one
                z(r)      =  F_k(a) * sum over standing contacts with a site of  w_s,b * (ell_s(r) - ell_ref(s)(r))
                             b: the site's charge octave; ref(s): the deepest standing contact whose sources are a proper part of
                             s's, read where it holds the place (else 0): each contact by what it adds over the contact it extends
                a         =  the place's reach on ring k: the sources the deepest standing contact with a site there reads (0 to 18)
                p(r)      =  2^z(r) / sum over open r' of 2^z(r')                   open: the sites some octet still answers
news            -log2 p(arrived), summed over the three rings: the place's code at this level's face
receipt         t(r) = q(r) - p(r)
step            g = F_k(a) sum_r t(r) (ell_s(r) - ell_ref(s)(r));   G <- G - G/2^12 + (g/16)^2;   w <- w + 2^10 g / (isqrt G + 16)      all in 2^-16
                the face's own exponent F_k(a) by the same step, its g = sum_r t(r) sum_s w_s,b ell_s(r)
                (`fuse=1`) the collision: M <- M + ln2 g^2, P <- P + ln2 g^2 w + g, w = P/M, both leaking 2^-LEAK_BITS a tick and held
                leaked to the section's end; the blocks fused by G = sum_b G_b - (B-1) G_0, P likewise (level-0 record, section 47)
saving          a standing contact: the news with it left out less the news with it (every fourth place)
                a trial: the news of the standing face less the news with the trial added (second half of the lap)
upkeep          charge_c = price x held_c / slots: the share of the stores' slots contact c holds, at the room's price (0.050 bits
                a place for the whole room, measured: a halving of the stores costs her diet 0.035 bits a place)
balance         each contact's store of its laps' net readings r = saving - upkeep: n, S = sum r, Q = sum r^2, all halved when n
                reaches the stores' fill; it stands clear of its spread where S^2 > Q (the mean past its standard error: the
                readings' cross terms are positive), with the sign of S
founding        each lap: of the standing contacts whose balance stands clear below nothing, the one of lowest mean rests and its
                sites are emptied (one a lap: a saving left out is read with every other contact standing); trials clear above
                nothing found, best mean first, up to 4 a lap (at 40 standing a trial must out-mean the weakest, which rests);
                trials clear below nothing die, the rest stay trials with their sites; the pool is refilled to 24, with no draw:
                each position (a standing contact times one base source, or two joined) holds a balance owed to it, each slot adds
                its share (the contact by its saving's rank, the locked ring an eighth of the sources, a near lag more often) and
                takes the position owed most, which pays the slot's whole share
by command      the empty contact (the unit's own frequency), and nothing else
```

Every logarithm and power is an integer: `log2` reads the place of a count's leading digit and a table of `log2(1 + i/1024)`, and
`2^z` multiplies by the powers of the root of `x^1024 = 1/2`, both tables computed by squaring in integers (`word`). No float and no
transcendental is a term.

**The face learns from its own receipt alone.** Nothing is carried back through the places or across levels; a site's store is its own
comparison with the stream, and an exponent's step reads only its own face's receipt.

## On the card

`kernels/level.cu`, `level_section`: one warp reads one stream place by place, a lane holding two contacts; the warps of a block are
one walker sharing the block's exponents (stepped by shared atomics); the site stores are shared by every warp and charged by global
atomics in any order. After a section the walkers' exponents are merged as their mean (with `fuse=1`, their stores' masses and charges
added, the start counted once). A section is a lap: founding is decided by the
law crate and the dead contacts' sites emptied by `purge`. `level_release` runs the same face forward to write. The CPU reference and
the card agree bit for bit on a stream of 4,096 places read by one warp (`hnn check`). A row's own sites (`cycle=R`) sit in each
warp's own tables, charged by its lanes in any order: where a row's tables fill, which sites claim a slot first differs from the CPU's
order (at `R = 11`, 232 of the check's 4,096 places), and where they do not (`R = 16`) the two agree bit for bit.

## The state

A directory: `PARTS`, one line a part as `key=value` words (`object`, `law`, `reads`, `drives`, its stores and numbers), and each
store's slots beside it (`sites.k.bin`, with their count of words and a check). Nothing is read by position; a part whose object the
code does not know loads resting. `hnn part STATE` prints it.

## The commands

| Command | Does |
|---|---|
| `found OUT [rooms=a,b,c]` | a new state, the empty contact alone |
| `live OUT STORE [from=STATE] [masks=STATE [extra=HEX,...]] [upper=K [futures=1]] [sections=N] [held=TSV] [panel=TSV] [every=E] [write=N] [save_at=L,...] [navigators=1] [reader=1|2] [fuse=1 [leak=N] [heat=L,...] [open=family]] [open=parent [parent=learn|counts]] [still=N] [logface=1] [group=1] [upfill=1] [arena=1 [keep=1]] [fade=1] [field=1] [cycle=R] [release=owed|both]` | reads her store's diet on the card, a lap a section; every `E` laps her held rows and the panel's writes; `masks` gives a saved state's structure by command, founding off, with `extra` contacts beside it; `navigators=1` puts navigators in the founding's pool; `reader=1` (the reader every run takes) reads her store as line L's pass did: each slice on its golden walk, the slice read next by its clock over its share of her news; `reader=2` reads next the slice whose read is worth most, `q_s tau_s d_s / (2 N_s^2)`, its retained mass leaked over its lifetime (the line's walk, level-0 record §48); `fuse=1` steps each exponent as a collision with its store's mass and charge and fuses the blocks by adding them, `leak=N` its leak `2^-N` a tick, `heat=L,...` writes each block's adds of laps `L - 8`, `L - 1` and `L` for `tools/excess_heat.py`, `open=family` opens a fresh exponent at its family's barycentre with mass one over its spread; `open=parent` opens each site of a contact that extends another at the parent site's law (the line's, level-0 record §51), `parent=learn` steps its mass by the face's code and `parent=counts` reads it from the family's spread in its counts (§53, both off); `still=N` gives the held rows and the writer their own read form, its exponents and opening mass learned on every `N`-th section read with no deposit, founding skipping those sections (the line's at 16, §56); `logface=1` steps the face's exponent by reach on its logarithm with the face's gauge fixed each section (the line's, §57); `group=1` gives each trial the two-point Shapley share of what a place's reading tips save together in place of its saving left out (the formal record's §4k; level-0 record §61); `upfill=1` scales a slot's price by the stores' fill (§57, off); `arena=1` founds by the arena (level-0 record §50), `keep=1` lets a part that rests keep its sites and wake as itself (§55); `fade=1` fades a site's claim at contention by its idle laps, each deposit stamping its lap (§55); `field=1` writes at each checkpoint the field at every place of the held rows and the panel (`field_L/`): by ring the code, the face's expected code, the tension of the contacts' pushes, the code one deposit sheds (flow) and the deepest holder's count, with the two contacts in most tension (§60; the receipts' `plate.py` draws it); `cycle=R` gives every read that deposits nothing the row's own charge, `2^R` sites a
ring a stream (level-0 record §62); `release=owed` has the writer release each ring's residue by the balance owed at the row's site (`Level::owed_pick`, §63), `release=both` writes the panel with the clocks and then with the balance at every checkpoint (`w_L_owed/`, `field_L_owed/`); nothing in a run is drawn: the diet reads on its walk, founding takes its trials by their balances and the writer releases by the balance owed (or, off, at its clock's phase, `level::Clocks`), so a run depends only on its data and the card |
| `write STATE PANEL N OUT` | each prompt of the panel continued `N` places |
| `observe STATE HELD [live] [tail=1] [probe=1] [joints=1]` | her held rows by slice, with no deposit; with `live`, each row alone, depositing as she reads; with `tail=1`, on the CPU, the face's mass on octets past 0x7F and control octets beside their share; with `probe=1`, on the card, the face's code and its mass on octets that are no text at every place, by slice and by reach; with `joints=1`, on the CPU's threads, the code with the face's coefficients as read and at the counting numbers, each with the learned exponents and with every exponent one |
| `part STATE` | the state's parts |
| `check [by_gain=0] [transport=1] [fuse=1] [open=parent [parent=learn|counts]] [fade=1] [nodep=1] [logface=1] [group=1] [cycle=R] [release=owed]` | the CPU reference against the card on one small stream, then the same stream read again from no history with no deposit (with `cycle=R`, its row's own charge) |

## What the level does not hold yet

- **The step is a rate by number.** The face's step is the premise read's rule (its scale `2^10` and its leak `2^-12`). Three forms of the patch solve
  from the moments (the met power halved each lap; the met power leaking as a site's counts do; the face-weighted moment) each read
  worse on the premise diet, and the last diverged. The collision with the store's mass and charge (`fuse=1`) has no rate and reads
  as the root square does at one structure (level-0 record, §47); its leak a tick is a number until the excess heat sets it (gap 3).
- **Upkeep is displacement, and the room binds.** A site leaks only by halving and by losing its slot to a newcomer; a site that does
  not recur is not charged for its slot over time. Stores a quarter the size read her held rows 0.07 nats worse (December 5), and
  rings 7 and 9 at twice the room read them 0.013 better (the line's rooms are 27, 28, 28; level-0 record §59), so a site's upkeep is
  the next law of the stores, and the card's memory its bound.
- **One lock, no supply.** The locked ring takes all; the supply that pays for locks and the share between rings (two tubes) are owed.
- **Rest without waking.** A rested contact's sites are emptied; under the arena `keep=1` keeps them, fading, for the part to wake to
  (§55, off with the arena).
- **The face's tail.** After plain text the face gives octets that are no text (past 0x7F, control) about a percent of its mass,
  three to a hundred times how often they come in most slices, and a write leaves its prompt at the first such octet it draws (12 to
  256 characters in at 2.7 G octets); past it every context is one the stores hold from raster and sound. A leading digit in the
  word did not take it away; the sites' floor is read next (December 5, §22 to §25; `hnn observe STATE HELD tail=1`).
- **Level 1 reads but does not yet help.** Its first form (orders up to 2, one released word read by level 0) learns its particles and
  moves level 0 by nothing (December 5, L1E). Its reach and the row as an operand are owed; **no tower** (step 4), **no junctions**
  (step 5).
- **The room's price is a number.** Founding charges each contact the room its sites hold at a price measured once (L0P); the price as
  the stores' own state, read from the sites a newcomer displaces, is owed.
- **Founding still scatters.** Decided on one lap's reading, founding settled in its first laps on whatever won them, and its held code
  spread 0.09 over six runs of one law; decided by balance it keeps founding all run and spreads 0.03 over three (December 5, §20 of
  the level's record), while one structure given by command reproduces to 0.002. A founding change is read as the mean of several
  runs; a change to the step or the stores at a structure given by command.
- The capacity of 40 contacts, the trial of 24, the four foundings a lap and the grain of saving are set by hand.
