# Receipts: level 0 on the card (December 5)

The record is
[Level 0 runs on the card at six million places a second…](../../2026-12-05_LEVEL_ZERO_RUNS_ON_THE_CARD_AT_SIX_MILLION_PLACES_A_SECOND_ITS_GAP_TO_LINE_L_SITS_WHERE_THE_ROW_ALREADY_HOLDS_THE_CONTEXT_AND_A_LOCKED_DELAY_RING_TAKES_MOST_OF_IT.md).
Her store, her held rows (`store600`) and the persistence panel are private and stay on the PC; these receipts hold only what was read
off them.

- `L0A.tsv`, `L0B.tsv`, `L0C.tsv`, `L0D.tsv`: each run's lines (`LAP` every lap for L0B to L0D and every 25th for L0A, `HELD` her held
  rows with no deposit by slice in nats a place, `HELD_LIVE` the same rows read live each alone, `EVENT` foundings and rests).
- `*.GUESS`: each run's guess, fixed before it ran.
- `copy_gap.py` and `copy_gap_275.txt`: the code at lap 275 by how far back the row already holds the place's context, beside line L's
  step 74 read by `read-strand-tension` on the same rows.
- `persist_*.txt`: whether her writes keep the prompt's kind (`persist.py` of the observatory receipts), L0A, L0C, L0D at lap 275 and
  line L at step 74.

The runs, from the worktree's root, with `STORE` her store, `HELD` her held rows and `PANEL` the persistence panel:

```bash
PATH=/opt/cuda/bin:$PATH cargo build --release -p holonics-hnn-card
target/release/hnn check
target/release/hnn live OUT STORE sections=2750 every=25 warps=24 rooms=27,27,27 held=HELD panel=PANEL write=256 save_at=275
target/release/hnn observe OUT_at275 HELD live out=PLACES
python3 research/records/receipts/2026-12-05_level0_card/copy_gap.py HELD LINEL_ROWS NAME=PLACES.frozen.tsv ...
```

- `L0E.tsv`, `L0G_*.tsv`, `L0HI_*.tsv`, `L0R_*.tsv`, `L0F_*.tsv`, `L0K_*.tsv` and their guesses: closure as level 0's sources (§7),
  upkeep as a leak, the arms of the scatter read (§8), the fixed-structure arms and the founding arms over several runs.
- `L0P_*` to `L0Z_*` (`.tsv`, `LAP` every 50th lap) and their guesses: founding charged for room (§15), the particles in the trials'
  pool (§16), the even draw (§17), the law to lap 10000 with the ids that wrapped (§18), the draw located by tension and the law's own scatter (§19, with `L0Y2`), founding by balance (§20, `L0Q_*`), its run to lap 10000 with the particles in its pool (§21, `L0M`, `L0N_*`, `copy_gap_10000.txt`), the face's tail at plain text with the slow mode's read (§22, `tail_L0M.txt`, `slow_mode.py`, `slow_mode.txt`), the face's exponent by reach (§23, `RCH_*`, `RCA_*`, `tail_RCH_*.txt`), the law from nothing with it (§24, `L0K2_*`, `tail_L0K2_K2.txt`), and the leading digit's arm with the tail read against what truly comes (§25, `L0W2_*`, `tail_L0W2_W1.txt`, `foreign_after_plain.py`, `foreign_after_plain.txt`), the residues the deepest contact has not met (§26, `novel_L0M.txt`), each contact by what it adds over the contact it extends (§27, `GAN_*`, `tail_GAN_*.txt`), the law from nothing with it (§28, `L0J_*`), its run to lap 10000 (§29, `L0L`), more standing room (§30, `L0CA_*`), the stores' fill lap by lap (§31, `FIL`), the worlds' read with the nested evidence's (§32, `WLD`, `scores_WLD.txt`, `joints_L0L.txt`), and transport against the law with the card's probe and the lap's cycles by phase (§34, `TRN_*`, `TRN.GUESS`, `probe_TRN.txt`, `tail_TRN_C1.txt`, `runs_before.py`, `runs_before_TRN.txt`, `CYC.tsv`), and the lap's time through each cut of the section kernel (§35, `CYC_*.tsv`: each lap's `TRACE` head from lap 100 to 120), the joints counted once read at the face (§36, `jointcode_TRN.txt`), and level 1 against the law on the worlds with the census moved by the foundings (§37, `TWR_*`, `TWR.GUESS`, `CYC_cen.tsv`, `census_check.txt`), and navigators with their premise reads (§38, `NAV_*`, `NAV.GUESS`, `nav_read.py`, `nav_read.txt`, `turn_read.py`, `turn_read.txt`), navigators drawn by what their walk names (§39, `NAV2_*`, `NAV2.GUESS`), every unit as an anchor (§40, `NAV3_*`, `NAV3.GUESS`), the draw among the thirty-two heaviest walks (§41, `NAV4_*`, `NAV4.GUESS`), two walkers at one contact (§42, `NAV5_*`, `NAV5.GUESS`), a walk's weight shared among its readers (§43, `NAV6_*`, `NAV6.GUESS`), line L's reader at level 0 (§44, `RDR_*`, `RDR.GUESS`), founding's sources drawn by what each names alone (§45, `POOL_P.tsv`, `POOL.GUESS`), the walk by the formal thread's law (§46, `WLK_W.tsv`, `WLK.GUESS`), and the step as a collision (§47, `COL_C.tsv`, `COL.GUESS`, `LKS_*`, `LKS.GUESS`, `LKS2_*`, `LKS2.GUESS`, `opening_read.rs`, `opening_read.txt`; at one structure `FXS_*`, `FXS.GUESS`; the excess heat `heat_S.txt`, `heat_F.txt`), and the lag read with the leak at 2^-11 and 2^-10 and the walk with forgetting (§48, `heat_G.txt`, `FXS2_*`, `FXS2.GUESS`), the family's opening from nothing over three seeds (§49, `OPN_*`, `OPN.GUESS`), founding by the arena (§50, `ARN_*`, `ARN.GUESS`), the parent's opening (§51, `POP_*`, `POP.GUESS`), from nothing with and without the arena (§52, `ARN_V*`, `ARN_W*`), and the parent's mass read by descent (§53, `PGL_*`, `PGL.GUESS`).

L0A was built without the delay rings and with founding by the grain alone; L0C added the delay rings; L0D is the law as merged
(delay rings, founding by the contacts' own balance). L0B is L0A's law at stores of `2^25` slots.
