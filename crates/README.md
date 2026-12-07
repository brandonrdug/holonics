# The two machines, read plainly

Read from the code on December 6, 2026, each part beside the nearest classical method. Neither machine holds her law: no step in either
is listening, writing and learning at once. Check: `cargo check --workspace --all-targets`.

| Crate | What it is |
|---|---|
| `engine`, `engine-cuda`, `athena` | the older engine, its card twin and its 140 commands (87,763 lines) |
| `hnn`, `hnn-card` | the December recomposition and its six commands (9,106 lines) |

## The older engine: a masked attention network trained by an integer Adam

**State.** One array of signed 32-bit integers with an implied binary point (2.54 million on line L), two running moments for each, and
for each place of a stretch a vector of signed 64-bit numbers (224 on line L, seven lanes of 32). Nothing else persists.

**One step** is one block applied four times with the same weights (`contact.rs`, `tick`):

| Its word | What the code does | Classical name |
|---|---|---|
| lane chart | divides each lane of 32 by its root mean square | RMS normalisation |
| key, value, probe | three linear maps to 4 heads of 8 complex modes | query, key and value projections |
| rings, frames | turns key and probe by the place on periods 2^k and 3^k | rotary position embedding |
| lock | `2·D·Re(conj(a) b) − D²|b|²`: minus a squared distance, times a learned temperature, minus `⌊log2 distance⌋` | attention score with a distance bias |
| face of a row | `2^score` over the row's exact sum, then the weighted sum of values, a linear map, added to the vector | softmax attention with a residual |
| crowds | far places summed by octave of distance | a hierarchical far field |
| contacts, carry circles | products with the neighbouring places, and gated running sums along the line | a bilinear layer and a gated linear recurrence |
| face | a linear map, the dot product with the input table, a base-2 softmax | tied-embedding softmax |

**Learning** (`learner.rs`, `adjoint.rs`, `deposit.rs`). A section hides places (a prefix pattern, or a mask at a drawn rate), scores
them by code length under the softmax, and carries `p − answer` back through the four ticks by a hand-written reverse pass. Every weight
then moves by `((m ≪ grain) ≫ rate) / (⌊√v⌋ + 1)`: Adam without bias correction. `leak` is weight decay. Founding is growth that keeps
the function, called by a typed command.

**Writing** (`ruler/tension.rs`, `write_next`). The same four ticks with the next place open, and one draw from the softmax by a keyed
generator. Nothing is deposited. Writing is the forward alone; learning is the forward, the reverse and the deposit.

**Against the bounds.** No float anywhere. Every weight is a signed pointed number. A SplitMix64 stream keyed from a file gives the
founding values, the masks, the stretch lengths, the taught arithmetic rows, the hop offsets and each written byte. Every weight moves
on every section. The card's code is kept in step with the host's.

**What carried what** (the records' own readings, December 4 and before; line L at its step 74):

- 93 of 96 sums with operands 0 to 99, sums 53 of 64 and products 30, 28 and 17 of 32 on the plain panel, copy 25 of 32 and reverse 30
  of 32 lowercase. The 59 of 64 moves and 222 of 256 code lines are December 2 states, not line L.
- In sums, one head gives the operand digits of the same place 7 to 8 times the share of the others. A readout of her state finds the
  answer's length (0.97) and a digit's place (1.000) and not the carried digit (0.40 to 0.54). Long sums fail two places deep in a carry
  chain. Six or eight ticks in place of four took sums from 53 to 17 to 6 of 64.
- In copy and reverse, one head stands on the right source place (0.83 to 0.92, and 0.993).
- So she aligns by position and reads a table a place. Nothing in her composes a digit with its carry.
- The hold is a hash of the expression's exact octets, one in sixteen (`world.rs`, `held`): `7 + 58` can be held while `58 + 7` is
  taught, and worked chains carry small sums the hold does not cover. The 96-sum file is not in the tree. That she summed pairs she had
  never met is not established.

## The recomposition: a count-and-mix compressor of the PAQ family

**State.** Hashed tables of counts: a context is a hash of chosen residues of the last eight bytes, its bucket has four slots, and a
slot's 16-bit counts all halve when one reaches 255. Signed 32-bit mixing weights on `2^(−16)`. A byte is three symbols, its residues
mod 5, 7 and 9.

**One step.** Each context's `(c + 1/8)/(C + m/8)`, its logarithm less its parent's, times a weight chosen by the context's count,
summed, then a base-2 softmax. When the byte arrives its counts rise by one and the weights move by `(answer − p)` times the log ratio
at an RMS-normalised step. A match model follows the longest current repeat. Founding keeps the candidate contexts that save bits.

**Writing.** The same predictor, each symbol chosen by a fixed walk through the cumulative masses. No count or weight changes.

**Against the bounds.** No float. A hash scatters addresses. The weights are signed pointed numbers; the counts are counts, and a
deposit touches only the contexts the stream passed. There is no attention and nothing closes. Of the theory's 27 objects it realizes
one.

**What it wrote.** 0 of 96 terrain rows, 4 of 71 copies, 13 of 84 reverses: what counts over local contexts predict, since no part can
carry a located address or a digit's place.

## Not checked

The card kernels against the host. The older engine's optional parts (triads, junction, walkers, chart, heard rows, closed face, ring),
read by their headers; line L's census of parts is from its ledger's wording. How the 96-sum file was made. Nothing was run.
