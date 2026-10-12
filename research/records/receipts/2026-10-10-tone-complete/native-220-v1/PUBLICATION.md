# Publication note

This directory publishes the compact receipts of the scoped native validation of the tone's complete code and
its next window from the retained field (the [tone record](../../../2026-10-10_THE_TONES_COMPLETE_CODE_MATCHED_AND_ITS_NEXT_WINDOW_FROM_THE_RETAINED_FIELD.md)
§7; Refs #73 #386 #148).
- **Tested source:** `220428856ce0a89930fd6e5946180fdfb80ee303`, tree `f740081283f6cc8ddf406ca1ac6e8b3a70439bc0`,
  from a whole-tree immutable archive with a new isolated target.
- **Passed** ([handoff](HANDOFF.md), [validation](VALIDATION.json)): gate (63 guard doctests), `acoustic_encoding`
  12, the warm/cold advance, cold restore 5 and prior restore 1.
  - **K1:** the full stream reconstructs exactly in all three `D` arms.
  - **K2:** `D = 27 + 5 + 9 + 25 + 669 = 735` against `S = 1 + 27 + 669 = 697`, an excess of
    `38 = 2·19`; compression is withheld.
  - **K3:** retained `5 + 5 + 669 = 679` against fresh `27 + 5 + 9 + 23 + 669 = 733`, `54 = 2·3³` bits below,
    strict.
  - **K4:** both `W1` residents, saved and restored cold, match the warm ones in the class stream, every
    sample, the end state and the stream's end. No arm held a face.
- **Conditions:** the whole retained field, the same periodic family, the common ladder supplied uncharged,
  and the jointly decoded `W1` state. `R`, `C` and `S` are analytical matched costs.
- **Not claimed:** a constitution-only effect, generalization, a standalone checkpoint, or a universal bound.
- **Preserved failure** ([comparison](KNOWN_FAILURE_COMPARISON.json)): the known continuation test fails on
  this source as on `e0d0c499` (the library is unchanged from `099b1d22`).
- **Projection.** Allowlisted ([ORIGINALS.json](ORIGINALS.json),
  [PROJECTION_EXCEPTIONS.json](PROJECTION_EXCEPTIONS.json)). Agent communications are omitted; their size and
  SHA-256 are in [FILE_HASHES.json](FILE_HASHES.json). The other packet files are listed in
  [OMITTED.md](OMITTED.md).
