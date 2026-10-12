# G13 receipts, re-measured on the integration branch after the merge (42fc13df0)

The worker's own logs were removed with its worktree before they were copied; these runs re-measure the merged tree.

- gate check: ok (10307 ms)
- gate guard-lints: ok (16442 ms)
- gate guard-doctests: ok (16285 ms)
- gate_exit 0 wall_ms 43040

- test result: ok. 159 passed; 0 failed; 0 ignored; 0 measured; 1160 filtered out; finished in 1.66s
- exit 0 wall_ms 26702

    test physics::information::tests::a_balance_is_not_a_second_law_certificate_the_finite_bath_fixture ... ok
    test physics::information::tests::a_cell_at_another_temperature_is_refused ... ok
    test physics::information::tests::a_finite_bath_destroys_entropy_in_either_direction ... ok
    test physics::information::tests::an_irrational_heat_is_received_exactly_by_the_reservoir_and_refused_by_a_rational_consumer ... ok
    test physics::information::tests::the_finite_bath_defect_shrinks_with_the_capacity ... ok
    test physics::information::tests::the_port_heat_returns_to_the_reservoir_and_the_source ... ok
    test physics::thermal::tests::a_finite_cell_never_books_more_entropy_than_the_reservoir_and_approaches_it ... ok
    test physics::thermal::tests::a_reservoir_books_the_clausius_entropy_and_its_support_returns_the_energy ... ok
    test physics::thermal::tests::the_sharp_enclosure_decides_the_sign_the_clausius_readings_only_touch ... ok
    test physics::thermal::tests::the_sharp_enclosure_refuses_two_capacities ... ok

## The raw log (`phys_g13.log`)

- The raw merged log has 159 successful lines, 159 distinct fully qualified test names, no repeated name, and one `running 159 tests` / `159 passed` summary. 159 = 3·53 is the factorization of the count, not three runs.
- Raw SHA256: `6f52a812f2611f5fb28d23081a2f259869125a8d3c91fa608778bb48ca728b38`.
- The committed copy differs from the raw log in one line only. Line 6's machine path is replaced by `<worktree>`, because the repository is public. The committed copy's SHA256 is `6522bc69a530768107d653bd9102c4836755dfda6d52555b6ceaa5b26a2b1428`.
- The raw file is kept outside the tracked tree, in the main checkout's `.local/receipts-raw/2026-10-11-second-law/`.
