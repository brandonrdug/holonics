# Independent resident Word regions

Base14e582b2770cba924b8d362665cc49eda8d1b670 plus the five frozen CUDA inputs copied under source/. All412 compiler inputs are bound by SOURCE.tsv. Producer active host/pressure/World changes are excluded.

The existing ResidentWord::forward consumes prepare -> enqueue -> acknowledge. One independent complete Word runs per CUDA block on one Card; current numerical body is byte-identical to the base (BODY_ASSOCIATION.json). Publication/store/moment Card ownership is checked, immutable inputs are borrowed until acknowledgement, mutable output/status buffers are distinct, and no partial host vector escapes a failed acknowledgement. Singleton forward uses this same entry. The seven-pointer region table is charged as transfer bytes.

Native control: two distinct known-truth source passages, complete forward-record equality against their own singleton GPU execution, and exact receiving anchors/end change against native charted Words. It asserts the actual two-block realization. One executed control PASS, zero failures/ignored. Separate existing heterogeneous-unit actual native conditional panel comparison/publication/free-continuation control PASS. Required workspace/all-targets checks, guard lints and all77 doctests PASS.

Wall99507159499ns; frozen projection192162796938ns, fixed192163ms guard; measured/projected99507159499/192162796938. Four build/Rayon threads,8GiB no-swap reservation. Mixed compiler/native/Gate cgroup peak3332288512bytes, all memory events zero. This peak is NOT execution-only RAM. Execution-only RSS, whole-card/context VRAM, achieved occupancy/overlap and inclusive runtime benefit were not measured in this correctness loop. Original log SHA9cc1b93bb71e3bce37e28410e6bea8c0ce01ab978706ac5976d534cf95f47278. Source unchanged at exit0.

This establishes the existing lattice port component, whose supported domain includes the control's h=G=1. It does NOT establish current recorded G2/non-dyadic pressure/independent recording lattice support, whole resident physical J/E, coupled World/J, performance or useful learning. Callable native physical section/export/import remains producer-owned and is the next consuming dependency.

Copied local paths are sanitized as $WORKSPACE/$MAIN. ORIGINAL_HASHES.json preserves raw original associations; INDEX.tsv hashes these public copies. Private immutable originals remain .local/athena-cuda-01a12df7/resident-regions-validation-v1. No source-derived private data or conversations are included.
