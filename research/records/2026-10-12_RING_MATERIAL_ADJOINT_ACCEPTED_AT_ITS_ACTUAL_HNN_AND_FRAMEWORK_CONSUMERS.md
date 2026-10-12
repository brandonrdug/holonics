# The ring material adjoint at its actual HNN and Framework consumers

**Date.** October 12. **Grade.** [formal-checked], scoped to the new conditional theorem.

At `7ba84db1c`, the existing `HNN/Word` owner adds the material tangent of its element step.
For the implicit variation and its producing adjoint equation,

```text
u - K* u/2 = g,
delta_s - K delta_s/2 - delta_K s/2 = delta_K b/2 + delta_Wc c
=> <g, delta_s> = <u, delta_K (b+s)/2 + delta_Wc c>.
```

This is `reaction_stage_material_adjoint`; it extends the existing element-adjoint owner.
The full changed source, actual HNN entry and actual default Framework import consumer passed
with standard axioms only. The theorem assumes those two equations; it supplies neither
invertibility nor derivative existence and gives no derivative of chart recalculation or splitting.

The [accepted source/evidence subset](receipts/2026-10-12-ring-material-adjoint-accepted/README.md)
keeps exact input, output, resource and release evidence, together with both incomplete cache
preparations. Unchanged accepted providers were reused. The Framework charged peak was constrained
at its ceiling, separately from its child RSS. No native replay was needed for local integration.

The Rust ring-return candidates retain their separate exact/lattice, normalization, publication
and resource grades. This formal subset does not close the production ring join or general retention.
