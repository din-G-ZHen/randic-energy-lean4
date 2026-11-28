import RandicEnergy

/-!
# Axiom Audit for the Randić Energy Formalization

Run with `lake env lean CheckAxioms.lean` to verify that every headline theorem
depends solely on the three standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`, zero custom axioms, and no `Lean.trustCompiler`.
-/

open RandicEnergy

#print axioms randicEnergy_cycleGraph_closed
#print axioms randicEnergy_pathGraph
#print axioms randicEnergy_sunGraph
#print axioms randicEnergy_doubleSunGraph
#print axioms randicEnergy_doubleSunGraph_le_gfbRef
#print axioms randicEnergy_doubleSunGraph_lt_gfbRef_of_unbalanced
#print axioms gfbStrict_subdividedDoubleSun_one
#print axioms randicEnergy_lt_div_sqrt2
#print axioms randicEnergy_lt_div_sqrt2_iff_not_K2_P4
#print axioms randicEnergy_multihub_le
#print axioms gfbStrict_of_hubCount_odd
#print axioms gfbStrict_of_hubCount_even
#print axioms gfbStrict_of_chemicalGraph
#print axioms gfbStrict_of_hasNo12Edge
#print axioms gfbStrict_of_minDegree_ge_two
#print axioms randicEnergy_polar_certificate
