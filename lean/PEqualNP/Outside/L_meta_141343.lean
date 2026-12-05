import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141343_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [9]⟩
  ], 10⟩

end PEqualNP.Outside.L_meta_141343_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_141343 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280376324128563 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141343_aux.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141343_aux.witness]
