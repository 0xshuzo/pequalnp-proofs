import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169314_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_169314_aux

open PEqualNP.Outside.L_meta_169314_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_169314 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459565876460912640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
