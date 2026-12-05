import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170437_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [3, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_170437_aux

open PEqualNP.Outside.L_meta_170437_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_170437 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375529817969459114 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
