import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155897_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_155897_aux

open PEqualNP.Outside.L_meta_155897_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_155897 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9847824962175008928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
