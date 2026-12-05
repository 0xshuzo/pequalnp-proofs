import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168070_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [6, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_168070_aux

open PEqualNP.Outside.L_meta_168070_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_168070 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744057388675888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
