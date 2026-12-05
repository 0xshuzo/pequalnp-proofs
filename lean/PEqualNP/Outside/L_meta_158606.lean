import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158606_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [10]⟩], 11⟩
end PEqualNP.Outside.L_meta_158606_aux

open PEqualNP.Outside.L_meta_158606_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_158606 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (366292768346428757 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
