import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146070_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [10, 0]⟩], 11⟩
end PEqualNP.Outside.L_meta_146070_aux

open PEqualNP.Outside.L_meta_146070_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_146070 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297793467956496896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
