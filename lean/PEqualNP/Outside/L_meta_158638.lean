import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158638_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [2, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_158638_aux

open PEqualNP.Outside.L_meta_158638_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_158638 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226341405820778736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
