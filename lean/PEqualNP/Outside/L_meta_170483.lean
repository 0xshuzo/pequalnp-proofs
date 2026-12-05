import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170483_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [9, 8]⟩], 10⟩
end PEqualNP.Outside.L_meta_170483_aux

open PEqualNP.Outside.L_meta_170483_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_170483 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216923605970632896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
