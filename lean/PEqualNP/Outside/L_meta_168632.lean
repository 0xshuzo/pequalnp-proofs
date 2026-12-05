import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168632_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [5, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_168632_aux

open PEqualNP.Outside.L_meta_168632_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_168632 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23179938496512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
