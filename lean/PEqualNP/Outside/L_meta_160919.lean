import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160919_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 7]⟩, ⟨.not, [10]⟩], 11⟩
end PEqualNP.Outside.L_meta_160919_aux

open PEqualNP.Outside.L_meta_160919_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_160919 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (105549143433215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
