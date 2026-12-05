import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154916_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_154916_aux

open PEqualNP.Outside.L_meta_154916_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_154916 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152641129141698815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
