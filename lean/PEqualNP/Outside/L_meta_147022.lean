import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147022_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_147022_aux

open PEqualNP.Outside.L_meta_147022_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_147022 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3529750068804220156 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
