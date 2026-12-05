import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153918_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 1]⟩], 11⟩
end PEqualNP.Outside.L_meta_153918_aux

open PEqualNP.Outside.L_meta_153918_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_153918 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14701099404623137860 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
