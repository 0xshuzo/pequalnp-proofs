import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155369_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩, ⟨.or, [1, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_155369_aux

open PEqualNP.Outside.L_meta_155369_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_155369 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771750702111784959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
