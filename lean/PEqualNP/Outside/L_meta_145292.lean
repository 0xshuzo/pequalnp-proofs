import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145292_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [10, 3]⟩], 11⟩
end PEqualNP.Outside.L_meta_145292_aux

open PEqualNP.Outside.L_meta_145292_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_145292 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374963560880065536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
