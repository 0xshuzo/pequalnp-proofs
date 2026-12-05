import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145227_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 0]⟩], 9⟩
end PEqualNP.Outside.L_meta_145227_aux

open PEqualNP.Outside.L_meta_145227_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_145227 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18350759640635714218 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
