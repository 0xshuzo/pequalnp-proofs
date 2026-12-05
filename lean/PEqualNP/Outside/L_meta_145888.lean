import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145888_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [9]⟩], 10⟩
end PEqualNP.Outside.L_meta_145888_aux

open PEqualNP.Outside.L_meta_145888_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_145888 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3690474735264595967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
