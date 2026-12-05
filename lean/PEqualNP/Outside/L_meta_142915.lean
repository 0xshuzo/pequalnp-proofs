import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142915_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [4, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_142915_aux

open PEqualNP.Outside.L_meta_142915_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_142915 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446603340516130816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
