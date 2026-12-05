import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153915_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [1]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [12, 10]⟩], 13⟩
end PEqualNP.Outside.L_meta_153915_aux

open PEqualNP.Outside.L_meta_153915_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_153915 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521881195066112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
