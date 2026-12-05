import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168154_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.not, [4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [5, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_168154_aux

open PEqualNP.Outside.L_meta_168154_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_168154 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297922099363708928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
