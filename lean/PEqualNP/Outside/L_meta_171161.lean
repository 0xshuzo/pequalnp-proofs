import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171161_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 8]⟩], 12⟩
end PEqualNP.Outside.L_meta_171161_aux

open PEqualNP.Outside.L_meta_171161_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_171161 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446686902540094464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
