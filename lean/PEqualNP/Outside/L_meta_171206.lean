import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171206_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [4]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [8, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_171206_aux

open PEqualNP.Outside.L_meta_171206_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_171206 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413191965270133896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
