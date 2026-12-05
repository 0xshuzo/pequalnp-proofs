import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170691_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [3]⟩, ⟨.or, [11, 12]⟩], 13⟩
end PEqualNP.Outside.L_meta_170691_aux

open PEqualNP.Outside.L_meta_170691_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_170691 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446731979081643263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
