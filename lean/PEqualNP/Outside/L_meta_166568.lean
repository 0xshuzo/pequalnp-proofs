import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166568_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [5, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_166568_aux

open PEqualNP.Outside.L_meta_166568_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_166568 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446567464637628160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
