import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156721_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_156721_aux

open PEqualNP.Outside.L_meta_156721_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_156721 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (225382703877372 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
