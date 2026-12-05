import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156267_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.not, [0]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_156267_aux

open PEqualNP.Outside.L_meta_156267_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_156267 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872228113658022410 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
