import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156585_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_156585_aux

open PEqualNP.Outside.L_meta_156585_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_156585 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67555026074088432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
