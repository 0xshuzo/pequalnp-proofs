import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153324_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 1]⟩], 13⟩
end PEqualNP.Outside.L_meta_153324_aux

open PEqualNP.Outside.L_meta_153324_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_153324 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395257822578828 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
