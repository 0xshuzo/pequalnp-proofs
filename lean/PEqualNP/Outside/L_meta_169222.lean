import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169222_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [3, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_169222_aux

open PEqualNP.Outside.L_meta_169222_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_169222 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2233819501093207808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
