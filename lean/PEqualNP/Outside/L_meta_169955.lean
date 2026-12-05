import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169955_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [4]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [11, 9]⟩], 12⟩
end PEqualNP.Outside.L_meta_169955_aux

open PEqualNP.Outside.L_meta_169955_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_169955 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157442765139742736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
