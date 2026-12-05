import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156794_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_156794_aux

open PEqualNP.Outside.L_meta_156794_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_156794 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779573202940 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
