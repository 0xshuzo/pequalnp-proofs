import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152588_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_152588_aux

open PEqualNP.Outside.L_meta_152588_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_152588 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (33496037616844680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
