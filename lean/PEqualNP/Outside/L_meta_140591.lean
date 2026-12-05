import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140591_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_140591_aux

open PEqualNP.Outside.L_meta_140591_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_140591 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57421771435723980 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
