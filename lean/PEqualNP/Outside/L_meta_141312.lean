import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141312_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [8, 7]⟩], 9⟩
end PEqualNP.Outside.L_meta_141312_aux

open PEqualNP.Outside.L_meta_141312_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_141312 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835198795991777280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
