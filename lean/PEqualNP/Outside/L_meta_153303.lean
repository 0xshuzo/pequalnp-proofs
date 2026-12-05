import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153303_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [2]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [4, 12]⟩], 13⟩
end PEqualNP.Outside.L_meta_153303_aux

open PEqualNP.Outside.L_meta_153303_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_153303 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446479160126672652 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
