import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155873_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [5, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_155873_aux

open PEqualNP.Outside.L_meta_155873_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_155873 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689349690911896575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
