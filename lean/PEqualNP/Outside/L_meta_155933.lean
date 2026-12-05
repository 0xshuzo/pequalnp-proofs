import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155933_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_155933_aux

open PEqualNP.Outside.L_meta_155933_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_155933 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072350662400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
