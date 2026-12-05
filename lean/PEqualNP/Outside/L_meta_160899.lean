import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160899_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 6]⟩, ⟨.not, [10]⟩], 11⟩
end PEqualNP.Outside.L_meta_160899_aux

open PEqualNP.Outside.L_meta_160899_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_160899 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348866483633983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
