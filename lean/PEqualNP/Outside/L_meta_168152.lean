import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168152_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [12, 9]⟩], 13⟩
end PEqualNP.Outside.L_meta_168152_aux

open PEqualNP.Outside.L_meta_168152_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_168152 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440833008077949128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
