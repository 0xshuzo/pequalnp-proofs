import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168588_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [3, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_168588_aux

open PEqualNP.Outside.L_meta_168588_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_168588 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859430559488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
