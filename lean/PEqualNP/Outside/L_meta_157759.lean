import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157759_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [10, 6]⟩], 11⟩
end PEqualNP.Outside.L_meta_157759_aux

open PEqualNP.Outside.L_meta_157759_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_157759 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18212768828193030336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
