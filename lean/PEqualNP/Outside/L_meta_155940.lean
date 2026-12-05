import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155940_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[
  ⟨.or, [2, 3]⟩,
  ⟨.not, [0]⟩,
  ⟨.and, [3, 7]⟩,
  ⟨.not, [6]⟩,
  ⟨.or, [9, 8]⟩
], 10⟩
end PEqualNP.Outside.L_meta_155940_aux

open PEqualNP.Outside.L_meta_155940_aux in
theorem PEqualNP.Outside.L_meta_155940 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6129211142214472975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
