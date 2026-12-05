import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158877_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[
  ⟨.or, [5, 1]⟩,
  ⟨.or, [6, 0]⟩,
  ⟨.and, [4, 7]⟩,
  ⟨.or, [3, 2]⟩,
  ⟨.not, [8]⟩,
  ⟨.not, [10]⟩,
  ⟨.and, [9, 11]⟩
], 12⟩
end PEqualNP.Outside.L_meta_158877_aux

open PEqualNP.Outside.L_meta_158877_aux in
theorem PEqualNP.Outside.L_meta_158877 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442240478089838592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
