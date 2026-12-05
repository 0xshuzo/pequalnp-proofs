import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158158_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[
  ⟨.not, [1]⟩,
  ⟨.or, [6, 5]⟩,
  ⟨.or, [4, 7]⟩,
  ⟨.and, [8, 2]⟩,
  ⟨.not, [3]⟩,
  ⟨.or, [9, 10]⟩
], 11⟩
end PEqualNP.Outside.L_meta_158158_aux

open PEqualNP.Outside.L_meta_158158_aux in
theorem PEqualNP.Outside.L_meta_158158 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365863670214504703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
