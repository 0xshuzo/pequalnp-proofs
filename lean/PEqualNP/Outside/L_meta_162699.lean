import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_162699_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[
  ⟨.or, [4, 5]⟩,
  ⟨.or, [6, 3]⟩,
  ⟨.not, [6]⟩,
  ⟨.or, [0, 1]⟩,
  ⟨.and, [8, 1]⟩,
  ⟨.and, [9, 8]⟩,
  ⟨.or, [10, 7]⟩,
  ⟨.and, [12, 11]⟩
], 13⟩
end PEqualNP.Outside.L_meta_162699_aux

open PEqualNP.Outside.L_meta_162699_aux in
theorem PEqualNP.Outside.L_meta_162699 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (61132 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
