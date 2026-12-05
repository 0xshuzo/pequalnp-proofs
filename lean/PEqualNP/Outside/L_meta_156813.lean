import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156813_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[
  ⟨.or, [3, 5]⟩,
  ⟨.and, [6, 1]⟩,
  ⟨.and, [4, 7]⟩,
  ⟨.and, [0, 8]⟩,
  ⟨.or, [2, 3]⟩,
  ⟨.and, [9, 10]⟩
], 11⟩
end PEqualNP.Outside.L_meta_156813_aux

open PEqualNP.Outside.L_meta_156813_aux in
theorem PEqualNP.Outside.L_meta_156813 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9835861588458864640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
