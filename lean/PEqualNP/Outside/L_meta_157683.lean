import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157683_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[
  ⟨.and, [5, 1]⟩,
  ⟨.and, [0, 6]⟩,
  ⟨.or, [1, 0]⟩,
  ⟨.not, [8]⟩,
  ⟨.or, [9, 7]⟩,
  ⟨.not, [2]⟩,
  ⟨.and, [11, 10]⟩
], 12⟩
end PEqualNP.Outside.L_meta_157683_aux

open PEqualNP.Outside.L_meta_157683_aux in
theorem PEqualNP.Outside.L_meta_157683 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (651061555407945985 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
