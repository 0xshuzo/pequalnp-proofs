import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166647_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[
  ⟨.and, [1, 0]⟩,
  ⟨.or, [6, 2]⟩,
  ⟨.not, [7]⟩,
  ⟨.and, [8, 3]⟩,
  ⟨.and, [9, 0]⟩,
  ⟨.or, [5, 10]⟩,
  ⟨.and, [11, 4]⟩
], 12⟩
end PEqualNP.Outside.L_meta_166647_aux

open PEqualNP.Outside.L_meta_166647_aux in
theorem PEqualNP.Outside.L_meta_166647 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462598766395392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
