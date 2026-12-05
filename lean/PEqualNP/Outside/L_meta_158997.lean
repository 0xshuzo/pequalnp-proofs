import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158997_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[
  ⟨.and, [1, 3]⟩,
  ⟨.or, [3, 0]⟩,
  ⟨.not, [7]⟩,
  ⟨.or, [8, 6]⟩,
  ⟨.and, [9, 4]⟩
], 10⟩
end PEqualNP.Outside.L_meta_158997_aux

open PEqualNP.Outside.L_meta_158997_aux in
theorem PEqualNP.Outside.L_meta_158997 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14723674560185827328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
