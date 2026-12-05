import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157390_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[
  ⟨.or, [0, 3]⟩,
  ⟨.not, [1]⟩,
  ⟨.not, [7]⟩,
  ⟨.or, [4, 5]⟩,
  ⟨.and, [9, 6]⟩,
  ⟨.or, [8, 10]⟩
], 11⟩
end PEqualNP.Outside.L_meta_157390_aux

open PEqualNP.Outside.L_meta_157390_aux in
theorem PEqualNP.Outside.L_meta_157390 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958926089899212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
