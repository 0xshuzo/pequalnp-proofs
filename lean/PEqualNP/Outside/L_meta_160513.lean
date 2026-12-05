import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160513_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[
  ⟨.and, [5, 4]⟩,
  ⟨.and, [6, 0]⟩,
  ⟨.or, [0, 2]⟩,
  ⟨.not, [8]⟩,
  ⟨.and, [2, 7]⟩,
  ⟨.or, [10, 9]⟩,
  ⟨.not, [11]⟩
], 12⟩
end PEqualNP.Outside.L_meta_160513_aux

open PEqualNP.Outside.L_meta_160513_aux in
theorem PEqualNP.Outside.L_meta_160513 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6510792167176993530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
