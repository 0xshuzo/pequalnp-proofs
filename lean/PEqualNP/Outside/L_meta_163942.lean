import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163942_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[
  ⟨.or, [5, 1]⟩,
  ⟨.and, [6, 3]⟩,
  ⟨.or, [7, 2]⟩,
  ⟨.not, [0]⟩,
  ⟨.not, [5]⟩,
  ⟨.or, [8, 10]⟩,
  ⟨.and, [9, 11]⟩,
  ⟨.or, [12, 7]⟩
], 13⟩
end PEqualNP.Outside.L_meta_163942_aux

open PEqualNP.Outside.L_meta_163942_aux in
theorem PEqualNP.Outside.L_meta_163942 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18397485200584334677 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
