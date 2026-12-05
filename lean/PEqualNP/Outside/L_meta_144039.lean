import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144039_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [8]⟩], 9⟩
end PEqualNP.Outside.L_meta_144039_aux

open PEqualNP.Outside.L_meta_144039_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_144039 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71782711852729855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
