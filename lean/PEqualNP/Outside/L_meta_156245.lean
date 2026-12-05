import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156245_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_156245_aux

open PEqualNP.Outside.L_meta_156245_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_156245 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445674253190443776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
