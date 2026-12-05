import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156653_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [0]⟩, ⟨.and, [9, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_156653_aux

open PEqualNP.Outside.L_meta_156653_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_156653 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914691236189440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
