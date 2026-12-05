import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170714_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [0]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [11, 9]⟩], 12⟩
end PEqualNP.Outside.L_meta_170714_aux

open PEqualNP.Outside.L_meta_170714_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_170714 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914690091192661 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
