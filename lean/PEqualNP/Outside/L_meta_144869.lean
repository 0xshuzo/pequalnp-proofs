import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144869_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [5, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_144869_aux

open PEqualNP.Outside.L_meta_144869_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_144869 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073524215808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
