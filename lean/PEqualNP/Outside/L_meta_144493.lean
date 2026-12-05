import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144493_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_144493_aux

open PEqualNP.Outside.L_meta_144493_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_144493 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574532515718823935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
