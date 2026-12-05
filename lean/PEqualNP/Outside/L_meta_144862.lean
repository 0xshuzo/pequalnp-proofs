import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144862_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩], 9⟩
end PEqualNP.Outside.L_meta_144862_aux

open PEqualNP.Outside.L_meta_144862_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_144862 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1095216664575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
