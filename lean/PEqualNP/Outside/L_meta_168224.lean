import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168224_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [5, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_168224_aux

open PEqualNP.Outside.L_meta_168224_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_168224 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689498931579846656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
