import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170525_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [5, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 9]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [12, 10]⟩], 13⟩
end PEqualNP.Outside.L_meta_170525_aux

open PEqualNP.Outside.L_meta_170525_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_170525 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3526371491756126256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
