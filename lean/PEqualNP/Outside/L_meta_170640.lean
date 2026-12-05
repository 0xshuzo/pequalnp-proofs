import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170640_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [10, 8]⟩], 11⟩
end PEqualNP.Outside.L_meta_170640_aux

open PEqualNP.Outside.L_meta_170640_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_170640 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085031140661002240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
