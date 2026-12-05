import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168813_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_168813_aux

open PEqualNP.Outside.L_meta_168813_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_168813 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709548543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
