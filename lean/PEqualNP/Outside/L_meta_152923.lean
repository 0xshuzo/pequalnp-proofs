import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152923_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 0]⟩], 11⟩
end PEqualNP.Outside.L_meta_152923_aux

open PEqualNP.Outside.L_meta_152923_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_152923 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11718966710368346658 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
