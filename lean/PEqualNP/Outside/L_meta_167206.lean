import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167206_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_167206_aux

open PEqualNP.Outside.L_meta_167206_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_167206 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281410551152640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
