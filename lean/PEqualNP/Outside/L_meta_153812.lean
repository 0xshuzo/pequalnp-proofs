import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153812_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_153812_aux

open PEqualNP.Outside.L_meta_153812_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_153812 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422630688490192640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
