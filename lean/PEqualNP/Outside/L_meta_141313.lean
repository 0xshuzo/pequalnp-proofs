import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141313_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [7, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_141313_aux

open PEqualNP.Outside.L_meta_141313_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_141313 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388630565416652 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
