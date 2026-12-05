import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145013_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.not, [0]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [6, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_145013_aux

open PEqualNP.Outside.L_meta_145013_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_145013 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437173778469158860 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
