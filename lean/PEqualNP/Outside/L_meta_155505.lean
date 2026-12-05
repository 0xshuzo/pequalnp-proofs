import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155505_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.not, [1]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_155505_aux

open PEqualNP.Outside.L_meta_155505_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_155505 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3745644669090608123 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
