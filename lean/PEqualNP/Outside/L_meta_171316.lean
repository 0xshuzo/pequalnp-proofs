import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171316_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_171316_aux

open PEqualNP.Outside.L_meta_171316_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_171316 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395259019218911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
