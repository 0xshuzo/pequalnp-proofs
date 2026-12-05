import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155629_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [5]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_155629_aux

open PEqualNP.Outside.L_meta_155629_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_155629 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297791854480427144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
