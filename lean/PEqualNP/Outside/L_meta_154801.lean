import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154801_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [3, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_154801_aux

open PEqualNP.Outside.L_meta_154801_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_154801 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379471541375139836 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
