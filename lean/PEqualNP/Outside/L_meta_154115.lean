import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154115_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_154115_aux

open PEqualNP.Outside.L_meta_154115_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_154115 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395259017187264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
