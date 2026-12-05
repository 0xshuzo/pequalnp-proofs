import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141896_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_141896_aux

open PEqualNP.Outside.L_meta_141896_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_141896 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72057589759540476 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
