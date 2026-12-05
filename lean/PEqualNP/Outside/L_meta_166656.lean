import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166656_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [5, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_166656_aux

open PEqualNP.Outside.L_meta_166656_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_166656 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1248961641974857728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
