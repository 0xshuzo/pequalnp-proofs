import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155095_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.not, [1]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [5, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_155095_aux

open PEqualNP.Outside.L_meta_155095_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_155095 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070270432003 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
