import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156299_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_156299_aux

open PEqualNP.Outside.L_meta_156299_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_156299 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073705422847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
