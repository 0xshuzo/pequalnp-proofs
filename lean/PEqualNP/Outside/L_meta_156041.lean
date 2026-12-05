import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156041_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_156041_aux

open PEqualNP.Outside.L_meta_156041_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_156041 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3722313727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
