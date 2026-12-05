import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169999_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_169999_aux

open PEqualNP.Outside.L_meta_169999_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_169999 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18376374255773679615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
