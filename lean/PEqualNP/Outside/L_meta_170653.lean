import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170653_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [4]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [3, 12]⟩], 13⟩
end PEqualNP.Outside.L_meta_170653_aux

open PEqualNP.Outside.L_meta_170653_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_170653 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149987759914548992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
