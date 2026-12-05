import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168943_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [5, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_168943_aux

open PEqualNP.Outside.L_meta_168943_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_168943 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462620207677440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
