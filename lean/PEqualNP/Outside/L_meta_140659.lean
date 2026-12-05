import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140659_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [0, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_140659_aux

open PEqualNP.Outside.L_meta_140659_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_140659 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297917688348080890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
