import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158970_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [4]⟩, ⟨.and, [11, 12]⟩], 13⟩
end PEqualNP.Outside.L_meta_158970_aux

open PEqualNP.Outside.L_meta_158970_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_158970 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280783487000415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
