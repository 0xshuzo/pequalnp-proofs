import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168276_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [10, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [11, 12]⟩], 13⟩
end PEqualNP.Outside.L_meta_168276_aux

open PEqualNP.Outside.L_meta_168276_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_168276 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738311253542371327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
