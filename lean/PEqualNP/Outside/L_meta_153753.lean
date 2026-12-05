import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153753_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [10]⟩, ⟨.or, [6, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_153753_aux

open PEqualNP.Outside.L_meta_153753_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_153753 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527612320720337919 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
