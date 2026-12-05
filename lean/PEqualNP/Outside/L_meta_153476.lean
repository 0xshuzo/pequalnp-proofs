import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153476_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [1, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_153476_aux

open PEqualNP.Outside.L_meta_153476_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_153476 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757413950665317853 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
