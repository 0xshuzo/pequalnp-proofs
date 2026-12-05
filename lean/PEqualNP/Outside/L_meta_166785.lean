import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166785_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [6]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [12, 9]⟩], 13⟩
end PEqualNP.Outside.L_meta_166785_aux

open PEqualNP.Outside.L_meta_166785_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_166785 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608480565844707079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
