import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166684_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.not, [12]⟩], 13⟩
end PEqualNP.Outside.L_meta_166684_aux

open PEqualNP.Outside.L_meta_166684_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_166684 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13258564046607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
