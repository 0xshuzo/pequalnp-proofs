import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166191_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [4]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [9, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_166191_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_166191 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659530246579204015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_166191_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166191_aux.wit], by decide, by decide +kernel⟩
