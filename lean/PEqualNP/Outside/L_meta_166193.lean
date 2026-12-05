import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166193_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [2, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_166193_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_166193 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373262547672035568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_166193_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166193_aux.wit], by decide, by decide +kernel⟩
