import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149879_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_149879_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_149879 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297818344407101680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_149879_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149879_aux.wit], by decide, by decide +kernel⟩
