import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152299_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.not, [2]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [10, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_152299_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_152299 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062260297794193930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_152299_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152299_aux.wit], by decide, by decide +kernel⟩
