import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141722_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [6, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_141722_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_141722 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10342674360942759816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_141722_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141722_aux.wit], by decide, by decide +kernel⟩
