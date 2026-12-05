import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141504_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_141504_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_141504 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216159773593488588 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_141504_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141504_aux.wit], by decide, by decide +kernel⟩
