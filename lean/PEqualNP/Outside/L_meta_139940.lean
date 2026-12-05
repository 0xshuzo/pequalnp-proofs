import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139940_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [9]⟩], 10⟩
end PEqualNP.Outside.L_meta_139940_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_139940 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392700053534801727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_139940_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139940_aux.wit], by decide, by decide +kernel⟩
