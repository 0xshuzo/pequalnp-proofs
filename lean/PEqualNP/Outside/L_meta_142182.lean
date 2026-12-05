import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142182_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_142182_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_142182 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389322297992282112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_142182_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142182_aux.wit], by decide, by decide +kernel⟩
