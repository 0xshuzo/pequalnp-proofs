import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152611_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [7, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_152611_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_152611 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (131354981332736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_152611_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152611_aux.wit], by decide, by decide +kernel⟩
