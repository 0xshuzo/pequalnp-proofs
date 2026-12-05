import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146153_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.not, [2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [9, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_146153_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_146153 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6917353103096217600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_146153_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146153_aux.wit], by decide, by decide +kernel⟩
