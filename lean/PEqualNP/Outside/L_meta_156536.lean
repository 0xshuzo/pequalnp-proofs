import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156536_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_156536_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_156536 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157380070937458936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_156536_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156536_aux.wit], by decide, by decide +kernel⟩
