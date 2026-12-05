import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152298_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩
end PEqualNP.Outside.L_meta_152298_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_152298 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872316419619381119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_152298_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152298_aux.wit], by decide, by decide +kernel⟩
