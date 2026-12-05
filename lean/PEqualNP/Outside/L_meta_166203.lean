import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166203_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [6, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_166203_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_166203 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914691218625604 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_166203_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166203_aux.wit], by decide, by decide +kernel⟩
