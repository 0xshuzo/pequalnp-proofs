import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141336_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩], 9⟩
end PEqualNP.Outside.L_meta_141336_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_141336 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (64424513295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_141336_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141336_aux.wit], by decide, by decide +kernel⟩
