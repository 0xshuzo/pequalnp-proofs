import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144912_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_144912_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_144912 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967954632605695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_144912_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144912_aux.wit], by decide, by decide +kernel⟩
