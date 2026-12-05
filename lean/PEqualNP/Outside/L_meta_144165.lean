import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144165_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [7, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_144165_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_144165 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403900029324492 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_144165_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144165_aux.wit], by decide, by decide +kernel⟩
