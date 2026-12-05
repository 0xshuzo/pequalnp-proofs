import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144265_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_144265_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_144265 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757320200119123968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_144265_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144265_aux.wit], by decide, by decide +kernel⟩
