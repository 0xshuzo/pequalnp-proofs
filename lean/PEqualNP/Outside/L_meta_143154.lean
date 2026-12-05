import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143154_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [5, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_143154_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_143154 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958629738283008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_143154_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_143154_aux.wit], by decide, by decide +kernel⟩
