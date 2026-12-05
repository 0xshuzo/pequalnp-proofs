import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141337_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_141337_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_141337 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374386239696465646 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_141337_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141337_aux.wit], by decide, by decide +kernel⟩
