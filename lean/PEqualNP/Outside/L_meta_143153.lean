import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143153_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [2, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_143153_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_143153 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361623818885439648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_143153_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_143153_aux.wit], by decide, by decide +kernel⟩
