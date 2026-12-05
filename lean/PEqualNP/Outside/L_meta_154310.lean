import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154310_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [5]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_154310_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_154310 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446603890271955626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_154310_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154310_aux.wit], by decide, by decide +kernel⟩
