import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147336_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_147336_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_147336 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742977066805760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_147336_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147336_aux.wit], by decide, by decide +kernel⟩
