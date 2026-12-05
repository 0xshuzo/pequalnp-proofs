import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147335_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [4]⟩, ⟨.not, [7]⟩, ⟨.not, [9]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_147335_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_147335 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281200098803712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_147335_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147335_aux.wit], by decide, by decide +kernel⟩
