import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158120_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [2, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_158120_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_158120 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363893315312808191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_158120_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158120_aux.wit], by decide, by decide +kernel⟩
