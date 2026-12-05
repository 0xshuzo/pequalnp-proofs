import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153184_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.not, [5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_153184_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_153184 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18429010054955990976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_153184_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153184_aux.wit], by decide, by decide +kernel⟩
