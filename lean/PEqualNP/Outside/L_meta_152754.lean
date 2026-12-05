import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152754_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_152754_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_152754 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073692773119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_152754_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152754_aux.wit], by decide, by decide +kernel⟩
