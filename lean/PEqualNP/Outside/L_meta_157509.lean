import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157509_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [4, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_157509_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_157509 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446497787399831552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_157509_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157509_aux.wit], by decide, by decide +kernel⟩
