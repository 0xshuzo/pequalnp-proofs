import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141334_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_141334_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_141334 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650246106647050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_141334_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141334_aux.wit], by decide, by decide +kernel⟩
