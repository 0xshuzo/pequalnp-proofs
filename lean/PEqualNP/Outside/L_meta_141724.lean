import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141724_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [0, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_141724_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_141724 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073687203498 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_141724_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141724_aux.wit], by decide, by decide +kernel⟩
