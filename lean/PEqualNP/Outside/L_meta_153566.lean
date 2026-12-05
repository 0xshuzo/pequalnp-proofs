import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153566_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [8, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_153566_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_153566 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069413601264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_153566_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153566_aux.wit], by decide, by decide +kernel⟩
