import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141757_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [0, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_141757_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_141757 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382438824096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_141757_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141757_aux.wit], by decide, by decide +kernel⟩
