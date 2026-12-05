import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169597_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.not, [0]⟩, ⟨.not, [2]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_169597_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_169597 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592352190978 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_169597_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169597_aux.wit], by decide, by decide +kernel⟩
