import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145275_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.not, [5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_145275_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_145275 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217020522758668287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_145275_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145275_aux.wit], by decide, by decide +kernel⟩
