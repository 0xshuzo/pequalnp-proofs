import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140783_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [4, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_140783_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_140783 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365598692207165440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_140783_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140783_aux.wit], by decide, by decide +kernel⟩
