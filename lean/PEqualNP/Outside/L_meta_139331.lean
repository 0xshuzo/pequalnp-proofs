import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139331_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩], 8⟩
end PEqualNP.Outside.L_meta_139331_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_139331 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608480567731124087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_139331_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139331_aux.wit], by decide, by decide +kernel⟩
