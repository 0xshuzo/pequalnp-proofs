import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156616_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [10]⟩], 11⟩
end PEqualNP.Outside.L_meta_156616_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_156616 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872493028672536415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_156616_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156616_aux.wit], by decide, by decide +kernel⟩
