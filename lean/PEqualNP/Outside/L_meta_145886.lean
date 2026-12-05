import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145886_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [2, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_145886_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_145886 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313185716039872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_145886_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145886_aux.wit], by decide, by decide +kernel⟩
