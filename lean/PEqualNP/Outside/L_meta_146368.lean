import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146368_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_146368_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_146368 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382473035711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_146368_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146368_aux.wit], by decide, by decide +kernel⟩
