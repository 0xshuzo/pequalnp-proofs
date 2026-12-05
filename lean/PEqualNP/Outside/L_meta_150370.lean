import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150370_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_150370_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_150370 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756269304085217280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_150370_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150370_aux.wit], by decide, by decide +kernel⟩
