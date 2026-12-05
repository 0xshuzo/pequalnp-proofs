import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146585_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [9, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_146585_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_146585 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4955161099772380356 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_146585_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146585_aux.wit], by decide, by decide +kernel⟩
