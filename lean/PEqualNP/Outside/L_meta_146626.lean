import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146626_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_146626_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_146626 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (778008707099003596 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_146626_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146626_aux.wit], by decide, by decide +kernel⟩
