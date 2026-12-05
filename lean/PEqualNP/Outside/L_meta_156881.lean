import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156881_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩
end PEqualNP.Outside.L_meta_156881_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_156881 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355225246105600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_156881_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156881_aux.wit], by decide, by decide +kernel⟩
