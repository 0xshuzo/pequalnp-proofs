import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146586_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [5, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_146586_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_146586 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158509295216361472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_146586_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146586_aux.wit], by decide, by decide +kernel⟩
