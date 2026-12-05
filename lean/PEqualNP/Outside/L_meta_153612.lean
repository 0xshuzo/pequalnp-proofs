import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153612_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [9, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_153612_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_153612 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084954900780853930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_153612_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153612_aux.wit], by decide, by decide +kernel⟩
