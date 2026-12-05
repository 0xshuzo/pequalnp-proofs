import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158500_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_158500_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_158500 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (825438515 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_158500_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158500_aux.wit], by decide, by decide +kernel⟩
