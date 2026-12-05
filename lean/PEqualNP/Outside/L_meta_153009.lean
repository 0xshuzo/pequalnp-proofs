import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153009_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_153009_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_153009 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14987856412707622911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_153009_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153009_aux.wit], by decide, by decide +kernel⟩
