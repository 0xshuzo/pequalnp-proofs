import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145949_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [0, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_145949_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_145949 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3038428548599294634 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_145949_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145949_aux.wit], by decide, by decide +kernel⟩
