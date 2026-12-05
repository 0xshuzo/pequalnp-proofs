import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166190_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [9, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_166190_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_166190 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529402693189632000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_166190_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166190_aux.wit], by decide, by decide +kernel⟩
