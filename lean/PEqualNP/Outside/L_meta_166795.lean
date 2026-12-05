import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166795_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [1]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_166795_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_166795 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56281251446784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_166795_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166795_aux.wit], by decide, by decide +kernel⟩
