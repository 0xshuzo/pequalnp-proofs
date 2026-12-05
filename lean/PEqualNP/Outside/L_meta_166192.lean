import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166192_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_166192_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_166192 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4037058720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_166192_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166192_aux.wit], by decide, by decide +kernel⟩
