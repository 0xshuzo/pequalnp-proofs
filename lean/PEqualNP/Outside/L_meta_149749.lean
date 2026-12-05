import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149749_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [10, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_149749_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_149749 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446649518572874410 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_149749_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149749_aux.wit], by decide, by decide +kernel⟩
