import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141513_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_141513_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_141513 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446686902527511552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_141513_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141513_aux.wit], by decide, by decide +kernel⟩
