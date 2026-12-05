import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148378_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [4, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_148378_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_148378 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462599810777088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_148378_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148378_aux.wit], by decide, by decide +kernel⟩
