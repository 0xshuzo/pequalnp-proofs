import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139848_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_139848_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_139848 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14758295978034331647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_139848_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139848_aux.wit], by decide, by decide +kernel⟩
