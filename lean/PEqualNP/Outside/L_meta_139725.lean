import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139725_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [8, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_139725_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_139725 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738576151411455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_139725_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139725_aux.wit], by decide, by decide +kernel⟩
