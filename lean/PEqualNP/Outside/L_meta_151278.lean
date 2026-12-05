import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151278_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [4, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_151278_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_151278 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446686954939468812 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_151278_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151278_aux.wit], by decide, by decide +kernel⟩
