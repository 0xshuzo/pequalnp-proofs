import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166195_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_166195_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_166195 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6075444203264954448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_166195_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166195_aux.wit], by decide, by decide +kernel⟩
