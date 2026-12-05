import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152297_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [1]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_152297_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_152297 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389317904227367731 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152297_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152297_aux.wit], by decide, by decide +kernel⟩
