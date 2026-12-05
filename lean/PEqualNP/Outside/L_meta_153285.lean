import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153285_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_153285_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_153285 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085086099896733455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_153285_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153285_aux.wit], by decide, by decide +kernel⟩
