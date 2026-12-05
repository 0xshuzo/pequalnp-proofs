import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141114_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.not, [0]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_141114_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_141114 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5519032975360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_141114_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141114_aux.wit], by decide, by decide +kernel⟩
