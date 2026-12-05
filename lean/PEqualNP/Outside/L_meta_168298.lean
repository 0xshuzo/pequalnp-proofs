import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168298_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_168298_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_168298 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57421772862871005 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_168298_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168298_aux.wit], by decide, by decide +kernel⟩
