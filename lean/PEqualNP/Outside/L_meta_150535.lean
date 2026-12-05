import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150535_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [0, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_150535_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_150535 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263652007446698 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_150535_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150535_aux.wit], by decide, by decide +kernel⟩
