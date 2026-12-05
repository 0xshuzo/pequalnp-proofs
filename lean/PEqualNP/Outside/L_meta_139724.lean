import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139724_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [1]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_139724_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_139724 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689067335470166834 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_139724_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139724_aux.wit], by decide, by decide +kernel⟩
