import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170934_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [10, 12]⟩], 13⟩
end PEqualNP.Outside.L_meta_170934_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_170934 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17654390914757427200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_170934_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170934_aux.wit], by decide, by decide +kernel⟩
