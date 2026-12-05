import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169088_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩], 12⟩
end PEqualNP.Outside.L_meta_169088_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_169088 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18350479631674507264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_169088_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169088_aux.wit], by decide, by decide +kernel⟩
