import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140782_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [1, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_140782_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_140782 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757394932550126720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_140782_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140782_aux.wit], by decide, by decide +kernel⟩
