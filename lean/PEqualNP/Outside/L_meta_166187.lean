import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166187_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.not, [2]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [7, 11]⟩, ⟨.not, [12]⟩], 13⟩
end PEqualNP.Outside.L_meta_166187_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_166187 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085032171470058483 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_166187_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166187_aux.wit], by decide, by decide +kernel⟩
