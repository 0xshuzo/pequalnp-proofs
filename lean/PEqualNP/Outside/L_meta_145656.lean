import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145656_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_145656_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_145656 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6917247554274918400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_145656_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145656_aux.wit], by decide, by decide +kernel⟩
