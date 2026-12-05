import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170487_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_170487_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_170487 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72052070726761210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_170487_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170487_aux.wit], by decide, by decide +kernel⟩
