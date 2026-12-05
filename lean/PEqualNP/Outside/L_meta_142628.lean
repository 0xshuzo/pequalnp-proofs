import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142628_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.not, [1]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_142628_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_142628 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131612394020339712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_142628_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142628_aux.wit], by decide, by decide +kernel⟩
