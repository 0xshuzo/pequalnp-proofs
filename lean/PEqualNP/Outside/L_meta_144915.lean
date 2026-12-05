import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144915_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [8]⟩], 9⟩
end PEqualNP.Outside.L_meta_144915_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_144915 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4035005360442914815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_144915_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144915_aux.wit], by decide, by decide +kernel⟩
