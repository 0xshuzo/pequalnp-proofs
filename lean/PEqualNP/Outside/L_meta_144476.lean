import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144476_aux

def witC : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_144476_aux

theorem PEqualNP.Outside.L_meta_144476 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4244373504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) :=
  ⟨PEqualNP.Outside.L_meta_144476_aux.witC,
   by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144476_aux.witC],
   by decide,
   by decide +kernel⟩
