import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147266_aux

def witC : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [4, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [5]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [12, 10]⟩], 13⟩

end PEqualNP.Outside.L_meta_147266_aux

theorem PEqualNP.Outside.L_meta_147266 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757382013894848752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_147266_aux.witC,
   by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147266_aux.witC],
   by decide,
   by decide +kernel⟩
