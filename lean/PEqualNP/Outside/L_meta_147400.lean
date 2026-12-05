import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147400_aux

def witC : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [4, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 7]⟩], 11⟩

end PEqualNP.Outside.L_meta_147400_aux

theorem PEqualNP.Outside.L_meta_147400 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374910782895868928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_147400_aux.witC,
   by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147400_aux.witC],
   by decide,
   by decide +kernel⟩
