import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143234_aux

def witC : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [1, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_143234_aux

theorem PEqualNP.Outside.L_meta_143234 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592453246976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_143234_aux.witC,
   by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_143234_aux.witC],
   by decide,
   by decide +kernel⟩
