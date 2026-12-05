import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152546_aux

def witC : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [0, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [12, 5]⟩], 13⟩

end PEqualNP.Outside.L_meta_152546_aux

theorem PEqualNP.Outside.L_meta_152546 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072244537517 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_152546_aux.witC,
   by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152546_aux.witC],
   by decide,
   by decide +kernel⟩
