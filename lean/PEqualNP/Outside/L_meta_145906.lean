import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145906_aux

def witC : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [5, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_145906_aux

theorem PEqualNP.Outside.L_meta_145906 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16492674416640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_145906_aux.witC,
   by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145906_aux.witC],
   by decide,
   by decide +kernel⟩
