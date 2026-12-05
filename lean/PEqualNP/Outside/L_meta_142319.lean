import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142319_aux

def witC : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 2]⟩], 10⟩

end PEqualNP.Outside.L_meta_142319_aux

theorem PEqualNP.Outside.L_meta_142319 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835321938072829952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_142319_aux.witC,
   by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142319_aux.witC],
   by decide,
   by decide +kernel⟩
