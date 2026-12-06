import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160402_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [9, 10]⟩], 11⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160402_aux

theorem PEqualNP.Outside.L_meta_160402 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1414791168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_160402_aux.ckt, PEqualNP.Outside.L_meta_160402_aux.basisC, by decide, by decide +kernel⟩
