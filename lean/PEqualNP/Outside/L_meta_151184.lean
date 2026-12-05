import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151184_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [10, 11]⟩], 12⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_151184_aux

theorem PEqualNP.Outside.L_meta_151184 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446680052927022533 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_151184_aux.ckt, PEqualNP.Outside.L_meta_151184_aux.basisC, by decide, by decide +kernel⟩
