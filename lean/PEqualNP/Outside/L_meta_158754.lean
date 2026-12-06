import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158754_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_158754_aux

theorem PEqualNP.Outside.L_meta_158754 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70932776479359216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158754_aux.ckt, PEqualNP.Outside.L_meta_158754_aux.basisC, by decide, by decide +kernel⟩
