import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160436_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [6, 10]⟩], 11⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160436_aux

theorem PEqualNP.Outside.L_meta_160436 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216923279620492416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_160436_aux.ckt, PEqualNP.Outside.L_meta_160436_aux.basisC, by decide, by decide +kernel⟩
