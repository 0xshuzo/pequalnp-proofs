import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160396_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160396_aux

theorem PEqualNP.Outside.L_meta_160396 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18139367535365827242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_160396_aux.ckt, PEqualNP.Outside.L_meta_160396_aux.basisC, by decide, by decide +kernel⟩
