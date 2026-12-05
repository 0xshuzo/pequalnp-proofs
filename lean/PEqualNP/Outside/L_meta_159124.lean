import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159124_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_159124_aux

theorem PEqualNP.Outside.L_meta_159124 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529496519434608640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_159124_aux.ckt, PEqualNP.Outside.L_meta_159124_aux.basisC, by decide, by decide +kernel⟩
