import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140319_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [7, 8]⟩], 9⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_140319_aux

theorem PEqualNP.Outside.L_meta_140319 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072846101640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_140319_aux.ckt, PEqualNP.Outside.L_meta_140319_aux.basisC, by decide, by decide +kernel⟩
