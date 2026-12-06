import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160392_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [8, 9]⟩], 10⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160392_aux

theorem PEqualNP.Outside.L_meta_160392 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (38281180957114368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_160392_aux.ckt, PEqualNP.Outside.L_meta_160392_aux.basisC, by decide, by decide +kernel⟩
