import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160412_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160412_aux

theorem PEqualNP.Outside.L_meta_160412 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977907702722048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_160412_aux.ckt, PEqualNP.Outside.L_meta_160412_aux.basisC, by decide, by decide +kernel⟩
