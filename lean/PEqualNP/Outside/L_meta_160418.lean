import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160418_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [8, 9]⟩], 10⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160418_aux

theorem PEqualNP.Outside.L_meta_160418 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743730112147375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_160418_aux.ckt, PEqualNP.Outside.L_meta_160418_aux.basisC, by decide, by decide +kernel⟩
