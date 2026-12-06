import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160445_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [4]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160445_aux

theorem PEqualNP.Outside.L_meta_160445 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12614582554906832655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_160445_aux.ckt, PEqualNP.Outside.L_meta_160445_aux.basisC, by decide, by decide +kernel⟩
