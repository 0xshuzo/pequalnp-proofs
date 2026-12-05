import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139696_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [6, 7]⟩], 8⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_139696_aux

theorem PEqualNP.Outside.L_meta_139696 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920371757307121423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_139696_aux.ckt, PEqualNP.Outside.L_meta_139696_aux.basisC, by decide, by decide +kernel⟩
