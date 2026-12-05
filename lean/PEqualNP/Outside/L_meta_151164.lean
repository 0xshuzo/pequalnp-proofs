import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151164_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [2]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_151164_aux

theorem PEqualNP.Outside.L_meta_151164 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2947198890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_151164_aux.ckt, PEqualNP.Outside.L_meta_151164_aux.basisC, by decide, by decide +kernel⟩
