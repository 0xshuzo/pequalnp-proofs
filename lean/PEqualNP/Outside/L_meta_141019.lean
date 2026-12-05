import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141019_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_141019_aux

theorem PEqualNP.Outside.L_meta_141019 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9871608910517829632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_141019_aux.ckt, PEqualNP.Outside.L_meta_141019_aux.basisC, by decide, by decide +kernel⟩
