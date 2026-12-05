import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140092_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.not, [6]⟩], 7⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_140092_aux

theorem PEqualNP.Outside.L_meta_140092 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217020518514230019 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_140092_aux.ckt, PEqualNP.Outside.L_meta_140092_aux.basisC, by decide, by decide +kernel⟩
