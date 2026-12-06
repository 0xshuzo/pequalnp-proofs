import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160429_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [2]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160429_aux

theorem PEqualNP.Outside.L_meta_160429 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378344610423435264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_160429_aux.ckt, PEqualNP.Outside.L_meta_160429_aux.basisC, by decide, by decide +kernel⟩
