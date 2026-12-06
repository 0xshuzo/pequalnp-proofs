import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160426_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [1, 11]⟩], 12⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160426_aux

theorem PEqualNP.Outside.L_meta_160426 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (922126094218300416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_160426_aux.ckt, PEqualNP.Outside.L_meta_160426_aux.basisC, by decide, by decide +kernel⟩
