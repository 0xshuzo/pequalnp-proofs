import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148738_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [10, 5]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148738_aux

theorem PEqualNP.Outside.L_meta_148738 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (22518002431819775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148738_aux.C0, PEqualNP.Outside.L_meta_148738_aux.fan, by decide, by decide +kernel⟩
