import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148753_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 5]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148753_aux

theorem PEqualNP.Outside.L_meta_148753 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974414949361647616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148753_aux.C0, PEqualNP.Outside.L_meta_148753_aux.fan, by decide, by decide +kernel⟩
