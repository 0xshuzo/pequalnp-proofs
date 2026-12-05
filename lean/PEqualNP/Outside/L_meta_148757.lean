import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148757_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148757_aux

theorem PEqualNP.Outside.L_meta_148757 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375248335267377971 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148757_aux.C0, PEqualNP.Outside.L_meta_148757_aux.fan, by decide, by decide +kernel⟩
