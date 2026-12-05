import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148569_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [1]⟩, ⟨.not, [5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [7, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148569_aux

theorem PEqualNP.Outside.L_meta_148569 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073642114042 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_148569_aux.C0, PEqualNP.Outside.L_meta_148569_aux.fan, by decide, by decide +kernel⟩
