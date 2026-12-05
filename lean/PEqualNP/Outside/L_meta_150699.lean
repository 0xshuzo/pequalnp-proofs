import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150699_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 0]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150699_aux

theorem PEqualNP.Outside.L_meta_150699 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6157922027932308853 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_150699_aux.C0, PEqualNP.Outside.L_meta_150699_aux.fan, by decide, by decide +kernel⟩
