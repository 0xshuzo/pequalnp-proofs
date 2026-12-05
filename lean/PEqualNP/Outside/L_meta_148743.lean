import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148743_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [12, 1]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148743_aux

theorem PEqualNP.Outside.L_meta_148743 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17217205093899685071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_148743_aux.C0, PEqualNP.Outside.L_meta_148743_aux.fan, by decide, by decide +kernel⟩
