import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157785_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [4]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [8, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157785_aux

theorem PEqualNP.Outside.L_meta_157785 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12370262275322347264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_157785_aux.C0, PEqualNP.Outside.L_meta_157785_aux.fan, by decide, by decide +kernel⟩
