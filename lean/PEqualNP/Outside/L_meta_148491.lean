import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148491_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [4]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148491_aux

theorem PEqualNP.Outside.L_meta_148491 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681804783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_148491_aux.C0, PEqualNP.Outside.L_meta_148491_aux.fan, by decide, by decide +kernel⟩
