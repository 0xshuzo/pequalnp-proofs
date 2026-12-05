import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148793_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148793_aux

theorem PEqualNP.Outside.L_meta_148793 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529355785704341504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_148793_aux.C0, PEqualNP.Outside.L_meta_148793_aux.fan, by decide, by decide +kernel⟩
