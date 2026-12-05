import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167880_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [2, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167880_aux

theorem PEqualNP.Outside.L_meta_167880 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17357137537908404384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_167880_aux.C0, PEqualNP.Outside.L_meta_167880_aux.fan, by decide, by decide +kernel⟩
