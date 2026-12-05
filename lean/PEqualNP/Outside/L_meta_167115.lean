import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167115_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 2]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167115_aux

theorem PEqualNP.Outside.L_meta_167115 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339123001959968896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_167115_aux.C0, PEqualNP.Outside.L_meta_167115_aux.fan, by decide, by decide +kernel⟩
