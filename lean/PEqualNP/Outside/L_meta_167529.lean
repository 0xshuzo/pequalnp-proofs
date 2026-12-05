import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167529_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167529_aux

theorem PEqualNP.Outside.L_meta_167529 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940274559315345408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_167529_aux.C0, PEqualNP.Outside.L_meta_167529_aux.fan, by decide, by decide +kernel⟩
