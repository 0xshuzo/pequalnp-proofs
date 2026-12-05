import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158574_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [7, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158574_aux

theorem PEqualNP.Outside.L_meta_158574 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432372086623174656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_158574_aux.C0, PEqualNP.Outside.L_meta_158574_aux.fan, by decide, by decide +kernel⟩
