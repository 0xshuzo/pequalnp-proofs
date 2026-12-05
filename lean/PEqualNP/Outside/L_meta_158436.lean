import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158436_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158436_aux

theorem PEqualNP.Outside.L_meta_158436 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14971091061286371327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_158436_aux.C0, PEqualNP.Outside.L_meta_158436_aux.fan, by decide, by decide +kernel⟩
