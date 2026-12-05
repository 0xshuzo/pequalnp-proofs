import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158319_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158319_aux

theorem PEqualNP.Outside.L_meta_158319 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258984615375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158319_aux.C0, PEqualNP.Outside.L_meta_158319_aux.fan, by decide, by decide +kernel⟩
