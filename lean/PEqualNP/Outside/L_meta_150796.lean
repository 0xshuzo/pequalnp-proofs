import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150796_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 0]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150796_aux

theorem PEqualNP.Outside.L_meta_150796 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153676810968271018 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_150796_aux.C0, PEqualNP.Outside.L_meta_150796_aux.fan, by decide, by decide +kernel⟩
