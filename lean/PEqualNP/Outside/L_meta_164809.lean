import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164809_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164809_aux

theorem PEqualNP.Outside.L_meta_164809 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18215934597101715456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_164809_aux.C0, PEqualNP.Outside.L_meta_164809_aux.fan, by decide, by decide +kernel⟩
