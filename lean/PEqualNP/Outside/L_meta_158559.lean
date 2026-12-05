import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158559_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [10, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158559_aux

theorem PEqualNP.Outside.L_meta_158559 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443084903290503168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_158559_aux.C0, PEqualNP.Outside.L_meta_158559_aux.fan, by decide, by decide +kernel⟩

