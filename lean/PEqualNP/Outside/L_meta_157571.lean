import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157571_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157571_aux

theorem PEqualNP.Outside.L_meta_157571 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8646770544915480575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157571_aux.C0, PEqualNP.Outside.L_meta_157571_aux.fan, by decide, by decide +kernel⟩
