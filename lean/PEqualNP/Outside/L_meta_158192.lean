import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158192_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158192_aux

theorem PEqualNP.Outside.L_meta_158192 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1244138381961872452 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158192_aux.C0, PEqualNP.Outside.L_meta_158192_aux.fan, by decide, by decide +kernel⟩
