import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158623_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158623_aux

theorem PEqualNP.Outside.L_meta_158623 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57421771438948606 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_158623_aux.C0, PEqualNP.Outside.L_meta_158623_aux.fan, by decide, by decide +kernel⟩
