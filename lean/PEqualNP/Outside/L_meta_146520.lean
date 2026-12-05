import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146520_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 2]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146520_aux

theorem PEqualNP.Outside.L_meta_146520 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1184464776578748656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_146520_aux.C0, PEqualNP.Outside.L_meta_146520_aux.fan, by decide, by decide +kernel⟩
