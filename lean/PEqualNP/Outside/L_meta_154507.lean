import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154507_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 0]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154507_aux

theorem PEqualNP.Outside.L_meta_154507 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608630685428613119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_154507_aux.C0, PEqualNP.Outside.L_meta_154507_aux.fan, by decide, by decide +kernel⟩
