import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153677_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [5]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [12, 0]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153677_aux

theorem PEqualNP.Outside.L_meta_153677 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829383904690158 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_153677_aux.C0, PEqualNP.Outside.L_meta_153677_aux.fan, by decide, by decide +kernel⟩
