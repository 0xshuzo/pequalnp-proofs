import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155729_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [0]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155729_aux

theorem PEqualNP.Outside.L_meta_155729 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (22518273020002368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_155729_aux.C0, PEqualNP.Outside.L_meta_155729_aux.fan, by decide, by decide +kernel⟩
