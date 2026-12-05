import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149616_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149616_aux

theorem PEqualNP.Outside.L_meta_149616 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14621722249987279594 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149616_aux.C0, PEqualNP.Outside.L_meta_149616_aux.fan, by decide, by decide +kernel⟩
