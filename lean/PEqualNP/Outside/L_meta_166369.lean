import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166369_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166369_aux

theorem PEqualNP.Outside.L_meta_166369 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (260013951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_166369_aux.C0, PEqualNP.Outside.L_meta_166369_aux.fan, by decide, by decide +kernel⟩
