import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148244_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [0]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148244_aux

theorem PEqualNP.Outside.L_meta_148244 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361701207787767125 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148244_aux.C0, PEqualNP.Outside.L_meta_148244_aux.fan, by decide, by decide +kernel⟩
