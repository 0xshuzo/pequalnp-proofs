import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148791_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [3, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148791_aux

theorem PEqualNP.Outside.L_meta_148791 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5832250510255603936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148791_aux.C0, PEqualNP.Outside.L_meta_148791_aux.fan, by decide, by decide +kernel⟩
