import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148217_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 6]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148217_aux

theorem PEqualNP.Outside.L_meta_148217 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608480570021707776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148217_aux.C0, PEqualNP.Outside.L_meta_148217_aux.fan, by decide, by decide +kernel⟩
