import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148529_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148529_aux

theorem PEqualNP.Outside.L_meta_148529 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12299049107372113920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148529_aux.C0, PEqualNP.Outside.L_meta_148529_aux.fan, by decide, by decide +kernel⟩
