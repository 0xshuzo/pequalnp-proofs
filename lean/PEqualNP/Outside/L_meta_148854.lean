import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148854_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148854_aux

theorem PEqualNP.Outside.L_meta_148854 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746751529356370080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_148854_aux.C0, PEqualNP.Outside.L_meta_148854_aux.fan, by decide, by decide +kernel⟩
