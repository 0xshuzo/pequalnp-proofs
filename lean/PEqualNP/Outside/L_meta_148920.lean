import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148920_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148920_aux

theorem PEqualNP.Outside.L_meta_148920 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388630585605888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_148920_aux.C0, PEqualNP.Outside.L_meta_148920_aux.fan, by decide, by decide +kernel⟩
