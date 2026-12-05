import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148668_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148668_aux

theorem PEqualNP.Outside.L_meta_148668 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746770586177581296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148668_aux.C0, PEqualNP.Outside.L_meta_148668_aux.fan, by decide, by decide +kernel⟩
