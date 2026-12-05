import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167099_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167099_aux

theorem PEqualNP.Outside.L_meta_167099 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699960294248022016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_167099_aux.C0, PEqualNP.Outside.L_meta_167099_aux.fan, by decide, by decide +kernel⟩
