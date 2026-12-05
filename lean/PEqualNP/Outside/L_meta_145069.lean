import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145069_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 2]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145069_aux

theorem PEqualNP.Outside.L_meta_145069 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043209485482232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_145069_aux.C0, PEqualNP.Outside.L_meta_145069_aux.fan, by decide, by decide +kernel⟩
