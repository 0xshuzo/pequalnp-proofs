import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165471_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165471_aux

theorem PEqualNP.Outside.L_meta_165471 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7761005907727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165471_aux.C0, PEqualNP.Outside.L_meta_165471_aux.fan, by decide, by decide +kernel⟩
