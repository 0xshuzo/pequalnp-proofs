import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145539_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 1]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145539_aux

theorem PEqualNP.Outside.L_meta_145539 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961135462248140 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_145539_aux.C0, PEqualNP.Outside.L_meta_145539_aux.fan, by decide, by decide +kernel⟩
