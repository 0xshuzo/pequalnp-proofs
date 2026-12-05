import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165892_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165892_aux

theorem PEqualNP.Outside.L_meta_165892 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1012762421350002286 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165892_aux.C0, PEqualNP.Outside.L_meta_165892_aux.fan, by decide, by decide +kernel⟩

