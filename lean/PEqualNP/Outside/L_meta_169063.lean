import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169063_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169063_aux

theorem PEqualNP.Outside.L_meta_169063 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216944716088606720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_169063_aux.C0, PEqualNP.Outside.L_meta_169063_aux.fan, by decide, by decide +kernel⟩
