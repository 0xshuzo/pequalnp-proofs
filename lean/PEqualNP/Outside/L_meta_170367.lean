import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170367_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170367_aux

theorem PEqualNP.Outside.L_meta_170367 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (26740457801187406 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170367_aux.C0, PEqualNP.Outside.L_meta_170367_aux.fan, by decide, by decide +kernel⟩

