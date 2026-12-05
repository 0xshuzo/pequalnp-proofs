import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156456_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 0]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156456_aux

theorem PEqualNP.Outside.L_meta_156456 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529400350821886088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_156456_aux.C0, PEqualNP.Outside.L_meta_156456_aux.fan, by decide, by decide +kernel⟩
