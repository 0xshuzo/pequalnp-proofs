import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148421_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [0]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148421_aux

theorem PEqualNP.Outside.L_meta_148421 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15408494343934572535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148421_aux.C0, PEqualNP.Outside.L_meta_148421_aux.fan, by decide, by decide +kernel⟩
