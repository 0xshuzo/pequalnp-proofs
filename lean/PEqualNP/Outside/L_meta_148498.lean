import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148498_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 7]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148498_aux

theorem PEqualNP.Outside.L_meta_148498 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838113390285780855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148498_aux.C0, PEqualNP.Outside.L_meta_148498_aux.fan, by decide, by decide +kernel⟩
