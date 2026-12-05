import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148629_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148629_aux

theorem PEqualNP.Outside.L_meta_148629 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17660905521152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148629_aux.C0, PEqualNP.Outside.L_meta_148629_aux.fan, by decide, by decide +kernel⟩
