import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148723_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148723_aux

theorem PEqualNP.Outside.L_meta_148723 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422801799129383040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148723_aux.C0, PEqualNP.Outside.L_meta_148723_aux.fan, by decide, by decide +kernel⟩
