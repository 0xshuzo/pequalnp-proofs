import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148628_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [4, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148628_aux

theorem PEqualNP.Outside.L_meta_148628 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (48131851650400000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148628_aux.C0, PEqualNP.Outside.L_meta_148628_aux.fan, by decide, by decide +kernel⟩
