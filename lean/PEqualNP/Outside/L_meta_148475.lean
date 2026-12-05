import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148475_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148475_aux

theorem PEqualNP.Outside.L_meta_148475 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422799643661361312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148475_aux.C0, PEqualNP.Outside.L_meta_148475_aux.fan, by decide, by decide +kernel⟩
