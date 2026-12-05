import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148914_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148914_aux

theorem PEqualNP.Outside.L_meta_148914 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818335616925440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_148914_aux.C0, PEqualNP.Outside.L_meta_148914_aux.fan, by decide, by decide +kernel⟩
