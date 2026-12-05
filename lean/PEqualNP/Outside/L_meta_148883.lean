import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148883_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148883_aux

theorem PEqualNP.Outside.L_meta_148883 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12650346438351326991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_148883_aux.C0, PEqualNP.Outside.L_meta_148883_aux.fan, by decide, by decide +kernel⟩
