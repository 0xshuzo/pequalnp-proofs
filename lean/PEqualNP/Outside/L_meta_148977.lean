import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148977_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148977_aux

theorem PEqualNP.Outside.L_meta_148977 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557642818856619791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_148977_aux.C0, PEqualNP.Outside.L_meta_148977_aux.fan, by decide, by decide +kernel⟩
