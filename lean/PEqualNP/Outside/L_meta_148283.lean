import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148283_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148283_aux

theorem PEqualNP.Outside.L_meta_148283 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744060824648956 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148283_aux.C0, PEqualNP.Outside.L_meta_148283_aux.fan, by decide, by decide +kernel⟩
