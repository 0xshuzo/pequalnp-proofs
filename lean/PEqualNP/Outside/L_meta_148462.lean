import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148462_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148462_aux

theorem PEqualNP.Outside.L_meta_148462 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787495306334654801 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148462_aux.C0, PEqualNP.Outside.L_meta_148462_aux.fan, by decide, by decide +kernel⟩
