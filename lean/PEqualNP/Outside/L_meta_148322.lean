import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148322_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148322_aux

theorem PEqualNP.Outside.L_meta_148322 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592576393055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148322_aux.C0, PEqualNP.Outside.L_meta_148322_aux.fan, by decide, by decide +kernel⟩
