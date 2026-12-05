import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148560_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 4]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148560_aux

theorem PEqualNP.Outside.L_meta_148560 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072020290149548032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148560_aux.C0, PEqualNP.Outside.L_meta_148560_aux.fan, by decide, by decide +kernel⟩
