import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148187_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148187_aux

theorem PEqualNP.Outside.L_meta_148187 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3526583422686330879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148187_aux.C0, PEqualNP.Outside.L_meta_148187_aux.fan, by decide, by decide +kernel⟩
