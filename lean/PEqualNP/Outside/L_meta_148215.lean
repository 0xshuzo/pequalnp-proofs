import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148215_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148215_aux

theorem PEqualNP.Outside.L_meta_148215 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57702146887385088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148215_aux.C0, PEqualNP.Outside.L_meta_148215_aux.fan, by decide, by decide +kernel⟩
