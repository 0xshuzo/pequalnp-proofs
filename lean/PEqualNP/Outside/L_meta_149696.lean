import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149696_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149696_aux

theorem PEqualNP.Outside.L_meta_149696 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446729720501510690 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149696_aux.C0, PEqualNP.Outside.L_meta_149696_aux.fan, by decide, by decide +kernel⟩
