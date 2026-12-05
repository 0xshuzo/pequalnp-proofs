import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157113_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157113_aux

theorem PEqualNP.Outside.L_meta_157113 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10127619781902237824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_157113_aux.C0, PEqualNP.Outside.L_meta_157113_aux.fan, by decide, by decide +kernel⟩
