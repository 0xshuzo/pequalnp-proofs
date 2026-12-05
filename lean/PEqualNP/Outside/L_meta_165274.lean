import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165274_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165274_aux

theorem PEqualNP.Outside.L_meta_165274 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (58265320195817472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_165274_aux.C0, PEqualNP.Outside.L_meta_165274_aux.fan, by decide, by decide +kernel⟩
