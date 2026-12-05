import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156934_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156934_aux

theorem PEqualNP.Outside.L_meta_156934 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398893327659827199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156934_aux.C0, PEqualNP.Outside.L_meta_156934_aux.fan, by decide, by decide +kernel⟩
