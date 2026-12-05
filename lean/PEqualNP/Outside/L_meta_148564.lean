import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148564_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148564_aux

theorem PEqualNP.Outside.L_meta_148564 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6917342107979961855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148564_aux.C0, PEqualNP.Outside.L_meta_148564_aux.fan, by decide, by decide +kernel⟩
