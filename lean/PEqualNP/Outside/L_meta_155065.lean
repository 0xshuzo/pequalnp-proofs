import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155065_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155065_aux

theorem PEqualNP.Outside.L_meta_155065 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771525521845190707 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_155065_aux.C0, PEqualNP.Outside.L_meta_155065_aux.fan, by decide, by decide +kernel⟩
