import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156281_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [3, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156281_aux

theorem PEqualNP.Outside.L_meta_156281 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080880406464610304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_156281_aux.C0, PEqualNP.Outside.L_meta_156281_aux.fan, by decide, by decide +kernel⟩
