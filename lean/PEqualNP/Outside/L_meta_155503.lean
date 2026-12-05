import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155503_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155503_aux

theorem PEqualNP.Outside.L_meta_155503 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084954174847057920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_155503_aux.C0, PEqualNP.Outside.L_meta_155503_aux.fan, by decide, by decide +kernel⟩
