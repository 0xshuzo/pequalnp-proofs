import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159064_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159064_aux

theorem PEqualNP.Outside.L_meta_159064 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687776137268428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_159064_aux.C0, PEqualNP.Outside.L_meta_159064_aux.fan, by decide, by decide +kernel⟩
