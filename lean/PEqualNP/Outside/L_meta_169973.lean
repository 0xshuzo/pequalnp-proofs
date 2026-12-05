import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169973_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169973_aux

theorem PEqualNP.Outside.L_meta_169973 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288221703840639658 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_169973_aux.C0, PEqualNP.Outside.L_meta_169973_aux.fan, by decide, by decide +kernel⟩
