import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145755_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [8, 7]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145755_aux

theorem PEqualNP.Outside.L_meta_145755 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838113389426769920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_145755_aux.C0, PEqualNP.Outside.L_meta_145755_aux.fan, by decide, by decide +kernel⟩
