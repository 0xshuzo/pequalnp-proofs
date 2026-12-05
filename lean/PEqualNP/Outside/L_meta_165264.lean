import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165264_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165264_aux

theorem PEqualNP.Outside.L_meta_165264 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1296825583228895231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_165264_aux.C0, PEqualNP.Outside.L_meta_165264_aux.fan, by decide, by decide +kernel⟩
