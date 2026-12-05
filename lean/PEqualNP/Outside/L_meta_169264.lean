import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169264_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169264_aux

theorem PEqualNP.Outside.L_meta_169264 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151729483952947200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_169264_aux.C0, PEqualNP.Outside.L_meta_169264_aux.fan, by decide, by decide +kernel⟩
