import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169806_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [10, 3]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169806_aux

theorem PEqualNP.Outside.L_meta_169806 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700010870927313920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_169806_aux.C0, PEqualNP.Outside.L_meta_169806_aux.fan, by decide, by decide +kernel⟩
