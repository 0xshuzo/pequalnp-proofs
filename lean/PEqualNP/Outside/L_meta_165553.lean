import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165553_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165553_aux

theorem PEqualNP.Outside.L_meta_165553 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (228475080331212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165553_aux.C0, PEqualNP.Outside.L_meta_165553_aux.fan, by decide, by decide +kernel⟩
