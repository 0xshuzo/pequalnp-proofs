import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165766_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165766_aux

theorem PEqualNP.Outside.L_meta_165766 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987178160564557141 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165766_aux.C0, PEqualNP.Outside.L_meta_165766_aux.fan, by decide, by decide +kernel⟩
