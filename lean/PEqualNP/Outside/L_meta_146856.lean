import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146856_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.not, [5]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [10, 6]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146856_aux

theorem PEqualNP.Outside.L_meta_146856 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1430519808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146856_aux.C0, PEqualNP.Outside.L_meta_146856_aux.fan, by decide, by decide +kernel⟩
