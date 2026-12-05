import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165523_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165523_aux

theorem PEqualNP.Outside.L_meta_165523 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13895224249615958208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165523_aux.C0, PEqualNP.Outside.L_meta_165523_aux.fan, by decide, by decide +kernel⟩
