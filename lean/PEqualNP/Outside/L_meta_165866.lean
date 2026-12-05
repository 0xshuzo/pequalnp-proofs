import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165866_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [10, 8]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165866_aux

theorem PEqualNP.Outside.L_meta_165866 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14255517717617430495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165866_aux.C0, PEqualNP.Outside.L_meta_165866_aux.fan, by decide, by decide +kernel⟩
