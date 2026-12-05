import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161761_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161761_aux

theorem PEqualNP.Outside.L_meta_161761 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771805681702928128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_161761_aux.C0, PEqualNP.Outside.L_meta_161761_aux.fan, by decide, by decide +kernel⟩
