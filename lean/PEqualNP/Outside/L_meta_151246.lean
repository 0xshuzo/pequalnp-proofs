import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151246_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151246_aux

theorem PEqualNP.Outside.L_meta_151246 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3978709506107324415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_151246_aux.C0, PEqualNP.Outside.L_meta_151246_aux.fan, by decide, by decide +kernel⟩
