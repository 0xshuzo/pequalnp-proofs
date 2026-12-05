import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155003_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [0, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155003_aux

theorem PEqualNP.Outside.L_meta_155003 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (144680348371034786 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_155003_aux.C0, PEqualNP.Outside.L_meta_155003_aux.fan, by decide, by decide +kernel⟩
