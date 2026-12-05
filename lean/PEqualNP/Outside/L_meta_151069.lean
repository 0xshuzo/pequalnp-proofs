import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151069_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.not, [5]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151069_aux

theorem PEqualNP.Outside.L_meta_151069 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6144129546480189422 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_151069_aux.C0, PEqualNP.Outside.L_meta_151069_aux.fan, by decide, by decide +kernel⟩
