import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151742_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151742_aux

theorem PEqualNP.Outside.L_meta_151742 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432201713873868236 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_151742_aux.C0, PEqualNP.Outside.L_meta_151742_aux.fan, by decide, by decide +kernel⟩
