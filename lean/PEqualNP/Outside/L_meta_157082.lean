import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157082_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157082_aux

theorem PEqualNP.Outside.L_meta_157082 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446523312390487871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157082_aux.C0, PEqualNP.Outside.L_meta_157082_aux.fan, by decide, by decide +kernel⟩
