import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146471_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.not, [2]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146471_aux

theorem PEqualNP.Outside.L_meta_146471 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3486453519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146471_aux.C0, PEqualNP.Outside.L_meta_146471_aux.fan, by decide, by decide +kernel⟩
