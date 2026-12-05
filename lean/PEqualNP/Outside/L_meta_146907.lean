import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146907_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [10, 6]⟩, ⟨.and, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146907_aux

theorem PEqualNP.Outside.L_meta_146907 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102570843668480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146907_aux.C0, PEqualNP.Outside.L_meta_146907_aux.fan, by decide, by decide +kernel⟩
