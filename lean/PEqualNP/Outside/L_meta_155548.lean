import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155548_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155548_aux

theorem PEqualNP.Outside.L_meta_155548 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72532235168776192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_155548_aux.C0, PEqualNP.Outside.L_meta_155548_aux.fan, by decide, by decide +kernel⟩
