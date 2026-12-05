import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146910_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [5]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146910_aux

theorem PEqualNP.Outside.L_meta_146910 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699749187779621104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146910_aux.C0, PEqualNP.Outside.L_meta_146910_aux.fan, by decide, by decide +kernel⟩
