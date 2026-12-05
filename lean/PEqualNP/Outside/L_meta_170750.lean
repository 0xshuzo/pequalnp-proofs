import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170750_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170750_aux

theorem PEqualNP.Outside.L_meta_170750 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043209484959743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170750_aux.C0, PEqualNP.Outside.L_meta_170750_aux.fan, by decide, by decide +kernel⟩
