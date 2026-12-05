import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165486_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165486_aux

theorem PEqualNP.Outside.L_meta_165486 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (730145095850 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165486_aux.C0, PEqualNP.Outside.L_meta_165486_aux.fan, by decide, by decide +kernel⟩
