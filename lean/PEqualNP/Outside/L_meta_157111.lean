import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157111_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157111_aux

theorem PEqualNP.Outside.L_meta_157111 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085031140655820800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157111_aux.C0, PEqualNP.Outside.L_meta_157111_aux.fan, by decide, by decide +kernel⟩
