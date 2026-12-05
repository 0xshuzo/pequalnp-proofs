import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149682_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 1]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149682_aux

theorem PEqualNP.Outside.L_meta_149682 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14447768060049803392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149682_aux.C0, PEqualNP.Outside.L_meta_149682_aux.fan, by decide, by decide +kernel⟩
