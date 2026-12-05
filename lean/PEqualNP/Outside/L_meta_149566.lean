import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149566_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 1]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149566_aux

theorem PEqualNP.Outside.L_meta_149566 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779573202926 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149566_aux.C0, PEqualNP.Outside.L_meta_149566_aux.fan, by decide, by decide +kernel⟩
