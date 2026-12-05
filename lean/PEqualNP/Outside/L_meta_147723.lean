import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147723_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 7]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147723_aux

theorem PEqualNP.Outside.L_meta_147723 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838113388281528319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_147723_aux.C0, PEqualNP.Outside.L_meta_147723_aux.fan, by decide, by decide +kernel⟩
