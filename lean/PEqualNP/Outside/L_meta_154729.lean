import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154729_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 4]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154729_aux

theorem PEqualNP.Outside.L_meta_154729 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230289820662300672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_154729_aux.C0, PEqualNP.Outside.L_meta_154729_aux.fan, by decide, by decide +kernel⟩
