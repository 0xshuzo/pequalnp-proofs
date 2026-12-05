import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159026_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159026_aux

theorem PEqualNP.Outside.L_meta_159026 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977903677116175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_159026_aux.C0, PEqualNP.Outside.L_meta_159026_aux.fan, by decide, by decide +kernel⟩
