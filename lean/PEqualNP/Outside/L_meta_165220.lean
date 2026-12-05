import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165220_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165220_aux

theorem PEqualNP.Outside.L_meta_165220 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085311211967139020 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_165220_aux.C0, PEqualNP.Outside.L_meta_165220_aux.fan, by decide, by decide +kernel⟩
