import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171330_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 1]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171330_aux

theorem PEqualNP.Outside.L_meta_171330 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131858542893195263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_171330_aux.C0, PEqualNP.Outside.L_meta_171330_aux.fan, by decide, by decide +kernel⟩

