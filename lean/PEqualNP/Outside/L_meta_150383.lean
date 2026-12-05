import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150383_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150383_aux

theorem PEqualNP.Outside.L_meta_150383 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17676722343630624080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_150383_aux.C0, PEqualNP.Outside.L_meta_150383_aux.fan, by decide, by decide +kernel⟩
