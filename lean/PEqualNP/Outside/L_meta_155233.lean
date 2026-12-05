import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155233_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155233_aux

theorem PEqualNP.Outside.L_meta_155233 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914699826451799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_155233_aux.C0, PEqualNP.Outside.L_meta_155233_aux.fan, by decide, by decide +kernel⟩
