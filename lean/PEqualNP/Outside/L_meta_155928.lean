import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155928_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155928_aux

theorem PEqualNP.Outside.L_meta_155928 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5519032993093 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_155928_aux.C0, PEqualNP.Outside.L_meta_155928_aux.fan, by decide, by decide +kernel⟩
