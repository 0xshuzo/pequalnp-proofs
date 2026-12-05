import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153459_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153459_aux

theorem PEqualNP.Outside.L_meta_153459 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3745926151784955900 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153459_aux.C0, PEqualNP.Outside.L_meta_153459_aux.fan, by decide, by decide +kernel⟩
