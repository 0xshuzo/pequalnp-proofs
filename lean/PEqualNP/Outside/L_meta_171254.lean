import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171254_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171254_aux

theorem PEqualNP.Outside.L_meta_171254 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10344641404425178252 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_171254_aux.C0, PEqualNP.Outside.L_meta_171254_aux.fan, by decide, by decide +kernel⟩
