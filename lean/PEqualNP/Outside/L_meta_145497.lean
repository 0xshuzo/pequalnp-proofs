import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145497_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145497_aux

theorem PEqualNP.Outside.L_meta_145497 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446706544285310293 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_145497_aux.C0, PEqualNP.Outside.L_meta_145497_aux.fan, by decide, by decide +kernel⟩
