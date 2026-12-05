import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164961_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164961_aux

theorem PEqualNP.Outside.L_meta_164961 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978224520960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_164961_aux.C0, PEqualNP.Outside.L_meta_164961_aux.fan, by decide, by decide +kernel⟩

