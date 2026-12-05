import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148467_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 6]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148467_aux

theorem PEqualNP.Outside.L_meta_148467 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978241228800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148467_aux.C0, PEqualNP.Outside.L_meta_148467_aux.fan, by decide, by decide +kernel⟩
