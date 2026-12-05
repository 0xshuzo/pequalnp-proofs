import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148359_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [9, 3]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148359_aux

theorem PEqualNP.Outside.L_meta_148359 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374862401532067840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148359_aux.C0, PEqualNP.Outside.L_meta_148359_aux.fan, by decide, by decide +kernel⟩
