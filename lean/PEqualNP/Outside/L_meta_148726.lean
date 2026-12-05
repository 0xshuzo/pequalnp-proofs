import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148726_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.not, [1]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 4]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148726_aux

theorem PEqualNP.Outside.L_meta_148726 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689292520285536256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148726_aux.C0, PEqualNP.Outside.L_meta_148726_aux.fan, by decide, by decide +kernel⟩
