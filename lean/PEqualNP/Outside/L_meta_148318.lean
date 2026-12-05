import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148318_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148318_aux

theorem PEqualNP.Outside.L_meta_148318 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073693822720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148318_aux.C0, PEqualNP.Outside.L_meta_148318_aux.fan, by decide, by decide +kernel⟩
