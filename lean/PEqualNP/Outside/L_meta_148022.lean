import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148022_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [9, 2]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148022_aux

theorem PEqualNP.Outside.L_meta_148022 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738554659732218 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148022_aux.C0, PEqualNP.Outside.L_meta_148022_aux.fan, by decide, by decide +kernel⟩
