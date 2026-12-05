import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148122_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148122_aux

theorem PEqualNP.Outside.L_meta_148122 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (48059 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148122_aux.C0, PEqualNP.Outside.L_meta_148122_aux.fan, by decide, by decide +kernel⟩
