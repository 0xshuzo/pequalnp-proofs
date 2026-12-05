import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164965_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 4]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164965_aux

theorem PEqualNP.Outside.L_meta_164965 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446697713832558591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_164965_aux.C0, PEqualNP.Outside.L_meta_164965_aux.fan, by decide, by decide +kernel⟩

