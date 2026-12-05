import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167614_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167614_aux

theorem PEqualNP.Outside.L_meta_167614 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600444194156527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_167614_aux.C0, PEqualNP.Outside.L_meta_167614_aux.fan, by decide, by decide +kernel⟩
