import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143462_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143462_aux

theorem PEqualNP.Outside.L_meta_143462 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073136854357 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_143462_aux.C0, PEqualNP.Outside.L_meta_143462_aux.fan, by decide, by decide +kernel⟩
