import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164491_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164491_aux

theorem PEqualNP.Outside.L_meta_164491 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18429010878721477632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_164491_aux.C0, PEqualNP.Outside.L_meta_164491_aux.fan, by decide, by decide +kernel⟩
