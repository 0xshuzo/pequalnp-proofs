import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158159_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 3]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158159_aux

theorem PEqualNP.Outside.L_meta_158159 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374838216554482176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158159_aux.C0, PEqualNP.Outside.L_meta_158159_aux.fan, by decide, by decide +kernel⟩
