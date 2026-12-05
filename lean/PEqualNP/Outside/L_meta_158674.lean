import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158674_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [11, 3]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158674_aux

theorem PEqualNP.Outside.L_meta_158674 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158738000748478464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158674_aux.C0, PEqualNP.Outside.L_meta_158674_aux.fan, by decide, by decide +kernel⟩
