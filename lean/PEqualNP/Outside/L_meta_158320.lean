import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158320_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158320_aux

theorem PEqualNP.Outside.L_meta_158320 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437173920206422016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158320_aux.C0, PEqualNP.Outside.L_meta_158320_aux.fan, by decide, by decide +kernel⟩
