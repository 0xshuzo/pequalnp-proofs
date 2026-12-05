import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158762_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158762_aux

theorem PEqualNP.Outside.L_meta_158762 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1012758004270891008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_158762_aux.C0, PEqualNP.Outside.L_meta_158762_aux.fan, by decide, by decide +kernel⟩
