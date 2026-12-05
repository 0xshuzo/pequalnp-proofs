import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155363_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155363_aux

theorem PEqualNP.Outside.L_meta_155363 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (506373483102470144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_155363_aux.C0, PEqualNP.Outside.L_meta_155363_aux.fan, by decide, by decide +kernel⟩
