import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155860_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 7]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155860_aux

theorem PEqualNP.Outside.L_meta_155860 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446674533894058995 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_155860_aux.C0, PEqualNP.Outside.L_meta_155860_aux.fan, by decide, by decide +kernel⟩
