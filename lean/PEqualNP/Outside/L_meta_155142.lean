import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155142_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155142_aux

theorem PEqualNP.Outside.L_meta_155142 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446674804477001727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_155142_aux.C0, PEqualNP.Outside.L_meta_155142_aux.fan, by decide, by decide +kernel⟩
