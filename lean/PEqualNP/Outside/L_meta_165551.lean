import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165551_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165551_aux

theorem PEqualNP.Outside.L_meta_165551 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (38280596846018560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165551_aux.C0, PEqualNP.Outside.L_meta_165551_aux.fan, by decide, by decide +kernel⟩
