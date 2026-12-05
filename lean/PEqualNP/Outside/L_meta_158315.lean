import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158315_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 0]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158315_aux

theorem PEqualNP.Outside.L_meta_158315 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297828798348569122 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_158315_aux.C0, PEqualNP.Outside.L_meta_158315_aux.fan, by decide, by decide +kernel⟩
