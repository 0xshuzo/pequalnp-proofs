import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166302_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [1, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166302_aux

theorem PEqualNP.Outside.L_meta_166302 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756268482874100736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_166302_aux.C0, PEqualNP.Outside.L_meta_166302_aux.fan, by decide, by decide +kernel⟩
