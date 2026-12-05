import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168651_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168651_aux

theorem PEqualNP.Outside.L_meta_168651 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527616733656071999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_168651_aux.C0, PEqualNP.Outside.L_meta_168651_aux.fan, by decide, by decide +kernel⟩
