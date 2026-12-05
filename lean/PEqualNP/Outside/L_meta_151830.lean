import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151830_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151830_aux

theorem PEqualNP.Outside.L_meta_151830 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641480532050112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_151830_aux.C0, PEqualNP.Outside.L_meta_151830_aux.fan, by decide, by decide +kernel⟩
