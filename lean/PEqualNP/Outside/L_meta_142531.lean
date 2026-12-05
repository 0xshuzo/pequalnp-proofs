import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142531

def C0 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 8]⟩], 9⟩

theorem fit : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142531

theorem PEqualNP.Outside.L_meta_142531 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085031140661063680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_142531.C0, PEqualNP.Outside.L_meta_142531.fit, by decide, by decide +kernel⟩
