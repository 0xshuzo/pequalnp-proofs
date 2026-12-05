import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142526

def C0 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 8]⟩], 9⟩

theorem fit : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142526

theorem PEqualNP.Outside.L_meta_142526 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070273595255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_142526.C0, PEqualNP.Outside.L_meta_142526.fit, by decide, by decide +kernel⟩
