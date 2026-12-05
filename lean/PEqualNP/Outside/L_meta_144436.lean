import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144436

def C0 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 8]⟩], 9⟩

theorem fit : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144436

theorem PEqualNP.Outside.L_meta_144436 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723194418068648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_144436.C0, PEqualNP.Outside.L_meta_144436.fit, by decide, by decide +kernel⟩
