import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156017_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156017_aux

theorem PEqualNP.Outside.L_meta_156017 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723555187719304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_156017_aux.C0, PEqualNP.Outside.L_meta_156017_aux.fan, by decide, by decide +kernel⟩
