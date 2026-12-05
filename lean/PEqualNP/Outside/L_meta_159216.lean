import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159216_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159216_aux

theorem PEqualNP.Outside.L_meta_159216 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446639210735575200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_159216_aux.C0, PEqualNP.Outside.L_meta_159216_aux.fan, by decide, by decide +kernel⟩
