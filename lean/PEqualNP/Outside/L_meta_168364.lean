import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168364_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168364_aux

theorem PEqualNP.Outside.L_meta_168364 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446674532835705024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168364_aux.C0, PEqualNP.Outside.L_meta_168364_aux.fan, by decide, by decide +kernel⟩
