import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150847_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150847_aux

theorem PEqualNP.Outside.L_meta_150847 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611474908615682730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_150847_aux.C0, PEqualNP.Outside.L_meta_150847_aux.fan, by decide, by decide +kernel⟩
