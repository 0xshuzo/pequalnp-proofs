import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157016_aux

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [0]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [11, 12]⟩], 13⟩

theorem tab : ∀ a0 a1 a2 a3 a4 a5 : Bool,
    C0.eval (List.ofFn ![a0, a1, a2, a3, a4, a5]) = (15987215725207486464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex ![a0, a1, a2, a3, a4, a5]) := by
  decide +kernel

theorem vec_eq (x : Fin 6 → Bool) : (![x 0, x 1, x 2, x 3, x 4, x 5] : Fin 6 → Bool) = x := by
  funext t
  fin_cases t <;> rfl

theorem main : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987215725207486464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨C0, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by simp, by simp⟩
  · decide
  · intro x
    have h := tab (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    rwa [vec_eq x] at h

end PEqualNP.Outside.L_meta_157016_aux

theorem PEqualNP.Outside.L_meta_157016 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987215725207486464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  PEqualNP.Outside.L_meta_157016_aux.main
