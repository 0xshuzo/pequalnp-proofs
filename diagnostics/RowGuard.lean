import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_169.RowGuard

open PEqualNP.ProofComplexity

theorem memD {α : Type} (l : List α) (d : α) (i : ℕ) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

-- resolution lines, newest first; a hint (i, j, v): the premises are entries i and j of the tail, pivot v
def chkR {V : Type} [DecidableEq V] (ax : Clause V → Bool) :
    List (Clause V × Option (ℕ × ℕ × V)) → Bool
  | [] => true
  | (R, none) :: t => ax R && chkR ax t
  | (R, some (i, j, v)) :: t =>
      decide (i < t.length) && decide (j < t.length) &&
      decide ((v, true) ∈ (t.map Prod.fst).getD i ∅ ∧ (v, false) ∈ (t.map Prod.fst).getD j ∅ ∧
        R = ((t.map Prod.fst).getD i ∅).erase (v, true) ∪ ((t.map Prod.fst).getD j ∅).erase (v, false)) &&
      chkR ax t

theorem chkR_sound {V : Type} [DecidableEq V] (F : Set (Clause V)) (ax : Clause V → Bool)
    (hax : ∀ C, ax C = true → C ∈ F) :
    ∀ l, chkR ax l = true → IsDerivation F (l.map Prod.fst)
  | [], _ => IsDerivation.nil
  | (R, none) :: t, h => by
    simp only [chkR, Bool.and_eq_true] at h
    exact IsDerivation.ax (chkR_sound F ax hax t h.2) (hax R h.1)
  | (R, some (i, j, v)) :: t, h => by
    simp only [chkR, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi, hj⟩, h1, h2, h3⟩, ht⟩ := h
    exact IsDerivation.res (chkR_sound F ax hax t ht) (memD _ _ _ (by simpa using hi))
      (memD _ _ _ (by simpa using hj)) ⟨v, h1, h2, h3⟩

-- Res(lin): the assignment check of a weakening runs over the variables vs only
def axPHP (m n : ℕ) (C : Clause (Fin m × Fin n)) : Bool :=
  decide (∃ i : Fin m, C = Finset.univ.image (fun j : Fin n => ((i, j), true))) ||
  decide (∃ i : Fin m, ∃ i' : Fin m, ∃ j : Fin n, i ≠ i' ∧ C = {((i, j), false), ((i', j), false)})

theorem axPHP_sound (m n : ℕ) : ∀ C, axPHP m n C = true → C ∈ PHP m n := by
  intro C h
  simp only [axPHP, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨i, hi⟩ | ⟨i, i', j, hne, hC⟩
  · exact Or.inl ⟨i, hi⟩
  · exact Or.inr ⟨i, i', j, hne, hC⟩

def cert : List (Clause (Fin 5 × Fin 4) × Option (Nat × Nat × (Fin 5 × Fin 4))) := [
  ({((0, 0), false), ((0, 1), false)}, some (1, 0, (3, 0))),
  ({((0, 0), false), ((3, 0), false)}, none),
  ({((0, 0), false), ((0, 1), false), ((3, 0), true)}, some (1, 0, (2, 0))),
  ({((0, 0), false), ((2, 0), false)}, none),
  ({((0, 0), false), ((0, 1), false), ((2, 0), true), ((3, 0), true)}, some (1, 0, (1, 0))),
  ({((0, 0), false), ((1, 0), false)}, none),
  ({((0, 1), false), ((1, 0), true), ((2, 0), true), ((3, 0), true)}, some (1, 0, (1, 1))),
  ({((0, 1), false), ((1, 1), false)}, none),
  ({((0, 1), false), ((1, 0), true), ((1, 1), true), ((2, 0), true), ((3, 0), true)}, some (7, 0, (1, 3))),
  ({((0, 1), false), ((1, 3), false), ((2, 0), true), ((3, 0), true)}, some (1, 0, (3, 3))),
  ({((1, 3), false), ((3, 3), false)}, none),
  ({((0, 1), false), ((1, 3), false), ((2, 0), true), ((3, 0), true), ((3, 3), true)}, some (1, 0, (2, 3))),
  ({((1, 3), false), ((2, 3), false)}, none),
  ({((0, 1), false), ((2, 0), true), ((2, 3), true), ((3, 0), true), ((3, 3), true)}, some (8, 0, (3, 2))),
  ({((0, 1), false), ((2, 0), true), ((2, 3), true), ((3, 2), false)}, some (12, 0, (2, 2))),
  ({((2, 2), false), ((3, 2), false)}, none),
  ({((0, 1), false), ((1, 0), true), ((1, 1), true), ((1, 3), true), ((2, 0), true), ((3, 0), true)}, some (13, 0, (1, 2))),
  ({((0, 1), false), ((1, 2), false), ((2, 0), true), ((3, 0), true)}, some (1, 0, (2, 2))),
  ({((1, 2), false), ((2, 2), false)}, none),
  ({((0, 1), false), ((1, 2), false), ((2, 0), true), ((2, 2), true), ((3, 0), true)}, some (1, 0, (3, 2))),
  ({((1, 2), false), ((3, 2), false)}, none),
  ({((0, 1), false), ((2, 0), true), ((2, 2), true), ((3, 0), true), ((3, 2), true)}, some (0, 3, (3, 3))),
  ({((0, 1), false), ((3, 0), true), ((3, 2), true), ((3, 3), true)}, some (1, 0, (3, 1))),
  ({((0, 1), false), ((3, 1), false)}, none),
  ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)}, none),
  ({((0, 1), false), ((2, 0), true), ((2, 2), true), ((3, 3), false)}, some (1, 0, (2, 3))),
  ({((2, 3), false), ((3, 3), false)}, none),
  ({((0, 1), false), ((2, 0), true), ((2, 2), true), ((2, 3), true)}, some (1, 0, (2, 1))),
  ({((0, 1), false), ((2, 1), false)}, none),
  ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)}, none),
  ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)}, none)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem guard : ∃ π : List (Clause (Fin 5 × Fin 4)), IsDerivation (PHP 5 4) π ∧
    {((0, 0), false), ((0, 1), false)} ∈ π ∧ π.length = 31 := by
  refine ⟨cert.map Prod.fst, chkR_sound _ _ (axPHP_sound 5 4) _ (by decide +kernel), ?_, by decide⟩
  exact List.mem_cons_self
end PEqualNP.Outside.L_pcx_169.RowGuard
