import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_151.UnitUpper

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


def axPHP (m n : ℕ) (C : Clause (Fin m × Fin n)) : Bool :=
  decide (∃ i : Fin m, C = Finset.univ.image (fun j : Fin n => ((i, j), true))) ||
  decide (∃ i : Fin m, ∃ i' : Fin m, ∃ j : Fin n, i ≠ i' ∧ C = {((i, j), false), ((i', j), false)})

theorem axPHP_sound (m n : ℕ) : ∀ C, axPHP m n C = true → C ∈ PHP m n := by
  intro C h
  simp only [axPHP, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨i, hi⟩ | ⟨i, i', j, hne, hC⟩
  · exact Or.inl ⟨i, hi⟩
  · exact Or.inr ⟨i, i', j, hne, hC⟩

abbrev V := Fin 4 × Fin 3
abbrev Hint := Option (ℕ × ℕ × V)

def tape0 : List (Clause V × Hint) := [
  ({((0, 0), false)}, some (0, 12, (2, 0))),
  ({((0, 0), false), ((2, 0), true)}, some (0, 13, (3, 0))),
  ({((0, 0), false), ((2, 0), true), ((3, 0), true)}, some (0, 11, (1, 0))),
  ({((1, 0), true), ((2, 0), true), ((3, 0), true)}, some (0, 5, (3, 2))),
  ({((1, 0), true), ((2, 0), true), ((3, 0), true), ((3, 2), true)}, some (19, 0, (3, 1))),
  ({((1, 0), true), ((2, 0), true), ((3, 1), false)}, some (0, 12, (1, 1))),
  ({((1, 0), true), ((1, 1), true), ((2, 0), true), ((3, 1), false)}, some (0, 10, (2, 1))),
  ({((1, 0), true), ((1, 1), true), ((2, 0), true), ((2, 1), true)}, some (14, 0, (2, 2))),
  ({((1, 0), true), ((1, 1), true), ((2, 2), false)}, some (14, 10, (1, 2))),
  ({((1, 0), true), ((2, 0), true), ((3, 2), false)}, some (0, 10, (2, 2))),
  ({((1, 0), true), ((2, 0), true), ((2, 2), true), ((3, 2), false)}, some (0, 10, (1, 2))),
  ({((1, 0), true), ((1, 2), true), ((2, 0), true), ((2, 2), true)}, some (10, 0, (2, 1))),
  ({((1, 0), true), ((1, 2), true), ((2, 1), false)}, some (10, 3, (1, 1))),
  ({((0, 0), false), ((2, 0), false)}, none),
  ({((0, 0), false), ((1, 0), false)}, none),
  ({((0, 0), false), ((3, 0), false)}, none),
  ({((1, 1), false), ((2, 1), false)}, none),
  ({((2, 1), false), ((3, 1), false)}, none),
  ({((1, 1), false), ((3, 1), false)}, none),
  ({((1, 2), false), ((2, 2), false)}, none),
  ({((2, 2), false), ((3, 2), false)}, none),
  ({((1, 2), false), ((3, 2), false)}, none),
  ({((2, 0), true), ((2, 1), true), ((2, 2), true)}, none),
  ({((1, 0), true), ((1, 1), true), ((1, 2), true)}, none),
  ({((3, 0), true), ((3, 1), true), ((3, 2), true)}, none)]
theorem price0 : ∃ t : List (Clause V), IsDerivation (PHP 4 3) t ∧
    ({(((0,0) : V),false)} : Clause V) ∈ t ∧ t.length = 25 := by
  refine ⟨tape0.map Prod.fst,chkR_sound _ _ (axPHP_sound 4 3) _ (by decide +kernel),?_,?_⟩
  · exact List.mem_cons_self
  · rfl
def tape1 : List (Clause V × Hint) := [
  ({((0, 0), true)}, some (9, 0, (0, 2))),
  ({((0, 2), false)}, some (0, 35, (3, 2))),
  ({((0, 2), false), ((3, 2), true)}, some (0, 32, (2, 2))),
  ({((0, 2), false), ((2, 2), true), ((3, 2), true)}, some (0, 32, (1, 2))),
  ({((1, 2), true), ((2, 2), true), ((3, 2), true)}, some (2, 0, (3, 0))),
  ({((1, 2), true), ((2, 2), true), ((3, 0), false)}, some (0, 22, (1, 0))),
  ({((1, 0), true), ((1, 2), true), ((2, 2), true), ((3, 0), false)}, some (17, 20, (2, 0))),
  ({((1, 2), true), ((2, 2), true), ((3, 0), true), ((3, 2), true)}, some (36, 0, (3, 1))),
  ({((1, 2), true), ((2, 2), true), ((3, 1), false)}, some (0, 24, (2, 1))),
  ({((1, 2), true), ((2, 1), true), ((2, 2), true), ((3, 1), false)}, some (10, 24, (1, 1))),
  ({((0, 0), true), ((0, 2), true)}, some (30, 0, (0, 1))),
  ({((0, 1), false)}, some (0, 18, (1, 1))),
  ({((0, 1), false), ((1, 1), true)}, some (0, 18, (3, 1))),
  ({((0, 1), false), ((1, 1), true), ((3, 1), true)}, some (0, 15, (2, 1))),
  ({((1, 1), true), ((2, 1), true), ((3, 1), true)}, some (2, 0, (3, 0))),
  ({((1, 1), true), ((2, 1), true), ((3, 0), false)}, some (0, 11, (2, 0))),
  ({((1, 1), true), ((2, 0), true), ((2, 1), true), ((3, 0), false)}, some (5, 11, (1, 0))),
  ({((1, 1), true), ((2, 1), true), ((3, 0), true), ((3, 1), true)}, some (26, 0, (3, 2))),
  ({((1, 1), true), ((2, 1), true), ((3, 2), false)}, some (0, 20, (2, 2))),
  ({((1, 1), true), ((2, 1), true), ((2, 2), true), ((3, 2), false)}, some (0, 20, (1, 2))),
  ({((1, 1), true), ((1, 2), true), ((2, 1), true), ((2, 2), true)}, some (21, 0, (2, 0))),
  ({((1, 1), true), ((1, 2), true), ((2, 0), false)}, some (21, 4, (1, 0))),
  ({((1, 0), true), ((1, 1), true), ((2, 0), true), ((2, 1), true)}, some (19, 0, (2, 2))),
  ({((1, 0), true), ((1, 1), true), ((2, 2), false)}, some (19, 14, (1, 2))),
  ({((1, 0), true), ((1, 2), true), ((2, 0), true), ((2, 2), true)}, some (17, 0, (2, 1))),
  ({((1, 0), true), ((1, 2), true), ((2, 1), false)}, some (17, 6, (1, 1))),
  ({((1, 0), false), ((2, 0), false)}, none),
  ({((2, 0), false), ((3, 0), false)}, none),
  ({((1, 0), false), ((3, 0), false)}, none),
  ({((0, 1), false), ((2, 1), false)}, none),
  ({((0, 1), false), ((1, 1), false)}, none),
  ({((0, 1), false), ((3, 1), false)}, none),
  ({((1, 1), false), ((2, 1), false)}, none),
  ({((2, 1), false), ((3, 1), false)}, none),
  ({((1, 1), false), ((3, 1), false)}, none),
  ({((0, 2), false), ((2, 2), false)}, none),
  ({((0, 2), false), ((1, 2), false)}, none),
  ({((0, 2), false), ((3, 2), false)}, none),
  ({((1, 2), false), ((2, 2), false)}, none),
  ({((2, 2), false), ((3, 2), false)}, none),
  ({((1, 2), false), ((3, 2), false)}, none),
  ({((0, 0), true), ((0, 1), true), ((0, 2), true)}, none),
  ({((2, 0), true), ((2, 1), true), ((2, 2), true)}, none),
  ({((1, 0), true), ((1, 1), true), ((1, 2), true)}, none),
  ({((3, 0), true), ((3, 1), true), ((3, 2), true)}, none)]
theorem price1 : ∃ t : List (Clause V), IsDerivation (PHP 4 3) t ∧
    ({(((0,0) : V),true)} : Clause V) ∈ t ∧ t.length = 45 := by
  refine ⟨tape1.map Prod.fst,chkR_sound _ _ (axPHP_sound 4 3) _ (by decide +kernel),?_,?_⟩
  · exact List.mem_cons_self
  · rfl
end PEqualNP.Outside.L_pcx_151.UnitUpper
