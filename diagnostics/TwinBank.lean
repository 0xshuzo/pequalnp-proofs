import PEqualNP.Defs

namespace TwinBank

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

abbrev V := Fin 5 × Fin 4
def rowZero : Clause V := Finset.univ.image fun h : Fin 4 => (((0 : Fin 5),h),true)
def deleted (h : Fin 4) : Clause V := {(((0 : Fin 5),h),false),(((1 : Fin 5),h),false)}
def allowed (c : Clause V) : Bool := decide (c ≠ rowZero ∧ ∀ h : Fin 4, c ≠ deleted h)
def bank : Set (Clause V) := {c | c ∈ PHP 5 4 ∧ allowed c = true}
def raw (c : Clause V) := axPHP 5 4 c && allowed c
theorem raws (c : Clause V) (h : raw c = true) : c ∈ bank := by
  simp only [raw, Bool.and_eq_true] at h
  exact ⟨axPHP_sound 5 4 c h.1,h.2⟩
def follows (h : Fin 4) : Clause V := {(((0 : Fin 5),h),false),(((1 : Fin 5),h),true)}
def cert : List (Clause V × Option (Nat × Nat × V)) := [
({((0,2),false),((1,2),true)},some (0,127,(3,2))),
({((0,2),false),((1,2),true),((3,2),true)},some (3,134,(2,2))),
({((0,1),false),((1,1),true)},some (15,134,(2,1))),
({((0,3),false),((1,3),true)},some (33,131,(2,3))),
({((0,0),false),((1,0),true)},some (60,133,(2,0))),
({((0,2),false),((1,2),true),((2,2),true),((3,2),true)},some (0,110,(4,2))),
({((1,2),true),((2,2),true),((3,2),true),((4,2),true)},some (3,0,(4,1))),
({((1,2),true),((2,2),true),((3,2),true),((4,1),false)},some (0,101,(2,1))),
({((1,2),true),((2,1),true),((2,2),true),((3,2),true),((4,1),false)},some (0,104,(1,1))),
({((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,2),true),((4,1),false)},some (14,95,(3,1))),
({((1,2),true),((2,2),true),((3,2),true),((4,1),true),((4,2),true)},some (3,0,(4,3))),
({((1,2),true),((2,2),true),((3,2),true),((4,3),false)},some (0,95,(2,3))),
({((1,2),true),((2,2),true),((2,3),true),((3,2),true),((4,3),false)},some (0,98,(1,3))),
({((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((4,3),false)},some (29,89,(3,3))),
({((1,2),true),((2,2),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)},some (124,0,(4,0))),
({((1,2),true),((2,2),true),((3,2),true),((4,0),false)},some (0,94,(2,0))),
({((1,2),true),((2,0),true),((2,2),true),((3,2),true),((4,0),false)},some (0,97,(1,0))),
({((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,2),true),((4,0),false)},some (53,88,(3,0))),
({((0,1),false),((1,1),true),((2,1),true)},some (0,110,(3,1))),
({((0,1),false),((1,1),true),((2,1),true),((3,1),true)},some (0,97,(4,1))),
({((1,1),true),((2,1),true),((3,1),true),((4,1),true)},some (8,0,(4,2))),
({((1,1),true),((2,1),true),((3,1),true),((4,2),false)},some (0,86,(2,2))),
({((1,1),true),((2,1),true),((2,2),true),((3,1),true),((4,2),false)},some (0,89,(1,2))),
({((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((4,2),false)},some (0,80,(3,2))),
({((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true)},some (2,0,(3,3))),
({((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),false)},some (0,93,(2,3))),
({((1,1),true),((1,2),true),((2,1),true),((2,2),true),((2,3),true),((3,3),false)},some (28,96,(1,3))),
({((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((3,3),true)},some (0,30,(2,0))),
({((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((3,3),true)},some (55,31,(1,0))),
({((1,1),true),((2,1),true),((3,1),true),((4,1),true),((4,2),true)},some (3,0,(4,3))),
({((1,1),true),((2,1),true),((3,1),true),((4,3),false)},some (0,76,(2,3))),
({((1,1),true),((2,1),true),((2,3),true),((3,1),true),((4,3),false)},some (0,79,(1,3))),
({((1,1),true),((1,3),true),((2,1),true),((2,3),true),((3,1),true),((4,3),false)},some (19,70,(3,3))),
({((1,1),true),((2,1),true),((3,1),true),((4,1),true),((4,2),true),((4,3),true)},some (105,0,(4,0))),
({((1,1),true),((2,1),true),((3,1),true),((4,0),false)},some (0,75,(2,0))),
({((1,1),true),((2,0),true),((2,1),true),((3,1),true),((4,0),false)},some (0,78,(1,0))),
({((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,1),true),((4,0),false)},some (44,69,(3,0))),
({((0,3),false),((1,3),true),((2,3),true)},some (0,89,(3,3))),
({((0,3),false),((1,3),true),((2,3),true),((3,3),true)},some (0,76,(4,3))),
({((1,3),true),((2,3),true),((3,3),true),((4,3),true)},some (8,0,(4,2))),
({((1,3),true),((2,3),true),((3,3),true),((4,2),false)},some (0,67,(2,2))),
({((1,3),true),((2,2),true),((2,3),true),((3,3),true),((4,2),false)},some (0,70,(1,2))),
({((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,3),true),((4,2),false)},some (0,61,(3,2))),
({((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)},some (2,0,(3,1))),
({((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,1),false)},some (0,76,(2,1))),
({((1,2),true),((1,3),true),((2,1),true),((2,2),true),((2,3),true),((3,1),false)},some (9,79,(1,1))),
({((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)},some (0,11,(2,0))),
({((1,2),true),((1,3),true),((2,0),true),((2,2),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)},some (48,12,(1,0))),
({((1,3),true),((2,3),true),((3,3),true),((4,2),true),((4,3),true)},some (12,0,(4,1))),
({((1,3),true),((2,3),true),((3,3),true),((4,1),false)},some (0,59,(2,1))),
({((1,3),true),((2,1),true),((2,3),true),((3,3),true),((4,1),false)},some (0,62,(1,1))),
({((1,1),true),((1,3),true),((2,1),true),((2,3),true),((3,3),true),((4,1),false)},some (0,53,(3,1))),
({((1,1),true),((1,3),true),((2,1),true),((2,3),true),((3,1),true),((3,3),true)},some (4,0,(3,2))),
({((1,1),true),((1,3),true),((2,1),true),((2,3),true),((3,2),false)},some (0,66,(2,2))),
({((1,1),true),((1,3),true),((2,1),true),((2,2),true),((2,3),true),((3,2),false)},some (0,69,(1,2))),
({((1,1),true),((1,2),true),((1,3),true),((2,1),true),((2,2),true),((2,3),true)},some (86,0,(1,0))),
({((1,0),false),((2,1),true),((2,2),true),((2,3),true)},some (84,77,(2,0))),
({((1,1),true),((1,3),true),((2,1),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)},some (1,0,(2,0))),
({((2,0),false),((3,1),true),((3,2),true),((3,3),true)},some (81,63,(3,0))),
({((1,1),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)},some (41,0,(1,0))),
({((1,0),false),((3,1),true),((3,2),true),((3,3),true)},some (79,65,(3,0))),
({((1,3),true),((2,3),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)},some (77,0,(4,0))),
({((1,3),true),((2,3),true),((3,3),true),((4,0),false)},some (0,47,(2,0))),
({((1,3),true),((2,0),true),((2,3),true),((3,3),true),((4,0),false)},some (0,50,(1,0))),
({((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,3),true),((4,0),false)},some (28,41,(3,0))),
({((0,0),false),((1,0),true),((2,0),true)},some (0,64,(3,0))),
({((0,0),false),((1,0),true),((2,0),true),((3,0),true)},some (0,51,(4,0))),
({((1,0),true),((2,0),true),((3,0),true),((4,0),true)},some (9,0,(4,2))),
({((1,0),true),((2,0),true),((3,0),true),((4,2),false)},some (0,39,(2,2))),
({((1,0),true),((2,0),true),((2,2),true),((3,0),true),((4,2),false)},some (0,42,(1,2))),
({((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((4,2),false)},some (0,33,(3,2))),
({((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true)},some (2,0,(3,1))),
({((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,1),false)},some (0,48,(2,1))),
({((1,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,1),false)},some (10,51,(1,1))),
({((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true)},some (65,0,(3,3))),
({((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),false)},some (0,43,(2,3))),
({((1,0),true),((1,2),true),((2,0),true),((2,2),true),((2,3),true),((3,3),false)},some (19,46,(1,3))),
({((1,0),true),((2,0),true),((3,0),true),((4,0),true),((4,2),true)},some (11,0,(4,1))),
({((1,0),true),((2,0),true),((3,0),true),((4,1),false)},some (0,30,(2,1))),
({((1,0),true),((2,0),true),((2,1),true),((3,0),true),((4,1),false)},some (0,33,(1,1))),
({((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((4,1),false)},some (0,24,(3,1))),
({((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true)},some (4,0,(3,2))),
({((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,2),false)},some (0,37,(2,2))),
({((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,2),false)},some (0,40,(1,2))),
({((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true)},some (57,0,(1,3))),
({((1,3),false),((2,0),true),((2,1),true),((2,2),true)},some (55,45,(2,3))),
({((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)},some (53,0,(3,3))),
({((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,3),false)},some (0,31,(2,3))),
({((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,3),true),((3,3),false)},some (12,34,(1,3))),
({((1,0),true),((2,0),true),((3,0),true),((4,0),true),((4,1),true),((4,2),true)},some (49,0,(4,3))),
({((1,0),true),((2,0),true),((3,0),true),((4,3),false)},some (0,16,(2,3))),
({((1,0),true),((2,0),true),((2,3),true),((3,0),true),((4,3),false)},some (0,19,(1,3))),
({((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((4,3),false)},some (0,10,(3,3))),
({((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)},some (4,0,(3,2))),
({((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,2),false)},some (0,25,(2,2))),
({((1,0),true),((1,3),true),((2,0),true),((2,2),true),((2,3),true),((3,2),false)},some (0,28,(1,2))),
({((1,0),true),((1,2),true),((1,3),true),((2,0),true),((2,2),true),((2,3),true)},some (45,0,(1,1))),
({((1,1),false),((2,0),true),((2,2),true),((2,3),true)},some (43,35,(2,1))),
({((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,2),true),((3,3),true)},some (41,0,(3,1))),
({((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),false)},some (0,21,(2,1))),
({((1,0),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true),((3,1),false)},some (0,24,(1,1))),
({((1,0),true),((1,1),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true)},some (40,0,(1,2))),
({((1,2),false),((2,0),true),((2,1),true),((2,3),true)},some (38,29,(2,2))),
({((3,3),false),((4,3),false)},none),
({((3,2),false),((4,2),false)},none),
({((3,1),false),((4,1),false)},none),
({((3,0),false),((4,0),false)},none),
({((2,3),false),((4,3),false)},none),
({((2,2),false),((4,2),false)},none),
({((2,1),false),((4,1),false)},none),
({((2,0),false),((4,0),false)},none),
({((1,3),false),((4,3),false)},none),
({((1,2),false),((4,2),false)},none),
({((1,1),false),((4,1),false)},none),
({((1,0),false),((4,0),false)},none),
({((0,3),false),((4,3),false)},none),
({((0,2),false),((4,2),false)},none),
({((0,1),false),((4,1),false)},none),
({((0,0),false),((4,0),false)},none),
({((2,3),false),((3,3),false)},none),
({((2,2),false),((3,2),false)},none),
({((2,1),false),((3,1),false)},none),
({((2,0),false),((3,0),false)},none),
({((1,3),false),((3,3),false)},none),
({((1,2),false),((3,2),false)},none),
({((1,1),false),((3,1),false)},none),
({((1,0),false),((3,0),false)},none),
({((0,3),false),((3,3),false)},none),
({((0,2),false),((3,2),false)},none),
({((0,1),false),((3,1),false)},none),
({((0,0),false),((3,0),false)},none),
({((1,3),false),((2,3),false)},none),
({((1,2),false),((2,2),false)},none),
({((1,1),false),((2,1),false)},none),
({((1,0),false),((2,0),false)},none),
({((0,3),false),((2,3),false)},none),
({((0,2),false),((2,2),false)},none),
({((0,1),false),((2,1),false)},none),
({((0,0),false),((2,0),false)},none),
({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},none),
({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},none),
({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},none),
({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},none)
]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem ok : chkR raw cert = true := by decide +kernel

set_option maxRecDepth 32000 in
private theorem ends : ∀ h : Fin 4, follows h ∈ cert.map Prod.fst := by decide +kernel

theorem joint : ∃ π : List (Clause V), IsDerivation bank π ∧ π.length = 143 ∧
    ∀ h : Fin 4, follows h ∈ π := by
  exact ⟨cert.map Prod.fst,chkR_sound bank raw raws cert ok,rfl,ends⟩

end TwinBank
