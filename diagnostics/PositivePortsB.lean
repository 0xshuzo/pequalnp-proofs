import PEqualNP.Defs

namespace PositivePorts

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

def goalRow : Clause V := {((0,0),true),((0,1),true)}
def allowedRow (c : Clause V) : Bool := axPHP 5 4 c && decide (∀ z ∈ goalRow, (z.1,false) ∉ c)
def tapeRow : List (Clause V × Option (Nat × Nat × V)) := [
({((0,0),true),((0,1),true)},some (0,14,(0,3))),
({((0,0),true),((0,1),true),((0,3),true)},some (94,0,(0,2))),
({((0,2),false)},some (0,80,(3,2))),
({((0,2),false),((3,2),true)},some (0,87,(1,2))),
({((0,2),false),((1,2),true),((3,2),true)},some (0,84,(2,2))),
({((0,2),false),((1,2),true),((2,2),true),((3,2),true)},some (0,67,(4,2))),
({((1,2),true),((2,2),true),((3,2),true),((4,2),true)},some (0,5,(1,3))),
({((1,2),true),((1,3),true),((2,2),true),((3,2),true),((4,2),true)},some (0,2,(4,3))),
({((1,2),true),((1,3),true),((2,2),true),((3,2),true),((4,2),true),((4,3),true)},some (41,0,(2,3))),
({((1,2),true),((1,3),true),((2,3),false),((3,2),true),((4,2),true),((4,3),true)},some (13,64,(3,3))),
({((1,2),true),((1,3),true),((2,2),true),((3,2),true),((4,3),false)},some (0,49,(3,3))),
({((1,2),true),((1,3),true),((2,2),true),((3,2),true),((3,3),true),((4,3),false)},some (25,52,(2,3))),
({((1,3),false),((2,2),true),((3,2),true),((4,2),true)},some (0,65,(3,3))),
({((1,3),false),((2,2),true),((3,2),true),((3,3),true),((4,2),true)},some (0,54,(4,3))),
({((1,3),false),((2,2),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)},some (14,69,(2,3))),
({((0,3),false)},some (0,56,(4,3))),
({((0,3),false),((4,3),true)},some (0,73,(1,3))),
({((0,3),false),((1,3),true),((4,3),true)},some (0,70,(2,3))),
({((0,3),false),((1,3),true),((2,3),true),((4,3),true)},some (0,63,(3,3))),
({((1,3),true),((2,3),true),((3,3),true),((4,3),true)},some (0,27,(3,2))),
({((1,3),true),((2,3),true),((3,2),true),((3,3),true),((4,3),true)},some (0,14,(4,2))),
({((1,3),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)},some (7,0,(2,2))),
({((1,3),true),((2,2),false),((3,2),true),((3,3),true),((4,2),true),((4,3),true)},some (0,62,(1,2))),
({((1,2),true),((1,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)},some (0,3,(4,0))),
({((1,2),true),((1,3),true),((3,2),true),((3,3),true),((4,0),true),((4,2),true),((4,3),true)},some (67,0,(4,1))),
({((1,2),true),((1,3),true),((3,2),true),((3,3),true),((4,1),false)},some (0,44,(1,1))),
({((1,1),true),((1,2),true),((1,3),true),((3,2),true),((3,3),true),((4,1),false)},some (18,35,(3,1))),
({((1,2),true),((1,3),true),((3,2),true),((3,3),true),((4,0),false)},some (0,35,(3,0))),
({((1,2),true),((1,3),true),((3,0),true),((3,2),true),((3,3),true),((4,0),false)},some (12,42,(1,0))),
({((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)},some (0,3,(3,1))),
({((2,2),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)},some (62,0,(3,0))),
({((2,2),true),((2,3),true),((3,0),false),((4,2),true),((4,3),true)},some (0,45,(2,0))),
({((2,0),true),((2,2),true),((2,3),true),((3,0),false),((4,2),true),((4,3),true)},some (21,30,(4,0))),
({((2,2),true),((2,3),true),((3,1),false),((4,2),true),((4,3),true)},some (0,28,(4,1))),
({((2,2),true),((2,3),true),((3,1),false),((4,1),true),((4,2),true),((4,3),true)},some (23,41,(2,1))),
({((1,3),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false)},some (0,33,(1,2))),
({((1,2),true),((1,3),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false)},some (0,28,(2,2))),
({((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)},some (0,5,(2,1))),
({((1,2),true),((1,3),true),((2,1),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)},some (55,0,(2,0))),
({((1,2),true),((1,3),true),((2,0),false),((3,2),true),((3,3),true)},some (0,47,(1,0))),
({((1,0),true),((1,2),true),((1,3),true),((2,0),false),((3,2),true),((3,3),true)},some (0,36,(3,0))),
({((1,0),true),((1,2),true),((1,3),true),((3,0),true),((3,2),true),((3,3),true)},some (53,0,(1,1))),
({((1,1),false),((3,0),true),((3,2),true),((3,3),true)},some (50,37,(3,1))),
({((1,2),true),((1,3),true),((2,1),false),((3,2),true),((3,3),true)},some (0,42,(1,1))),
({((1,1),true),((1,2),true),((1,3),true),((2,1),false),((3,2),true),((3,3),true)},some (0,31,(3,1))),
({((1,1),true),((1,2),true),((1,3),true),((3,1),true),((3,2),true),((3,3),true)},some (47,0,(3,0))),
({((1,1),true),((1,2),true),((1,3),true),((3,0),false)},some (48,34,(1,0))),
({((1,3),true),((2,3),true),((3,2),false),((4,3),true)},some (0,31,(1,2))),
({((1,2),true),((1,3),true),((2,3),true),((3,2),false),((4,3),true)},some (0,12,(4,2))),
({((1,2),true),((1,3),true),((2,3),true),((3,2),false),((4,2),true),((4,3),true)},some (0,25,(2,2))),
({((1,2),true),((1,3),true),((2,2),true),((2,3),true),((4,2),true),((4,3),true)},some (0,5,(1,1))),
({((1,1),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((4,2),true),((4,3),true)},some (43,0,(1,0))),
({((1,0),false),((2,2),true),((2,3),true),((4,2),true),((4,3),true)},some (0,34,(2,0))),
({((1,0),false),((2,0),true),((2,2),true),((2,3),true),((4,2),true),((4,3),true)},some (0,17,(4,0))),
({((2,0),true),((2,2),true),((2,3),true),((4,0),true),((4,2),true),((4,3),true)},some (37,0,(4,1))),
({((2,0),true),((2,2),true),((2,3),true),((4,1),false)},some (38,10,(2,1))),
({((1,1),false),((2,2),true),((2,3),true),((4,2),true),((4,3),true)},some (0,29,(2,1))),
({((1,1),false),((2,1),true),((2,2),true),((2,3),true),((4,2),true),((4,3),true)},some (0,12,(4,1))),
({((2,1),true),((2,2),true),((2,3),true),((4,1),true),((4,2),true),((4,3),true)},some (33,0,(4,0))),
({((2,1),true),((2,2),true),((2,3),true),((4,0),false)},some (34,7,(2,0))),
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
({((1,3),false),((2,3),false)},none),
({((1,2),false),((2,2),false)},none),
({((1,1),false),((2,1),false)},none),
({((1,0),false),((2,0),false)},none),
({((0,3),false),((2,3),false)},none),
({((0,2),false),((2,2),false)},none),
({((0,3),false),((1,3),false)},none),
({((0,2),false),((1,2),false)},none),
({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},none),
({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},none),
({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},none),
({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},none),
({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},none)
]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 6000000 in
private theorem validRow : chkR allowedRow tapeRow=true := by decide +kernel

theorem portRow : ∃ π : List (Clause V),
    IsDerivation ({c | c ∈ PHP 5 4 ∧ ∀ z ∈ goalRow, (z.1,false) ∉ c} : Set (Clause V)) π ∧
    π.length=97 ∧ goalRow∈π := by
  refine ⟨tapeRow.map Prod.fst,chkR_sound _ _ ?_ _ validRow,rfl,List.mem_cons_self⟩
  intro c h
  simp only [allowedRow, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨axPHP_sound 5 4 c h.1,h.2⟩

def goalCol : Clause V := {((0,0),true),((1,0),true)}
def allowedCol (c : Clause V) : Bool := axPHP 5 4 c && decide (∀ z ∈ goalCol, (z.1,false) ∉ c)
def tapeCol : List (Clause V × Option (Nat × Nat × V)) := [
({((0,0),true),((1,0),true)},some (12,0,(0,3))),
({((0,3),false),((1,0),true)},some (0,89,(2,3))),
({((0,3),false),((1,0),true),((2,3),true)},some (0,69,(4,3))),
({((0,3),false),((1,0),true),((2,3),true),((4,3),true)},some (0,78,(3,3))),
({((0,3),false),((1,0),true),((2,3),true),((3,3),true),((4,3),true)},some (3,0,(1,2))),
({((1,2),false),((2,3),true),((3,3),true),((4,3),true)},some (0,80,(2,2))),
({((1,2),false),((2,2),true),((2,3),true),((3,3),true),((4,3),true)},some (0,59,(4,2))),
({((1,2),false),((2,2),true),((2,3),true),((3,3),true),((4,2),true),((4,3),true)},some (43,68,(3,2))),
({((0,3),false),((1,0),true),((1,2),true),((2,3),true),((3,3),true),((4,3),true)},some (0,79,(1,3))),
({((1,0),true),((1,2),true),((1,3),true),((2,3),true),((3,3),true),((4,3),true)},some (86,0,(1,1))),
({((1,1),false),((2,3),true),((3,3),true),((4,3),true)},some (0,76,(2,1))),
({((1,1),false),((2,1),true),((2,3),true),((3,3),true),((4,3),true)},some (0,55,(4,1))),
({((1,1),false),((2,1),true),((2,3),true),((3,3),true),((4,1),true),((4,3),true)},some (12,64,(3,1))),
({((0,0),true),((0,3),true),((1,0),true)},some (18,0,(0,1))),
({((0,1),false),((1,0),true)},some (0,78,(2,1))),
({((0,1),false),((1,0),true),((2,1),true)},some (0,58,(4,1))),
({((0,1),false),((1,0),true),((2,1),true),((4,1),true)},some (0,67,(3,1))),
({((0,1),false),((1,0),true),((2,1),true),((3,1),true),((4,1),true)},some (3,0,(1,2))),
({((1,2),false),((2,1),true),((3,1),true),((4,1),true)},some (0,67,(2,2))),
({((1,2),false),((2,1),true),((2,2),true),((3,1),true),((4,1),true)},some (0,46,(4,2))),
({((1,2),false),((2,1),true),((2,2),true),((3,1),true),((4,1),true),((4,2),true)},some (19,55,(3,2))),
({((0,1),false),((1,0),true),((1,2),true),((2,1),true),((3,1),true),((4,1),true)},some (9,0,(1,3))),
({((1,3),false),((2,1),true),((3,1),true),((4,1),true)},some (0,62,(2,3))),
({((1,3),false),((2,1),true),((2,3),true),((3,1),true),((4,1),true)},some (0,41,(4,3))),
({((1,3),false),((2,1),true),((2,3),true),((3,1),true),((4,1),true),((4,3),true)},some (0,50,(3,3))),
({((2,1),true),((2,3),true),((3,1),true),((3,3),true),((4,1),true),((4,3),true)},some (2,0,(2,2))),
({((2,2),false),((3,1),true),((3,3),true),((4,1),true),((4,3),true)},some (0,42,(4,2))),
({((2,2),false),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)},some (26,51,(3,2))),
({((2,1),true),((2,2),true),((2,3),true),((3,1),true),((3,3),true),((4,1),true),((4,3),true)},some (68,0,(2,0))),
({((2,0),false),((3,1),true),((3,3),true),((4,1),true),((4,3),true)},some (30,0,(4,2))),
({((2,0),false),((3,1),true),((3,3),true),((4,2),false)},some (28,31,(3,2))),
({((0,1),false),((1,0),true),((1,2),true),((1,3),true)},some (64,58,(1,1))),
({((0,0),true),((0,1),true),((0,3),true),((1,0),true)},some (65,0,(0,2))),
({((0,2),false),((1,0),true)},some (0,58,(2,2))),
({((0,2),false),((1,0),true),((2,2),true)},some (0,38,(4,2))),
({((0,2),false),((1,0),true),((2,2),true),((4,2),true)},some (0,47,(3,2))),
({((0,2),false),((1,0),true),((2,2),true),((3,2),true),((4,2),true)},some (9,0,(1,1))),
({((1,1),false),((2,2),true),((3,2),true),((4,2),true)},some (0,49,(2,1))),
({((1,1),false),((2,1),true),((2,2),true),((3,2),true),((4,2),true)},some (0,28,(4,1))),
({((1,1),false),((2,1),true),((2,2),true),((3,2),true),((4,1),true),((4,2),true)},some (0,37,(3,1))),
({((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true)},some (2,0,(2,3))),
({((2,3),false),((3,1),true),((3,2),true),((4,1),true),((4,2),true)},some (0,26,(4,3))),
({((2,3),false),((3,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)},some (11,35,(3,3))),
({((2,1),true),((2,2),true),((2,3),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true)},some (53,0,(2,0))),
({((2,0),false),((3,1),true),((3,2),true),((4,1),true),((4,2),true)},some (15,0,(4,3))),
({((2,0),false),((3,1),true),((3,2),true),((4,3),false)},some (13,15,(3,3))),
({((0,2),false),((1,0),true),((1,1),true),((2,2),true),((3,2),true),((4,2),true)},some (0,42,(1,2))),
({((1,0),true),((1,1),true),((1,2),true),((2,2),true),((3,2),true),((4,2),true)},some (48,0,(1,3))),
({((1,3),false),((2,2),true),((3,2),true),((4,2),true)},some (0,36,(2,3))),
({((1,3),false),((2,2),true),((2,3),true),((3,2),true),((4,2),true)},some (0,15,(4,3))),
({((1,3),false),((2,2),true),((2,3),true),((3,2),true),((4,2),true),((4,3),true)},some (0,24,(3,3))),
({((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)},some (4,0,(2,1))),
({((2,1),false),((3,2),true),((3,3),true),((4,2),true),((4,3),true)},some (0,27,(3,1))),
({((2,1),false),((3,1),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)},some (0,16,(4,1))),
({((3,1),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)},some (39,0,(4,0))),
({((3,1),true),((3,2),true),((3,3),true),((4,0),false)},some (39,8,(3,0))),
({((2,1),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)},some (40,0,(2,0))),
({((2,0),false),((3,2),true),((3,3),true),((4,2),true),((4,3),true)},some (2,0,(4,1))),
({((2,0),false),((3,2),true),((3,3),true),((4,1),false)},some (0,4,(3,1))),
({((2,0),false),((3,1),true),((3,2),true),((3,3),true)},some (35,21,(3,0))),
({((2,0),false),((4,1),true),((4,2),true),((4,3),true)},some (33,10,(4,0))),
({((3,3),false),((4,3),false)},none),
({((3,2),false),((4,2),false)},none),
({((3,1),false),((4,1),false)},none),
({((3,0),false),((4,0),false)},none),
({((1,3),false),((4,3),false)},none),
({((1,2),false),((4,2),false)},none),
({((1,1),false),((4,1),false)},none),
({((2,3),false),((4,3),false)},none),
({((2,2),false),((4,2),false)},none),
({((2,1),false),((4,1),false)},none),
({((2,0),false),((4,0),false)},none),
({((0,3),false),((4,3),false)},none),
({((0,2),false),((4,2),false)},none),
({((0,1),false),((4,1),false)},none),
({((1,3),false),((3,3),false)},none),
({((1,2),false),((3,2),false)},none),
({((1,1),false),((3,1),false)},none),
({((2,3),false),((3,3),false)},none),
({((2,2),false),((3,2),false)},none),
({((2,1),false),((3,1),false)},none),
({((2,0),false),((3,0),false)},none),
({((0,3),false),((3,3),false)},none),
({((0,2),false),((3,2),false)},none),
({((0,1),false),((3,1),false)},none),
({((1,3),false),((2,3),false)},none),
({((1,2),false),((2,2),false)},none),
({((1,1),false),((2,1),false)},none),
({((0,3),false),((1,3),false)},none),
({((0,2),false),((1,2),false)},none),
({((0,1),false),((1,1),false)},none),
({((0,3),false),((2,3),false)},none),
({((0,2),false),((2,2),false)},none),
({((0,1),false),((2,1),false)},none),
({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},none),
({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},none),
({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},none),
({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},none),
({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},none)
]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 6000000 in
private theorem validCol : chkR allowedCol tapeCol=true := by decide +kernel

theorem portCol : ∃ π : List (Clause V),
    IsDerivation ({c | c ∈ PHP 5 4 ∧ ∀ z ∈ goalCol, (z.1,false) ∉ c} : Set (Clause V)) π ∧
    π.length=99 ∧ goalCol∈π := by
  refine ⟨tapeCol.map Prod.fst,chkR_sound _ _ ?_ _ validCol,rfl,List.mem_cons_self⟩
  intro c h
  simp only [allowedCol, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨axPHP_sound 5 4 c h.1,h.2⟩

def goalDiag : Clause V := {((0,0),true),((1,1),true)}
def allowedDiag (c : Clause V) : Bool := axPHP 5 4 c && decide (∀ z ∈ goalDiag, (z.1,false) ∉ c)
def tapeDiag : List (Clause V × Option (Nat × Nat × V)) := [
({((0,0),true),((1,1),true)},some (19,0,(1,3))),
({((0,0),true),((1,3),false)},some (1,0,(4,3))),
({((1,3),false),((4,3),false)},none),
({((0,0),true),((1,3),false),((4,3),true)},some (1,0,(3,3))),
({((1,3),false),((3,3),false)},none),
({((0,0),true),((1,3),false),((3,3),true),((4,3),true)},some (1,0,(0,3))),
({((0,3),false),((1,3),false)},none),
({((0,0),true),((0,3),true),((1,3),false),((3,3),true),((4,3),true)},some (1,0,(2,3))),
({((1,3),false),((2,3),false)},none),
({((0,0),true),((0,3),true),((2,3),true),((3,3),true),((4,3),true)},some (3,0,(2,2))),
({((0,0),true),((0,3),true),((2,2),false),((3,3),true),((4,3),true)},some (0,47,(4,2))),
({((0,0),true),((0,3),true),((2,2),false),((3,3),true),((4,2),true),((4,3),true)},some (0,48,(3,2))),
({((0,0),true),((0,3),true),((2,2),false),((3,2),true),((3,3),true),((4,2),true),((4,3),true)},some (75,49,(0,2))),
({((0,0),true),((0,3),true),((2,2),true),((2,3),true),((3,3),true),((4,3),true)},some (3,0,(2,1))),
({((0,0),true),((0,3),true),((2,1),false),((3,3),true),((4,3),true)},some (0,50,(4,1))),
({((0,0),true),((0,3),true),((2,1),false),((3,3),true),((4,1),true),((4,3),true)},some (0,51,(3,1))),
({((0,0),true),((0,3),true),((2,1),false),((3,1),true),((3,3),true),((4,1),true),((4,3),true)},some (79,52,(0,1))),
({((0,0),true),((0,3),true),((2,1),true),((2,2),true),((2,3),true),((3,3),true),((4,3),true)},some (52,0,(2,0))),
({((0,0),true),((0,3),true),((2,0),false),((3,3),true),((4,3),true)},some (0,21,(4,0))),
({((0,0),true),((0,3),true),((2,0),false),((3,3),true),((4,0),true),((4,3),true)},some (57,21,(3,0))),
({((0,0),true),((1,1),true),((1,3),true)},some (21,0,(1,2))),
({((0,0),true),((1,2),false)},some (1,0,(4,2))),
({((1,2),false),((4,2),false)},none),
({((0,0),true),((1,2),false),((4,2),true)},some (1,0,(3,2))),
({((1,2),false),((3,2),false)},none),
({((0,0),true),((1,2),false),((3,2),true),((4,2),true)},some (1,0,(0,2))),
({((0,2),false),((1,2),false)},none),
({((0,0),true),((0,2),true),((1,2),false),((3,2),true),((4,2),true)},some (1,0,(2,2))),
({((1,2),false),((2,2),false)},none),
({((0,0),true),((0,2),true),((2,2),true),((3,2),true),((4,2),true)},some (3,0,(2,3))),
({((0,0),true),((0,2),true),((2,3),false),((3,2),true),((4,2),true)},some (0,20,(4,3))),
({((0,0),true),((0,2),true),((2,3),false),((3,2),true),((4,2),true),((4,3),true)},some (0,21,(3,3))),
({((0,0),true),((0,2),true),((2,3),false),((3,2),true),((3,3),true),((4,2),true),((4,3),true)},some (55,22,(0,3))),
({((0,0),true),((0,2),true),((2,2),true),((2,3),true),((3,2),true),((4,2),true)},some (3,0,(2,1))),
({((0,0),true),((0,2),true),((2,1),false),((3,2),true),((4,2),true)},some (0,30,(4,1))),
({((0,0),true),((0,2),true),((2,1),false),((3,2),true),((4,1),true),((4,2),true)},some (0,31,(3,1))),
({((0,0),true),((0,2),true),((2,1),false),((3,1),true),((3,2),true),((4,1),true),((4,2),true)},some (68,32,(0,1))),
({((0,0),true),((0,2),true),((2,1),true),((2,2),true),((2,3),true),((3,2),true),((4,2),true)},some (32,0,(2,0))),
({((0,0),true),((0,2),true),((2,0),false),((3,2),true),((4,2),true)},some (0,1,(4,0))),
({((0,0),true),((0,2),true),((2,0),false),((3,2),true),((4,0),true),((4,2),true)},some (42,1,(3,0))),
({((2,0),false),((4,0),false)},none),
({((2,0),false),((3,0),false)},none),
({((0,0),true),((1,1),true),((1,2),true),((1,3),true)},some (28,0,(1,0))),
({((0,0),true),((1,0),false)},some (1,0,(4,0))),
({((1,0),false),((4,0),false)},none),
({((0,0),true),((1,0),false),((4,0),true)},some (1,0,(3,0))),
({((1,0),false),((3,0),false)},none),
({((0,0),true),((1,0),false),((3,0),true),((4,0),true)},some (1,0,(2,0))),
({((1,0),false),((2,0),false)},none),
({((0,0),true),((2,0),true),((3,0),true),((4,0),true)},some (6,0,(2,3))),
({((0,0),true),((2,3),false),((3,0),true),((4,0),true)},some (1,0,(4,3))),
({((2,3),false),((4,3),false)},none),
({((0,0),true),((2,3),false),((3,0),true),((4,0),true),((4,3),true)},some (1,0,(3,3))),
({((2,3),false),((3,3),false)},none),
({((0,0),true),((2,3),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)},some (22,0,(0,3))),
({((0,3),false),((2,3),false)},none),
({((0,0),true),((2,0),true),((2,3),true),((3,0),true),((4,0),true)},some (6,0,(2,2))),
({((0,0),true),((2,2),false),((3,0),true),((4,0),true)},some (1,0,(4,2))),
({((2,2),false),((4,2),false)},none),
({((0,0),true),((2,2),false),((3,0),true),((4,0),true),((4,2),true)},some (1,0,(3,2))),
({((2,2),false),((3,2),false)},none),
({((0,0),true),((2,2),false),((3,0),true),((3,2),true),((4,0),true),((4,2),true)},some (20,0,(0,2))),
({((0,2),false),((2,2),false)},none),
({((0,0),true),((2,0),true),((2,2),true),((2,3),true),((3,0),true),((4,0),true)},some (6,0,(2,1))),
({((0,0),true),((2,1),false),((3,0),true),((4,0),true)},some (1,0,(4,1))),
({((2,1),false),((4,1),false)},none),
({((0,0),true),((2,1),false),((3,0),true),((4,0),true),((4,1),true)},some (1,0,(3,1))),
({((2,1),false),((3,1),false)},none),
({((0,0),true),((2,1),false),((3,0),true),((3,1),true),((4,0),true),((4,1),true)},some (3,0,(0,1))),
({((0,1),false),((2,1),false)},none),
({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},none),
({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},none),
({((0,0),true),((0,1),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true)},some (0,2,(0,3))),
({((0,0),true),((0,1),true),((0,3),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true)},some (0,27,(4,2))),
({((0,0),true),((0,1),true),((0,3),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)},some (23,40,(3,3))),
({((0,3),false),((3,0),true),((3,1),true),((4,0),true),((4,1),true)},some (32,0,(3,2))),
({((0,3),false),((3,2),false),((4,0),true),((4,1),true)},some (26,35,(4,3))),
({((0,0),true),((0,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)},some (0,2,(0,1))),
({((0,0),true),((0,1),true),((0,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)},some (0,22,(4,2))),
({((0,0),true),((0,1),true),((0,3),true),((3,0),true),((3,3),true),((4,0),true),((4,2),true),((4,3),true)},some (18,9,(3,1))),
({((0,1),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)},some (0,14,(4,1))),
({((0,1),false),((3,0),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)},some (11,21,(3,2))),
({((0,0),true),((0,2),true),((3,0),true),((3,2),true),((4,0),true),((4,2),true)},some (0,3,(0,3))),
({((0,0),true),((0,2),true),((0,3),true),((3,0),true),((3,2),true),((4,0),true),((4,2),true)},some (29,0,(0,1))),
({((0,1),false),((3,0),true),((3,2),true),((4,0),true),((4,2),true)},some (8,0,(3,3))),
({((0,1),false),((3,3),false),((4,0),true),((4,2),true)},some (29,9,(4,1))),
({((0,3),false),((3,0),true),((3,2),true),((4,0),true),((4,2),true)},some (21,0,(3,1))),
({((0,3),false),((3,1),false),((4,0),true),((4,2),true)},some (1,24,(4,3))),
({((0,0),true),((0,2),true),((0,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)},some (24,2,(0,1))),
({((3,1),false),((4,0),true),((4,2),true),((4,3),true)},some (27,0,(4,1))),
({((3,1),false),((4,1),false)},none),
({((0,1),false),((3,2),true),((3,3),true),((4,2),true),((4,3),true)},some (0,3,(4,1))),
({((0,1),false),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)},some (0,17,(3,0))),
({((0,1),false),((3,0),true),((3,2),true),((3,3),true)},some (20,0,(3,1))),
({((0,1),false),((3,1),false)},none),
({((0,1),false),((4,1),false)},none),
({((0,0),true),((0,1),true),((0,3),true),((3,1),true),((3,3),true),((4,1),true),((4,3),true)},some (0,4,(4,2))),
({((0,0),true),((0,1),true),((0,3),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)},some (0,12,(3,0))),
({((0,0),true),((0,1),true),((0,3),true),((3,0),true),((3,1),true),((3,3),true)},some (14,0,(0,2))),
({((0,2),false),((3,0),true),((3,1),true),((3,3),true)},some (14,0,(3,2))),
({((0,2),false),((3,2),false)},none),
({((0,0),true),((0,1),true),((0,3),true),((4,2),false)},some (11,0,(0,2))),
({((0,2),false),((4,2),false)},none),
({((3,2),false),((4,0),true),((4,1),true),((4,3),true)},some (13,0,(4,2))),
({((3,2),false),((4,2),false)},none),
({((0,0),true),((0,1),true),((0,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true)},some (7,0,(0,3))),
({((0,3),false),((3,1),true),((3,2),true),((4,1),true),((4,2),true)},some (0,5,(4,3))),
({((0,3),false),((3,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)},some (0,2,(3,0))),
({((0,3),false),((3,0),true),((3,1),true),((3,2),true)},some (5,0,(3,3))),
({((0,3),false),((3,3),false)},none),
({((3,0),false),((4,1),true),((4,2),true),((4,3),true)},some (6,0,(4,0))),
({((3,0),false),((4,0),false)},none),
({((0,3),false),((4,3),false)},none),
({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},none),
({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},none),
({((3,3),false),((4,0),true),((4,1),true),((4,2),true)},some (1,0,(4,3))),
({((3,3),false),((4,3),false)},none),
({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},none)
]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 6000000 in
private theorem validDiag : chkR allowedDiag tapeDiag=true := by decide +kernel

theorem portDiag : ∃ π : List (Clause V),
    IsDerivation ({c | c ∈ PHP 5 4 ∧ ∀ z ∈ goalDiag, (z.1,false) ∉ c} : Set (Clause V)) π ∧
    π.length=118 ∧ goalDiag∈π := by
  refine ⟨tapeDiag.map Prod.fst,chkR_sound _ _ ?_ _ validDiag,rfl,List.mem_cons_self⟩
  intro c h
  simp only [allowedDiag, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨axPHP_sound 5 4 c h.1,h.2⟩
end PositivePorts
