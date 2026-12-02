import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_151.Cuts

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


def clients (c : List (Clause V × Hint)) (i : Nat) : Nat :=
  ((List.range i).filter (fun j =>
    match (c.getD j (∅,none)).2 with
    | none => false
    | some (k,l,_) => j + 1 + k == i || j + 1 + l == i)).length

def shared (c : List (Clause V × Hint)) : Nat :=
  ((List.range c.length).filter (fun i =>
    (c.getD i (∅,none)).2.isSome && decide (2 ≤ clients c i))).length
def zero : List (Clause V × Hint) := [
  (∅,some (13,0,(0,0))),
  ({((0,0),false)},some (0,57,(1,0))),
  ({((0,0),false),((1,0),true)},some (0,55,(2,0))),
  ({((0,0),false),((1,0),true),((2,0),true)},some (0,52,(3,0))),
  ({((1,0),true),((2,0),true),((3,0),true)},some (4,0,(1,1))),
  ({((1,1),false),((2,0),true),((3,0),true)},some (0,45,(2,1))),
  ({((1,1),false),((2,0),true),((2,1),true),((3,0),true)},some (54,0,(2,2))),
  ({((1,1),false),((2,2),false),((3,0),true)},some (0,41,(3,1))),
  ({((2,2),false),((3,0),true),((3,1),true)},some (51,33,(3,2))),
  ({((1,0),true),((1,1),true),((2,0),true),((3,0),true)},some (52,0,(1,2))),
  ({((1,2),false),((2,0),true),((3,0),true)},some (2,0,(2,1))),
  ({((1,2),false),((2,1),false),((3,0),true)},some (0,36,(3,1))),
  ({((1,2),false),((3,0),true),((3,1),true)},some (47,30,(3,2))),
  ({((1,2),false),((2,0),true),((2,1),true)},some (47,31,(2,2))),
  ({((0,0),true)},some (13,0,(0,1))),
  ({((0,1),false)},some (0,37,(1,1))),
  ({((0,1),false),((1,1),true)},some (0,35,(2,1))),
  ({((0,1),false),((1,1),true),((2,1),true)},some (4,0,(3,0))),
  ({((1,1),true),((2,1),true),((3,0),false)},some (0,36,(1,0))),
  ({((1,0),true),((1,1),true),((2,1),true),((3,0),false)},some (42,0,(1,2))),
  ({((1,2),false),((2,1),true),((3,0),false)},some (0,33,(2,0))),
  ({((1,2),false),((2,0),true),((2,1),true)},some (39,23,(2,2))),
  ({((0,1),false),((1,1),true),((2,1),true),((3,0),true)},some (0,27,(3,1))),
  ({((1,1),true),((2,1),true),((3,0),true),((3,1),true)},some (36,0,(3,2))),
  ({((1,1),true),((2,1),true),((3,2),false)},some (2,0,(1,0))),
  ({((1,0),false),((2,1),true),((3,2),false)},some (0,31,(2,0))),
  ({((2,0),true),((2,1),true),((3,2),false)},some (34,15,(2,2))),
  ({((1,0),true),((1,1),true),((3,2),false)},some (34,15,(1,2))),
  ({((0,0),true),((0,1),true)},some (34,0,(0,2))),
  ({((0,2),false)},some (0,17,(1,2))),
  ({((0,2),false),((1,2),true)},some (0,15,(2,2))),
  ({((0,2),false),((1,2),true),((2,2),true)},some (4,0,(3,0))),
  ({((1,2),true),((2,2),true),((3,0),false)},some (0,22,(1,0))),
  ({((1,0),true),((1,2),true),((2,2),true),((3,0),false)},some (28,0,(1,1))),
  ({((1,1),false),((2,2),true),((3,0),false)},some (0,19,(2,0))),
  ({((1,1),false),((2,0),true),((2,2),true)},some (25,15,(2,1))),
  ({((0,2),false),((1,2),true),((2,2),true),((3,0),true)},some (4,0,(3,1))),
  ({((1,2),true),((2,2),true),((3,1),false)},some (2,0,(1,0))),
  ({((1,0),false),((2,2),true),((3,1),false)},some (0,18,(2,0))),
  ({((2,0),true),((2,2),true),((3,1),false)},some (21,8,(2,1))),
  ({((1,0),true),((1,2),true),((3,1),false)},some (21,8,(1,1))),
  ({((0,2),false),((3,0),true),((3,1),true)},some (18,2,(3,2))),
  ({((2,2),false),((3,2),false)},none),
  ({((1,2),false),((3,2),false)},none),
  ({((0,2),false),((3,2),false)},none),
  ({((1,2),false),((2,2),false)},none),
  ({((0,2),false),((2,2),false)},none),
  ({((0,2),false),((1,2),false)},none),
  ({((2,1),false),((3,1),false)},none),
  ({((1,1),false),((3,1),false)},none),
  ({((0,1),false),((3,1),false)},none),
  ({((1,1),false),((2,1),false)},none),
  ({((0,1),false),((2,1),false)},none),
  ({((0,1),false),((1,1),false)},none),
  ({((2,0),false),((3,0),false)},none),
  ({((1,0),false),((3,0),false)},none),
  ({((0,0),false),((3,0),false)},none),
  ({((1,0),false),((2,0),false)},none),
  ({((0,0),false),((2,0),false)},none),
  ({((0,0),false),((1,0),false)},none),
  ({((3,0),true),((3,1),true),((3,2),true)},none),
  ({((2,0),true),((2,1),true),((2,2),true)},none),
  ({((1,0),true),((1,1),true),((1,2),true)},none),
  ({((0,0),true),((0,1),true),((0,2),true)},none)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem zero_model : IsRefutation (PHP 4 3) (zero.map Prod.fst) ∧ zero.length = 64 ∧ shared zero = 0 :=
  ⟨⟨chkR_sound _ (axPHP 4 3) (axPHP_sound 4 3) _ (by decide +kernel), by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

def one : List (Clause V × Hint) := [
  (∅,some (13,0,(2,0))),
  ({((2,0),false)},some (0,54,(0,0))),
  ({((0,0),true),((2,0),false)},some (0,52,(1,0))),
  ({((0,0),true),((1,0),true),((2,0),false)},some (0,48,(3,0))),
  ({((0,0),true),((1,0),true),((3,0),true)},some (4,0,(0,1))),
  ({((0,1),false),((1,0),true),((3,0),true)},some (0,45,(1,1))),
  ({((0,1),false),((1,0),true),((1,1),true),((3,0),true)},some (53,0,(1,2))),
  ({((0,1),false),((1,2),false),((3,0),true)},some (0,40,(3,1))),
  ({((1,2),false),((3,0),true),((3,1),true)},some (49,32,(3,2))),
  ({((0,0),true),((0,1),true),((1,0),true),((3,0),true)},some (51,0,(0,2))),
  ({((0,2),false),((1,0),true),((3,0),true)},some (2,0,(1,1))),
  ({((0,2),false),((1,1),false),((3,0),true)},some (0,35,(3,1))),
  ({((0,2),false),((3,0),true),((3,1),true)},some (45,29,(3,2))),
  ({((0,2),false),((1,0),true),((1,1),true)},some (46,31,(1,2))),
  ({((2,0),true)},some (11,0,(2,1))),
  ({((2,1),false)},some (0,34,(0,1))),
  ({((0,1),true),((2,1),false)},some (0,32,(1,1))),
  ({((0,1),true),((1,1),true),((2,1),false)},some (4,0,(3,0))),
  ({((0,1),true),((1,1),true),((3,0),false)},some (0,35,(0,0))),
  ({((0,0),true),((0,1),true),((1,1),true),((3,0),false)},some (41,0,(0,2))),
  ({((0,2),false),((1,1),true),((3,0),false)},some (0,32,(1,0))),
  ({((0,2),false),((1,0),true),((1,1),true)},some (38,23,(1,2))),
  ({((0,1),true),((1,1),true),((2,1),false),((3,0),true)},some (0,23,(3,1))),
  ({((0,1),true),((1,1),true),((3,0),true),((3,1),true)},some (34,0,(3,2))),
  ({((0,1),true),((1,1),true),((3,2),false)},some (0,17,(0,2))),
  ({((0,1),true),((0,2),true),((1,1),true),((3,2),false)},some (12,15,(1,2))),
  ({((2,0),true),((2,1),true)},some (32,0,(2,2))),
  ({((2,2),false)},some (0,16,(0,2))),
  ({((0,2),true),((2,2),false)},some (0,14,(1,2))),
  ({((0,2),true),((1,2),true),((2,2),false)},some (4,0,(3,0))),
  ({((0,2),true),((1,2),true),((3,0),false)},some (0,23,(0,0))),
  ({((0,0),true),((0,2),true),((1,2),true),((3,0),false)},some (29,0,(0,1))),
  ({((0,1),false),((1,2),true),((3,0),false)},some (0,20,(1,0))),
  ({((0,1),false),((1,0),true),((1,2),true)},some (26,17,(1,1))),
  ({((0,2),true),((1,2),true),((2,2),false),((3,0),true)},some (2,0,(3,1))),
  ({((0,2),true),((1,2),true),((3,1),false)},some (0,12,(0,1))),
  ({((0,1),true),((0,2),true),((1,2),true),((3,1),false)},some (1,10,(1,1))),
  ({((2,2),false),((3,0),true),((3,1),true)},some (20,2,(3,2))),
  ({((0,1),true),((0,2),true),((1,1),true),((1,2),true)},some (22,0,(0,0))),
  ({((0,0),false),((1,1),true),((1,2),true)},some (20,17,(1,0))),
  ({((2,2),false),((3,2),false)},none),
  ({((1,2),false),((3,2),false)},none),
  ({((0,2),false),((3,2),false)},none),
  ({((1,2),false),((2,2),false)},none),
  ({((0,2),false),((2,2),false)},none),
  ({((0,2),false),((1,2),false)},none),
  ({((2,1),false),((3,1),false)},none),
  ({((1,1),false),((3,1),false)},none),
  ({((0,1),false),((3,1),false)},none),
  ({((1,1),false),((2,1),false)},none),
  ({((0,1),false),((2,1),false)},none),
  ({((0,1),false),((1,1),false)},none),
  ({((2,0),false),((3,0),false)},none),
  ({((1,0),false),((3,0),false)},none),
  ({((0,0),false),((3,0),false)},none),
  ({((1,0),false),((2,0),false)},none),
  ({((0,0),false),((2,0),false)},none),
  ({((0,0),false),((1,0),false)},none),
  ({((3,0),true),((3,1),true),((3,2),true)},none),
  ({((2,0),true),((2,1),true),((2,2),true)},none),
  ({((1,0),true),((1,1),true),((1,2),true)},none),
  ({((0,0),true),((0,1),true),((0,2),true)},none)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem one_model : IsRefutation (PHP 4 3) (one.map Prod.fst) ∧ one.length = 62 ∧ shared one = 1 :=
  ⟨⟨chkR_sound _ (axPHP 4 3) (axPHP_sound 4 3) _ (by decide +kernel), by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

def two : List (Clause V × Hint) := [
  (∅,some (9,0,(2,0))),
  ({((2,0),false)},some (0,52,(0,0))),
  ({((0,0),true),((2,0),false)},some (0,50,(1,0))),
  ({((0,0),true),((1,0),true),((2,0),false)},some (0,46,(3,0))),
  ({((0,0),true),((1,0),true),((3,0),true)},some (2,0,(3,1))),
  ({((0,0),true),((1,0),true),((3,1),false)},some (0,40,(0,1))),
  ({((0,0),true),((0,1),true),((1,0),true),((3,1),false)},some (29,38,(1,1))),
  ({((0,0),true),((1,0),true),((3,0),true),((3,1),true)},some (48,0,(3,2))),
  ({((0,0),true),((1,0),true),((3,2),false)},some (0,31,(0,2))),
  ({((0,0),true),((0,2),true),((1,0),true),((3,2),false)},some (24,29,(1,2))),
  ({((2,0),true)},some (11,0,(2,1))),
  ({((2,1),false)},some (0,36,(0,1))),
  ({((0,1),true),((2,1),false)},some (0,34,(1,1))),
  ({((0,1),true),((1,1),true),((2,1),false)},some (2,0,(3,0))),
  ({((0,1),true),((1,1),true),((3,0),false)},some (0,37,(0,0))),
  ({((0,0),true),((0,1),true),((1,1),true),((3,0),false)},some (20,35,(1,0))),
  ({((0,1),true),((1,1),true),((2,1),false),((3,0),true)},some (0,27,(3,1))),
  ({((0,1),true),((1,1),true),((3,0),true),((3,1),true)},some (38,0,(3,2))),
  ({((0,1),true),((1,1),true),((3,2),false)},some (2,0,(0,0))),
  ({((0,0),false),((1,1),true),((3,2),false)},some (0,35,(1,0))),
  ({((1,0),true),((1,1),true),((3,2),false)},some (37,18,(1,2))),
  ({((0,0),true),((0,1),true),((3,2),false)},some (37,18,(0,2))),
  ({((2,0),true),((2,1),true)},some (34,0,(2,2))),
  ({((2,2),false)},some (0,18,(0,2))),
  ({((0,2),true),((2,2),false)},some (0,16,(1,2))),
  ({((0,2),true),((1,2),true),((2,2),false)},some (2,0,(3,0))),
  ({((0,2),true),((1,2),true),((3,0),false)},some (0,25,(0,0))),
  ({((0,0),true),((0,2),true),((1,2),true),((3,0),false)},some (6,23,(1,0))),
  ({((0,2),true),((1,2),true),((2,2),false),((3,0),true)},some (4,0,(3,1))),
  ({((0,2),true),((1,2),true),((3,1),false)},some (2,0,(0,0))),
  ({((0,0),false),((1,2),true),((3,1),false)},some (0,24,(1,0))),
  ({((1,0),true),((1,2),true),((3,1),false)},some (26,13,(1,1))),
  ({((0,0),true),((0,2),true),((3,1),false)},some (26,13,(0,1))),
  ({((2,2),false),((3,0),true),((3,1),true)},some (22,4,(3,2))),
  ({((0,0),true),((0,2),true),((1,0),true),((1,2),true)},some (24,0,(0,1))),
  ({((0,1),false),((1,0),true),((1,2),true)},some (22,13,(1,1))),
  ({((0,0),true),((0,1),true),((1,0),true),((1,1),true)},some (22,0,(0,2))),
  ({((0,2),false),((1,0),true),((1,1),true)},some (20,5,(1,2))),
  ({((2,2),false),((3,2),false)},none),
  ({((1,2),false),((3,2),false)},none),
  ({((0,2),false),((3,2),false)},none),
  ({((1,2),false),((2,2),false)},none),
  ({((0,2),false),((2,2),false)},none),
  ({((0,2),false),((1,2),false)},none),
  ({((2,1),false),((3,1),false)},none),
  ({((1,1),false),((3,1),false)},none),
  ({((0,1),false),((3,1),false)},none),
  ({((1,1),false),((2,1),false)},none),
  ({((0,1),false),((2,1),false)},none),
  ({((0,1),false),((1,1),false)},none),
  ({((2,0),false),((3,0),false)},none),
  ({((1,0),false),((3,0),false)},none),
  ({((0,0),false),((3,0),false)},none),
  ({((1,0),false),((2,0),false)},none),
  ({((0,0),false),((2,0),false)},none),
  ({((0,0),false),((1,0),false)},none),
  ({((3,0),true),((3,1),true),((3,2),true)},none),
  ({((2,0),true),((2,1),true),((2,2),true)},none),
  ({((1,0),true),((1,1),true),((1,2),true)},none),
  ({((0,0),true),((0,1),true),((0,2),true)},none)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem two_model : IsRefutation (PHP 4 3) (two.map Prod.fst) ∧ two.length = 60 ∧ shared two = 2 :=
  ⟨⟨chkR_sound _ (axPHP 4 3) (axPHP_sound 4 3) _ (by decide +kernel), by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

def three : List (Clause V × Hint) := [
  (∅,some (9,0,(2,0))),
  ({((2,0),false)},some (0,50,(0,0))),
  ({((0,0),true),((2,0),false)},some (0,48,(1,0))),
  ({((0,0),true),((1,0),true),((2,0),false)},some (0,44,(3,0))),
  ({((0,0),true),((1,0),true),((3,0),true)},some (2,0,(3,1))),
  ({((0,0),true),((1,0),true),((3,1),false)},some (0,38,(0,1))),
  ({((0,0),true),((0,1),true),((1,0),true),((3,1),false)},some (27,36,(1,1))),
  ({((0,0),true),((1,0),true),((3,0),true),((3,1),true)},some (46,0,(3,2))),
  ({((0,0),true),((1,0),true),((3,2),false)},some (0,29,(0,2))),
  ({((0,0),true),((0,2),true),((1,0),true),((3,2),false)},some (22,27,(1,2))),
  ({((2,0),true)},some (9,0,(2,1))),
  ({((2,1),false)},some (0,34,(0,1))),
  ({((0,1),true),((2,1),false)},some (0,32,(1,1))),
  ({((0,1),true),((1,1),true),((2,1),false)},some (2,0,(3,0))),
  ({((0,1),true),((1,1),true),((3,0),false)},some (0,35,(0,0))),
  ({((0,0),true),((0,1),true),((1,1),true),((3,0),false)},some (18,33,(1,0))),
  ({((0,1),true),((1,1),true),((2,1),false),((3,0),true)},some (0,25,(3,1))),
  ({((0,1),true),((1,1),true),((3,0),true),((3,1),true)},some (36,0,(3,2))),
  ({((0,1),true),((1,1),true),((3,2),false)},some (0,19,(0,2))),
  ({((0,1),true),((0,2),true),((1,1),true),((3,2),false)},some (10,17,(1,2))),
  ({((2,0),true),((2,1),true)},some (34,0,(2,2))),
  ({((2,2),false)},some (0,18,(0,2))),
  ({((0,2),true),((2,2),false)},some (0,16,(1,2))),
  ({((0,2),true),((1,2),true),((2,2),false)},some (2,0,(3,0))),
  ({((0,2),true),((1,2),true),((3,0),false)},some (0,25,(0,0))),
  ({((0,0),true),((0,2),true),((1,2),true),((3,0),false)},some (6,23,(1,0))),
  ({((0,2),true),((1,2),true),((2,2),false),((3,0),true)},some (2,0,(3,1))),
  ({((0,2),true),((1,2),true),((3,1),false)},some (0,16,(0,1))),
  ({((0,1),true),((0,2),true),((1,2),true),((3,1),false)},some (1,14,(1,1))),
  ({((2,2),false),((3,0),true),((3,1),true)},some (24,6,(3,2))),
  ({((0,1),true),((0,2),true),((1,1),true),((1,2),true)},some (26,0,(0,0))),
  ({((0,0),false),((1,1),true),((1,2),true)},some (24,21,(1,0))),
  ({((0,0),true),((0,2),true),((1,0),true),((1,2),true)},some (24,0,(0,1))),
  ({((0,1),false),((1,0),true),((1,2),true)},some (22,13,(1,1))),
  ({((0,0),true),((0,1),true),((1,0),true),((1,1),true)},some (22,0,(0,2))),
  ({((0,2),false),((1,0),true),((1,1),true)},some (20,5,(1,2))),
  ({((2,2),false),((3,2),false)},none),
  ({((1,2),false),((3,2),false)},none),
  ({((0,2),false),((3,2),false)},none),
  ({((1,2),false),((2,2),false)},none),
  ({((0,2),false),((2,2),false)},none),
  ({((0,2),false),((1,2),false)},none),
  ({((2,1),false),((3,1),false)},none),
  ({((1,1),false),((3,1),false)},none),
  ({((0,1),false),((3,1),false)},none),
  ({((1,1),false),((2,1),false)},none),
  ({((0,1),false),((2,1),false)},none),
  ({((0,1),false),((1,1),false)},none),
  ({((2,0),false),((3,0),false)},none),
  ({((1,0),false),((3,0),false)},none),
  ({((0,0),false),((3,0),false)},none),
  ({((1,0),false),((2,0),false)},none),
  ({((0,0),false),((2,0),false)},none),
  ({((0,0),false),((1,0),false)},none),
  ({((3,0),true),((3,1),true),((3,2),true)},none),
  ({((2,0),true),((2,1),true),((2,2),true)},none),
  ({((1,0),true),((1,1),true),((1,2),true)},none),
  ({((0,0),true),((0,1),true),((0,2),true)},none)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem three_model : IsRefutation (PHP 4 3) (three.map Prod.fst) ∧ three.length = 58 ∧ shared three = 3 :=
  ⟨⟨chkR_sound _ (axPHP 4 3) (axPHP_sound 4 3) _ (by decide +kernel), by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

end PEqualNP.Outside.L_pcx_151.Cuts
