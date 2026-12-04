import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_167.CoreUpper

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

abbrev V := Fin 3 × Fin 4
def cert : List (Clause V × Option (Nat × Nat × V)) := [
({((0,2),true),((0,3),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true)},some (2,0,(0,1))),
({((0,1),false),((1,2),true),((1,3),true),((2,2),true),((2,3),true)},some (0,34,(2,1))),
({((0,1),false),((1,2),true),((1,3),true),((2,1),true),((2,2),true),((2,3),true)},some (10,35,(1,1))),
({((0,1),true),((0,2),true),((0,3),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true)},some (0,13,(2,0))),
({((0,1),true),((0,2),true),((0,3),true),((1,2),true),((1,3),true),((2,0),true),((2,2),true),((2,3),true)},some (26,15,(1,0))),
({((0,1),true),((0,3),true),((1,1),true),((1,3),true),((2,1),true),((2,3),true)},some (2,0,(0,2))),
({((0,2),false),((1,1),true),((1,3),true),((2,1),true),((2,3),true)},some (0,42,(2,2))),
({((0,2),false),((1,1),true),((1,3),true),((2,1),true),((2,2),true),((2,3),true)},some (5,43,(1,2))),
({((0,1),true),((0,2),true),((0,3),true),((1,1),true),((1,3),true),((2,1),true),((2,3),true)},some (0,8,(2,0))),
({((0,1),true),((0,2),true),((0,3),true),((1,1),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true)},some (34,10,(1,0))),
({((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true)},some (5,0,(0,3))),
({((0,3),false),((1,1),true),((1,2),true),((2,1),true),((2,2),true)},some (0,29,(2,3))),
({((0,3),false),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((2,3),true)},some (0,30,(1,3))),
({((1,1),true),((1,2),true),((1,3),true),((2,1),true),((2,2),true),((2,3),true)},some (42,0,(1,0))),
({((1,0),false),((2,1),true),((2,2),true),((2,3),true)},some (40,0,(2,0))),
({((1,0),false),((2,0),false)},none),
({((0,1),true),((0,2),true),((0,3),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true)},some (2,0,(2,0))),
({((0,1),true),((0,2),true),((0,3),true),((2,0),false)},some (39,0,(0,0))),
({((0,0),false),((2,0),false)},none),
({((0,1),true),((0,2),true),((0,3),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true)},some (32,0,(1,0))),
({((0,1),true),((0,2),true),((0,3),true),((1,0),false)},some (36,0,(0,0))),
({((0,0),false),((1,0),false)},none),
({((0,0),true),((0,3),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true)},some (2,0,(0,2))),
({((0,2),false),((1,0),true),((1,3),true),((2,0),true),((2,3),true)},some (0,25,(2,2))),
({((0,2),false),((1,0),true),((1,3),true),((2,0),true),((2,2),true),((2,3),true)},some (6,26,(1,2))),
({((0,0),true),((0,2),true),((0,3),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true)},some (31,0,(0,1))),
({((0,1),false),((1,0),true),((1,3),true),((2,0),true),((2,3),true)},some (0,9,(2,1))),
({((0,1),false),((1,0),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true)},some (16,10,(1,1))),
({((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true)},some (5,0,(0,3))),
({((0,3),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true)},some (0,11,(2,3))),
({((0,3),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((2,3),true)},some (0,12,(1,3))),
({((1,0),true),((1,2),true),((1,3),true),((2,0),true),((2,2),true),((2,3),true)},some (24,0,(1,1))),
({((1,1),false),((2,0),true),((2,2),true),((2,3),true)},some (22,0,(2,1))),
({((1,1),false),((2,1),false)},none),
({((0,0),true),((0,2),true),((0,3),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true)},some (22,0,(0,1))),
({((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true)},some (1,0,(2,1))),
({((0,1),false),((2,1),false)},none),
({((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true)},some (14,0,(1,1))),
({((0,1),false),((1,1),false)},none),
({((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true)},some (7,0,(0,3))),
({((0,3),false),((1,0),true),((1,1),true),((2,0),true),((2,1),true)},some (1,0,(2,3))),
({((0,3),false),((2,3),false)},none),
({((0,3),false),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,3),true)},some (1,0,(1,3))),
({((0,3),false),((1,3),false)},none),
({((1,0),true),((1,1),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true)},some (11,0,(1,2))),
({((1,2),false),((2,0),true),((2,1),true),((2,3),true)},some (9,0,(2,2))),
({((1,2),false),((2,2),false)},none),
({((0,0),true),((0,1),true),((0,3),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true)},some (9,0,(0,2))),
({((0,2),false),((1,0),true),((1,1),true),((2,0),true),((2,1),true)},some (1,0,(2,2))),
({((0,2),false),((2,2),false)},none),
({((0,2),false),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true)},some (1,0,(1,2))),
({((0,2),false),((1,2),false)},none),
({((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true)},some (3,0,(1,3))),
({((1,3),false),((2,0),true),((2,1),true),((2,2),true)},some (1,0,(2,3))),
({((1,3),false),((2,3),false)},none),
({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},none),
({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},none),
({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},none)
]

def boundary (h k : Fin 4) : Clause V :=
  ((Finset.univ : Finset V).filter fun z => z.2=h ∨ z.2=k).image fun z => (z,true)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem ok : chkR (axPHP 3 4) cert = true := by decide +kernel

set_option maxRecDepth 32000 in
private theorem ends : ∀ h∈(Finset.univ : Finset (Fin 4)), ∀ k∈(Finset.univ : Finset (Fin 4)),
    h≠k → boundary h k ∈ cert.map Prod.fst := by decide +kernel

theorem physical58 :
    ∃ π : List (Clause V), IsDerivation (PHP 3 4) π ∧ π.length=58 ∧
      ∀ h k : Fin 4, h≠k → boundary h k ∈ π := by
  refine ⟨cert.map Prod.fst,chkR_sound _ _ (axPHP_sound 3 4) _ ok,rfl,?_⟩
  exact fun h k => ends h (Finset.mem_univ _) k (Finset.mem_univ _)

end PEqualNP.Outside.L_pcx_167.CoreUpper
