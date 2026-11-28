import PEqualNP.Defs
namespace PEqualNP.Outside.Rails9806
/-- A decoder may inspect the shared bit in both polarities at arbitrarily many ports. -/
theorem selectors {X : Type} (le : X → X → Prop) (refl : ∀ x, le x x)
    (trans : ∀ {x y z}, le x y → le y z → le x z) (dec : X → Bool → Bool) (f : X → Bool) :
    (∃ h : X → Bool,
      (∀ x y, le x y → h x = true → h y = true) ∧ ∀ x, dec x (h x) = f x) ↔
    ¬ ∃ u v, le u v ∧ dec u false ≠ f u ∧ dec v true ≠ f v := by
  classical
  constructor
  · rintro ⟨h,hm,he⟩ ⟨u,v,luv,pu,nv⟩
    have t : h u = true := by
      cases hu : h u
      · exact (pu (hu ▸ he u)).elim
      · rfl
    exact nv ((hm u v luv t) ▸ he v)
  · intro no
    let h (x : X) := decide (∃ u, le u x ∧ dec u false ≠ f u)
    refine ⟨h,?_,?_⟩
    · intro x y hxy hx
      obtain ⟨u,ux,p⟩ := of_decide_eq_true hx
      exact decide_eq_true ⟨u,trans ux hxy,p⟩
    · intro x
      cases hx : h x with
      | false =>
        by_contra neq
        have t : h x = true := decide_eq_true ⟨x,refl x,neq⟩
        simp [hx] at t
      | true =>
        obtain ⟨u,ux,p⟩ := of_decide_eq_true hx
        by_contra neq
        exact no ⟨u,x,ux,p,neq⟩
end PEqualNP.Outside.Rails9806

namespace PEqualNP.Outside.Rails9806
abbrev V := Fin 14
def row (u : Nat) (i : V) := u.testBit i.val
def edges : List (V × V) := [(1,7),(3,7),(2,8),(6,8),(1,9),(5,9),(6,9),(0,10),(4,10),(5,10),(3,11),(4,11),(6,11),(2,12),(3,12),(5,12),(1,13),(2,13),(4,13)]
def target (x : V → Bool) := edges.any (fun p => x p.1 && x p.2)
abbrev Op := Nat × Nat × Nat
def tape : List Op := [(0,7,11),(0,10,13),(0,11,15),(0,9,12),(0,8,11),(0,7,9),(0,12,14),(1,4,16),(1,5,17),(0,0,5),(1,10,23),(0,13,19),(1,1,25),(0,9,18),(0,24,22),(1,6,27),(0,21,28),(0,8,12),(1,3,20),(0,32,26),(0,33,30),(0,13,31),(1,2,35),(0,29,36),(0,37,34)]
def step (i j : Nat) (phase bit : Bool) (w : List Bool) (t : Op) :=
  let k := w.length-14
  let a := w.getD t.2.1 false
  let b := w.getD t.2.2 false
  let h := if phase then !bit else bit
  w ++ [if k=i then h else if k=j then !h else if t.1=1 then a&&b else a||b]
def output (i j : Nat) (phase bit : Bool) (x : V → Bool) :=
  (tape.foldl (step i j phase bit) (List.ofFn x)).getD 38 false

def fits (p : Bool) := ∃ h : (V → Bool) → Bool,
  (∀ x y, (∀ a, x a = true → y a = true) → h x = true → h y = true) ∧
  ∀ x, output 1 9 p (h x) x = target x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem forced : ∀ p : Bool, ¬ fits p := by
  intro p witness
  let w : Nat × Nat := if p then (16,8208) else (1024,1025)
  have obstruction : (∀ a : V, row w.1 a = true → row w.2 a = true) ∧
      output 1 9 p false (row w.1) ≠ target (row w.1) ∧
      output 1 9 p true (row w.2) ≠ target (row w.2) := by
    dsimp only [w]
    cases p <;> decide +kernel
  obtain ⟨h, mono, correct⟩ := witness
  have high : h (row w.1) = true := by
    cases hh : h (row w.1) with
    | false => exact (obstruction.2.1 (hh ▸ correct (row w.1))).elim
    | true => rfl
  exact obstruction.2.2 ((mono _ _ obstruction.1 high) ▸ correct (row w.2))
end PEqualNP.Outside.Rails9806
