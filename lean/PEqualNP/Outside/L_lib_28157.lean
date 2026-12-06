import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28157

def neighbors : List (List Nat) := [[1,8],[2,11],[3,10],[4,13],[5,12],[0,6],[7,14],[0,8],[9,16],[1,10],[11,18],[3,12],[13,20],[5,14],[15,22],[7,8],[14,17],[9,18],[16,19],[11,20],[16,21],[13,22],[16,23],[15,16]]

def search : Nat → List Nat → List Nat → Bool
  | 0, _, _ => true
  | k+1, a::as, b::bs => (neighbors.getD a []).any fun x => (neighbors.getD b []).any fun y => (!(b::bs).contains x) && (!(a::as).contains y) && (x != y) && search k (x::a::as) (y::b::bs)
  | _+1, _, _ => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
 theorem cert : search 15 [1] [5] = false := by decide +kernel

theorem sound (p q : Nat → Nat)
    (step : ∀ i, p (i+1) ∈ neighbors.getD (p i) [] ∧ q (i+1) ∈ neighbors.getD (q i) [])
    (disj : ∀ i j, p i ≠ q j) :
    ∀ k i as bs, (∀ x ∈ as, ∃ j, p j = x) → (∀ x ∈ bs, ∃ j, q j = x) →
      search k (p i::as) (q i::bs) = true := by
  intro k
  induction k with
  | zero => intro i as bs ha hb; rfl
  | succ k ih =>
    intro i as bs ha hb
    simp only [search, List.any_eq_true]
    refine ⟨p (i+1), (step i).1, q (i+1), (step i).2, ?_⟩
    have hp : p (i+1) ∉ q i :: bs := by
      simp only [List.mem_cons, not_or]
      constructor
      · exact disj _ _
      · intro h
        obtain ⟨j,hj⟩ := hb _ h
        exact disj (i+1) j hj.symm
    have hq : q (i+1) ∉ p i :: as := by
      simp only [List.mem_cons, not_or]
      constructor
      · exact Ne.symm (disj _ _)
      · intro h
        obtain ⟨j,hj⟩ := ha _ h
        exact disj j (i+1) hj
    have ha' : ∀ x ∈ p i :: as, ∃ j, p j = x := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨i,rfl⟩
      · exact ha x hx
    have hb' : ∀ x ∈ q i :: bs, ∃ j, q j = x := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨i,rfl⟩
      · exact hb x hx
    simpa [hp,hq,disj (i+1) (i+1)] using ih (i+1) (p i::as) (q i::bs) ha' hb'

theorem full (p q : Nat → Nat) (hp : p 0 = 1) (hq : q 0 = 5)
    (step : ∀ i, p (i+1) ∈ neighbors.getD (p i) [] ∧ q (i+1) ∈ neighbors.getD (q i) [])
    (disj : ∀ i j, p i ≠ q j) : False := by
  have h := sound p q step disj 15 0 [] [] (by simp) (by simp)
  simp [hp,hq,cert] at h

end PEqualNP.Outside.L_lib_28157

theorem PEqualNP.Outside.L_lib_28157 : (let N : List (List ℕ) := [[1, 8], [2, 11], [3, 10], [4, 13], [5, 12], [0, 6], [7, 14], [0, 8], [9, 16], [1, 10], [11, 18], [3, 12], [13, 20], [5, 14], [15, 22], [7, 8], [14, 17], [9, 18], [16, 19], [11, 20], [16, 21], [13, 22], [16, 23], [15, 16]]
¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  dsimp only
  rintro ⟨p, q, hp, hq, hstep, hdisj⟩
  exact PEqualNP.Outside.L_lib_28157.full p q hp hq hstep hdisj
