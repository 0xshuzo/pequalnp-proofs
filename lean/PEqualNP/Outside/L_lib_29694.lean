import Mathlib.Data.List.Basic

namespace PEqualNP.Outside.L_lib_29694_aux


def Arc (N : List (List ℕ)) (x y : ℕ) : Prop := y ∈ N.getD x []

def WalkPair (N : List (List ℕ)) (u v : ℕ) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = u ∧ q 0 = v ∧
    (∀ i, Arc N (p i) (p (i+1)) ∧ Arc N (q i) (q (i+1))) ∧
    ∀ i j, p i ≠ q j

def follow (next : ℕ → ℕ) (root : ℕ) : ℕ → ℕ
  | 0 => root
  | i+1 => next (follow next root i)

def follows (N : List (List ℕ)) (next : ℕ → ℕ) (S : List ℕ) : Bool :=
  S.all (fun x => S.contains (next x) && (N.getD x []).contains (next x))

theorem follows_sound {N : List (List ℕ)} {next : ℕ → ℕ} {S : List ℕ}
    (h : follows N next S = true) :
    ∀ x ∈ S, next x ∈ S ∧ Arc N x (next x) := by
  intro x hx
  have hc := List.all_eq_true.mp h x hx
  simpa [Arc] using hc

theorem disjoint_sound {S T : List ℕ} (h : S.all (fun x => !T.contains x) = true) :
    ∀ x ∈ S, x ∉ T := by
  intro x hx
  have hc := List.all_eq_true.mp h x hx
  simpa using hc

theorem stays {N : List (List ℕ)} {S : List ℕ} {next : ℕ → ℕ} {u : ℕ}
    (start : u ∈ S) (step : ∀ x ∈ S, next x ∈ S ∧ Arc N x (next x)) :
    ∀ i, follow next u i ∈ S := by
  intro i
  induction i with
  | zero => exact start
  | succ i ih => exact (step _ ih).1

theorem walk_pair {N : List (List ℕ)} {u v : ℕ} {S T : List ℕ} {next : ℕ → ℕ}
    (hu : u ∈ S) (hv : v ∈ T) (disjoint : ∀ x ∈ S, x ∉ T)
    (hS : ∀ x ∈ S, next x ∈ S ∧ Arc N x (next x))
    (hT : ∀ x ∈ T, next x ∈ T ∧ Arc N x (next x)) :
    WalkPair N u v := by
  refine ⟨follow next u,follow next v,rfl,rfl,?_,?_⟩
  · intro i
    exact ⟨(hS _ (stays hu hS i)).2,(hT _ (stays hv hT i)).2⟩
  · intro i j h
    exact disjoint _ (stays hu hS i) (h.symm ▸ stays hv hT j)

def graph : List (List ℕ) := [[2], [12], [6, 7], [8, 9], [10, 11], [0], [3, 10], [3, 16], [4, 13], [4, 17], [5, 13], [5, 18], [6, 8], [19, 20], [15], [7], [9], [11], [1], [14], [14]]
def leftPath : List ℕ := [0, 2, 6, 10, 5]
def rightPath : List ℕ := [1, 12, 8, 4, 11, 18]
def next (i : ℕ) : ℕ := ([2, 12, 6, 0, 11, 0, 10, 0, 4, 0, 5, 18, 8, 0, 0, 0, 0, 0, 1, 0, 0] : List ℕ).getD i 0

theorem certified : WalkPair graph 0 1 :=
  walk_pair (S := leftPath) (T := rightPath) (next := next)
    (by decide +kernel) (by decide +kernel)
    (disjoint_sound (by decide +kernel))
    (follows_sound (by decide +kernel)) (follows_sound (by decide +kernel))

end PEqualNP.Outside.L_lib_29694_aux

theorem PEqualNP.Outside.L_lib_29694 :
    let N : List (List ℕ) := [[2], [12], [6, 7], [8, 9], [10, 11], [0], [3, 10], [3, 16], [4, 13], [4, 17], [5, 13],
  [5, 18], [6, 8], [19, 20], [15], [7], [9], [11], [1], [14], [14]]
(∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
  (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
  (∀ i j : ℕ, p i ≠ q j)) := by
  exact PEqualNP.Outside.L_lib_29694_aux.certified
