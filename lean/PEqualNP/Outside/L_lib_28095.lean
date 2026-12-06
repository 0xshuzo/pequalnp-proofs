import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28095

/-- The vertices of A with an out-neighbour in A. -/
def prune (N : List (List ℕ)) (A : List ℕ) : List ℕ :=
  A.filter (fun v => (N.getD v []).any (fun w => decide (w ∈ A)))

/-- Pruning k times. -/
def gcs (N : List (List ℕ)) : ℕ → List ℕ → List ℕ
  | 0, A => A
  | k + 1, A => gcs N k (prune N A)

theorem prune_keeps (N : List (List ℕ)) (P : ℕ → Prop)
    (hcl : ∀ v, P v → ∃ w ∈ N.getD v [], P w) (A : List ℕ) (hA : ∀ v, P v → v ∈ A) :
    ∀ v, P v → v ∈ prune N A := by
  intro v hv
  obtain ⟨w, hw, hPw⟩ := hcl v hv
  simp only [prune, List.mem_filter, List.any_eq_true, decide_eq_true_eq]
  exact ⟨hA v hv, w, hw, hA w hPw⟩

theorem gcs_keeps (N : List (List ℕ)) (P : ℕ → Prop)
    (hcl : ∀ v, P v → ∃ w ∈ N.getD v [], P w) :
    ∀ (k : ℕ) (A : List ℕ), (∀ v, P v → v ∈ A) → ∀ v, P v → v ∈ gcs N k A
  | 0, A, hA => by
      intro v hv
      simp only [gcs]
      exact hA v hv
  | k + 1, A, hA => by
      intro v hv
      simp only [gcs]
      exact gcs_keeps N P hcl k (prune N A) (prune_keeps N P hcl A hA) v hv

/-- With the vertices of path shut out, no endless walk leaves b. -/
def away (N : List (List ℕ)) (b : ℕ) (path : List ℕ) : Bool :=
  !(decide (b ∈ gcs N N.length ((List.range N.length).filter (fun v => !(decide (v ∈ path))))))

/-- Every way of extending the walk whose visited vertices are path (latest first) reaches a point where b is cut off. -/
def chk (N : List (List ℕ)) (b : ℕ) : ℕ → List ℕ → Bool
  | 0, path => away N b path
  | f + 1, path =>
      away N b path ||
      (N.getD (path.headD 0) []).all (fun w => !(decide (w ∈ path)) && chk N b f (w :: path))

theorem away_false (N : List (List ℕ)) (b : ℕ) (q : ℕ → ℕ) (hq0 : q 0 = b)
    (hqs : ∀ j, q (j + 1) ∈ N.getD (q j) []) (hqb : ∀ j, q j < N.length)
    (p : ℕ → ℕ) (hd : ∀ i j, p i ≠ q j) (path : List ℕ) (hpath : ∀ v ∈ path, ∃ i, p i = v) :
    away N b path = false := by
  have h := gcs_keeps N (fun v => ∃ j, q j = v)
    (by
      rintro v ⟨j, rfl⟩
      exact ⟨q (j + 1), hqs j, j + 1, rfl⟩)
    N.length ((List.range N.length).filter (fun v => !(decide (v ∈ path))))
    (by
      rintro v ⟨j, rfl⟩
      simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not]
      refine ⟨hqb j, ?_⟩
      intro hmem
      obtain ⟨i, hi⟩ := hpath _ hmem
      exact hd i j hi)
    b ⟨0, hq0⟩
  simp only [away, Bool.not_eq_false', decide_eq_true_eq]
  exact h

theorem chk_sound (N : List (List ℕ)) (b : ℕ) (q : ℕ → ℕ) (hq0 : q 0 = b)
    (hqs : ∀ j, q (j + 1) ∈ N.getD (q j) []) (hqb : ∀ j, q j < N.length)
    (p : ℕ → ℕ) (hps : ∀ i, p (i + 1) ∈ N.getD (p i) []) (hd : ∀ i j, p i ≠ q j) :
    ∀ (f k : ℕ) (path : List ℕ), path.headD 0 = p k → (∀ v ∈ path, ∃ i, p i = v) →
      chk N b f path = true → False
  | 0, k, path, _, hpath, hc => by
      simp only [chk] at hc
      rw [away_false N b q hq0 hqs hqb p hd path hpath] at hc
      exact Bool.false_ne_true hc
  | f + 1, k, path, hhead, hpath, hc => by
      simp only [chk] at hc
      rw [away_false N b q hq0 hqs hqb p hd path hpath, Bool.false_or, List.all_eq_true] at hc
      have hw := hc (p (k + 1)) (by rw [hhead]; exact hps k)
      rw [Bool.and_eq_true] at hw
      refine chk_sound N b q hq0 hqs hqb p hps hd f (k + 1) (p (k + 1) :: path) rfl ?_ hw.2
      intro v hv
      rcases List.mem_cons.mp hv with h | h
      · exact ⟨k + 1, h.symm⟩
      · exact hpath v h

/-- The finite check: arcs stay inside the vertex set, and the search from a succeeds. -/
def okB (N : List (List ℕ)) (a b : ℕ) : Bool :=
  N.all (fun row => row.all (fun w => decide (w < N.length))) && chk N b N.length [a]

theorem main (N : List (List ℕ)) (a b : ℕ) (hok : okB N a b = true) (hb : b < N.length) :
    ¬ (∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  rintro ⟨p, q, hp0, hq0, hs, hd⟩
  simp only [okB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hrows, hc⟩ := hok
  have hqb : ∀ j, q j < N.length := by
    intro j
    cases j with
    | zero => rw [hq0]; exact hb
    | succ k =>
      have hm := (hs k).2
      rcases Nat.lt_or_ge (q k) N.length with hlt | hge
      · rw [List.getD_eq_getElem _ _ hlt] at hm
        exact hrows _ (List.getElem_mem hlt) _ hm
      · rw [List.getD_eq_default _ _ hge] at hm
        simp at hm
  refine chk_sound N b q hq0 (fun j => (hs j).2) hqb p (fun i => (hs i).1) hd N.length 0 [a] ?_ ?_ hc
  · simp [hp0]
  · intro v hv
    rw [List.mem_singleton] at hv
    exact ⟨0, by rw [hp0, hv]⟩

theorem check : okB [[2, 9, 16], [3, 4, 6], [3, 9, 10], [4, 10], [5, 11, 12], [6, 12], [7, 13, 14], [8, 14], [0, 15], [10, 16], [11, 17, 18], [12, 18], [13, 19, 20], [14, 20], [15, 21, 22], [0, 22], [1, 17], [1, 18], [1, 19], [1, 20], [1, 21], [1, 22], [0, 1]] 0 1 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28095

theorem PEqualNP.Outside.L_lib_28095 : let N : List (List ℕ) := [[2, 9, 16], [3, 4, 6], [3, 9, 10], [4, 10], [5, 11, 12], [6, 12], [7, 13, 14], [8, 14], [0, 15], [10, 16], [11, 17, 18], [12, 18], [13, 19, 20], [14, 20], [15, 21, 22], [0, 22], [1, 17], [1, 18], [1, 19], [1, 20], [1, 21], [1, 22], [0, 1]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  exact PEqualNP.Outside.L_lib_28095.main [[2, 9, 16], [3, 4, 6], [3, 9, 10], [4, 10], [5, 11, 12], [6, 12], [7, 13, 14], [8, 14], [0, 15], [10, 16], [11, 17, 18], [12, 18], [13, 19, 20], [14, 20], [15, 21, 22], [0, 22], [1, 17], [1, 18], [1, 19], [1, 20], [1, 21], [1, 22], [0, 1]] 0 1
    PEqualNP.Outside.L_lib_28095.check (by decide)
