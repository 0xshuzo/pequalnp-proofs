import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28173_aux

def lastD (l : List ℕ) : ℕ := l.getLast?.getD 0

/-- One round of removing vertices with no out-neighbour left in `R`. -/
def step (N : List (List ℕ)) (R : List ℕ) : List ℕ :=
  R.filter (fun v => (N.getD v []).any (fun w => decide (w ∈ R)))

def iter (N : List (List ℕ)) : ℕ → List ℕ → List ℕ
  | 0, R => R
  | k + 1, R => if (step N R).length = R.length then R else iter N k (step N R)

/-- `t` is outside the (approximate) largest out-closed set avoiding `S`. -/
def check (N : List (List ℕ)) (t : ℕ) (S : List ℕ) : Bool :=
  !(decide (t ∈ iter N N.length ((List.range N.length).filter (fun v => !(decide (v ∈ S))))))

def chk (N : List (List ℕ)) (t : ℕ) : ℕ → List ℕ → Bool
  | k, pa => check N t pa || match k with
      | 0 => false
      | k + 1 => (N.getD (lastD pa) []).all (fun w => !(decide (w ∈ pa)) && chk N t k (pa ++ [w]))

theorem lastD_range (p : ℕ → ℕ) (i : ℕ) : lastD ((List.range (i + 1)).map p) = p i := by
  simp [lastD, List.range_succ, List.getLast?_append]

theorem step_sub (N : List (List ℕ)) (Y : ℕ → Prop)
    (hY : ∀ y, Y y → ∃ w ∈ N.getD y [], Y w) (R : List ℕ) (hR : ∀ y, Y y → y ∈ R) :
    ∀ y, Y y → y ∈ step N R := by
  intro y hy
  unfold step
  rw [List.mem_filter]
  refine ⟨hR y hy, ?_⟩
  obtain ⟨w, hw, hYw⟩ := hY y hy
  rw [List.any_eq_true]
  exact ⟨w, hw, by simpa using hR w hYw⟩

theorem iter_sub (N : List (List ℕ)) (Y : ℕ → Prop)
    (hY : ∀ y, Y y → ∃ w ∈ N.getD y [], Y w) :
    ∀ k (R : List ℕ), (∀ y, Y y → y ∈ R) → ∀ y, Y y → y ∈ iter N k R := by
  intro k
  induction k with
  | zero => intro R hR; exact hR
  | succ k ih =>
    intro R hR
    simp only [iter]
    split_ifs
    · exact hR
    · exact ih (step N R) (step_sub N Y hY R hR)

theorem check_false (N : List (List ℕ)) (a b : ℕ → ℕ)
    (hb : ∀ i, b (i + 1) ∈ N.getD (b i) []) (hd : ∀ i j, a i ≠ b j) (i : ℕ) :
    check N (b 0) ((List.range (i + 1)).map a) = false := by
  have hY : ∀ y, (∃ j, b j = y) → ∃ w ∈ N.getD y [], ∃ j, b j = w := by
    rintro y ⟨j, rfl⟩
    exact ⟨b (j + 1), hb j, j + 1, rfl⟩
  have h0 : ∀ y, (∃ j, b j = y) → y ∈ (List.range N.length).filter
      (fun v => !(decide (v ∈ (List.range (i + 1)).map a))) := by
    rintro y ⟨j, rfl⟩
    rw [List.mem_filter, List.mem_range]
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have h1 := hb j
      have hlen : N.length ≤ b j := by omega
      rw [List.getD_eq_default _ _ hlen] at h1
      simp at h1
    · simp only [Bool.not_eq_true', decide_eq_false_iff_not, List.mem_map, List.mem_range,
        not_exists, not_and]
      intro x _ hx
      exact hd x j hx
  have hm := iter_sub N (fun y => ∃ j, b j = y) hY N.length _ h0 (b 0) ⟨0, rfl⟩
  unfold check
  simpa using hm

theorem sound (N : List (List ℕ)) (a : ℕ → ℕ) (t : ℕ)
    (ha : ∀ i, a (i + 1) ∈ N.getD (a i) []) :
    ∀ k i, chk N t k ((List.range (i + 1)).map a) = true →
      ∃ j, check N t ((List.range (j + 1)).map a) = true := by
  intro k
  induction k with
  | zero =>
    intro i h
    simp only [chk, Bool.or_false] at h
    exact ⟨i, h⟩
  | succ k ih =>
    intro i h
    simp only [chk, Bool.or_eq_true, List.all_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact ⟨i, h⟩
    · rw [lastD_range] at h
      have h2 := (h (a (i + 1)) (ha i)).2
      have e1 : (List.range (i + 1)).map a ++ [a (i + 1)] = (List.range (i + 1 + 1)).map a := by
        simp [List.range_succ]
      rw [e1] at h2
      exact ih (i + 1) h2

theorem main (N : List (List ℕ)) (a b : ℕ → ℕ)
    (ha : ∀ i, a (i + 1) ∈ N.getD (a i) []) (hb : ∀ i, b (i + 1) ∈ N.getD (b i) [])
    (hd : ∀ i j, a i ≠ b j) (k : ℕ) (h : chk N (b 0) k [a 0] = true) : False := by
  have e : (List.range (0 + 1)).map a = [a 0] := by simp
  obtain ⟨j, hj⟩ := sound N a (b 0) ha k 0 (by rw [e]; exact h)
  rw [check_false N a b hb hd j] at hj
  exact Bool.false_ne_true hj

def NN : List (List ℕ) := [[1, 12], [2, 23], [3, 14], [1, 4], [5, 16], [1, 6], [7, 18], [1, 8], [9, 20], [1, 10], [11, 22], [0, 1], [3, 13], [1, 14], [4, 15], [3, 16], [6, 17], [5, 18], [8, 19], [7, 20], [13, 21], [9, 22], [13, 23], [11, 12]]

end PEqualNP.Outside.L_lib_28173_aux

open PEqualNP.Outside.L_lib_28173_aux in
theorem PEqualNP.Outside.L_lib_28173 :
    let N : List (List ℕ) := [[1, 12], [2, 23], [3, 14], [1, 4], [5, 16], [1, 6], [7, 18], [1, 8], [9, 20], [1, 10], [11, 22], [0, 1], [3, 13], [1, 14], [4, 15], [3, 16], [6, 17], [5, 18], [8, 19], [7, 20], [13, 21], [9, 22], [13, 23], [11, 12]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 18 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hs, hdisj⟩
  have hk : chk NN 18 25 [13] = true := by decide +kernel
  exact main NN p q (fun i => (hs i).1) (fun i => (hs i).2) hdisj 25 (by rw [hp0, hq0]; exact hk)
