import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30710_aux

abbrev diagonal (n i j : ℕ) : ℕ :=
  if i = 0 then 2 else if j = 0 then 1 else if i + 2 = n then 2 else 0

abbrev deleted (n a b i j : ℕ) : ℕ :=
  if i = a ∧ j = b then 0 else diagonal n i j

abbrev OK (n : ℕ) (e : ℕ → ℕ → ℕ) (col : ℕ → ℕ → Fin 3) : Prop :=
  (∀ i j : ℕ, i < n → j + 1 < n → col i j ≠ col i (j + 1)) ∧
  (∀ i j : ℕ, i + 1 < n → j < n → col i j ≠ col (i + 1) j) ∧
  (∀ i j : ℕ, i + 1 < n → j + 1 < n →
    (e i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧
    (e i j = 2 → col i (j + 1) ≠ col (i + 1) j))

def up (a b : Fin 3) : ℤ := if b = a + 1 then 1 else -1

lemma up_sign (a b : Fin 3) : up a b = 1 ∨ up a b = -1 := by unfold up; split_ifs <;> simp

set_option synthInstance.maxSize 1024 in
lemma square : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ d → c ≠ d →
    (up a b + up b d = up a c + up c d) ∧
    (a ≠ d → up a b = up c d ∧ up a c = up b d ∧ up a b = up a c) ∧
    (b ≠ c → up a b = up c d ∧ up a c = up b d ∧ up a b = -up a c) := by decide +kernel

lemma uncolorable (N : ℕ) (hN : 2 ≤ N) : ¬ ∃ c, OK (N + 1) (diagonal (N + 1)) c := by
  rintro ⟨c, hh, hv, hd⟩
  let H (i j : ℕ) := up (c i j) (c i (j + 1))
  let V (i j : ℕ) := up (c i j) (c (i + 1) j)
  have cell (i j : ℕ) (hi : i < N) (hj : j < N) :=
    square (c i j) (c i (j + 1)) (c (i + 1) j) (c (i + 1) (j + 1))
      (hh i j (by omega) (by omega)) (hv i j (by omega) (by omega))
      (hv i (j + 1) (by omega) (by omega)) (hh (i + 1) j (by omega) (by omega))
  have curl (i j : ℕ) (hi : i < N) (hj : j < N) :
      H i j + V i (j + 1) = V i j + H (i + 1) j := (cell i j hi hj).1
  let s := H 0 0
  have top (j : ℕ) (hj : j < N) :
      H 0 j = H 1 j ∧ V 0 j = V 0 (j + 1) ∧ H 0 j = -V 0 j :=
    (cell 0 j (by omega) hj).2.2 ((hd 0 j (by omega) (by omega)).2 (by simp [diagonal]))
  have topV (j : ℕ) (hj : j ≤ N) : V 0 j = -s := by
    induction j with
    | zero =>
      have h := (top 0 (by omega)).2.2
      change (H 0 0 : ℤ) = _ at h
      dsimp [s]
      omega
    | succ j ih => exact (top j (by omega)).2.1.symm.trans (ih (by omega))
  have topH (j : ℕ) (hj : j < N) : H 0 j = s := by
    rw [(top j hj).2.2, topV j hj.le, neg_neg]
  have left (i : ℕ) (hi : 0 < i) (hi' : i < N) :
      H i 0 = H (i + 1) 0 ∧ V i 0 = V i 1 ∧ H i 0 = V i 0 :=
    (cell i 0 hi' (by omega)).2.1 ((hd i 0 (by omega) (by omega)).1 (by simp [diagonal, hi.ne']))
  have leftH (i : ℕ) (hi : 0 < i) (hi' : i ≤ N) : H i 0 = s := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases he : i = 0
      · subst i
        exact (top 0 (by omega)).1.symm.trans (topH 0 (by omega))
      · exact (left i (by omega) (by omega)).1.symm.trans (ih (by omega) (by omega))
  let B := N - 1
  have hB : B + 1 = N := by dsimp [B]; omega
  have hBp : 0 < B := by dsimp [B]; omega
  have bot (j : ℕ) (hj : 0 < j) (hj' : j < N) :
      H B j = H N j ∧ V B j = V B (j + 1) ∧ H B j = -V B j := by
    have ht := (cell B j (by omega) hj').2.2 ((hd B j (by omega) (by omega)).2 (by
      have hb : B + 2 = N + 1 := by omega
      simp [diagonal, hb, hBp.ne', hj.ne']))
    change H B j = H (B + 1) j ∧ V B j = V B (j + 1) ∧ H B j = -V B j at ht
    rwa [hB] at ht
  have botV (j : ℕ) (hj : 0 < j) (hj' : j ≤ N) : V B j = s := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases he : j = 0
      · subst j
        have hb := left B hBp (by omega)
        exact hb.2.1.symm.trans (hb.2.2.symm.trans (leftH B hBp (by omega)))
      · exact (bot j (by omega) (by omega)).2.1.symm.trans (ih (by omega) (by omega))
  have rows (i k : ℕ) (hi : i < N) (hk : k ≤ N) :
      (∑ j ∈ Finset.range k, H i j) + V i k =
        V i 0 + (∑ j ∈ Finset.range k, H (i + 1) j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := curl i k hi (by omega)
      have h' := ih (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      omega
  have rect (i : ℕ) (hi : i ≤ N) :
      (∑ j ∈ Finset.range N, H 0 j) + (∑ k ∈ Finset.range i, V k N) =
        (∑ k ∈ Finset.range i, V k 0) + (∑ j ∈ Finset.range N, H i j) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := rows i N (by omega) le_rfl
      have h' := ih (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      omega
  have zeros (j : ℕ) (hj : j ∈ Finset.range N) : V j 0 + H N j = 0 := by
    have hj' := Finset.mem_range.mp hj
    by_cases he : j = 0
    · subst j
      rw [topV 0 (by omega), leftH N (by omega) le_rfl]
      omega
    · have h1 := (left j (by omega) hj').2.2.symm.trans (leftH j (by omega) hj'.le)
      have ht := bot j (by omega) hj'
      have h2 := ht.1.symm.trans (ht.2.2.trans (congrArg Neg.neg (botV j (by omega) hj'.le)))
      rw [h1, h2]
      omega
  have z : ∑ j ∈ Finset.range N, (H 0 j + V j N) = 0 := by
    rw [Finset.sum_add_distrib, rect N le_rfl, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero zeros
  have hlast : B ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hvB := botV N (by omega) le_rfl
  rcases up_sign (c 0 0) (c 0 (0 + 1)) with hp | hp
  · change s = 1 at hp
    have hn (j : ℕ) (hj : j ∈ Finset.range N) : 0 ≤ H 0 j + V j N := by
      rw [topH j (Finset.mem_range.mp hj), hp]
      rcases up_sign (c j N) (c (j + 1) N) with h | h <;> change V j N = _ at h <;> omega
    have hb := (Finset.sum_eq_zero_iff_of_nonneg hn).mp z B hlast
    rw [topH B (Finset.mem_range.mp hlast), hvB, hp] at hb
    contradiction
  · change s = -1 at hp
    have hn (j : ℕ) (hj : j ∈ Finset.range N) : 0 ≤ -(H 0 j + V j N) := by
      rw [topH j (Finset.mem_range.mp hj), hp]
      rcases up_sign (c j N) (c (j + 1) N) with h | h <;> change V j N = _ at h <;> omega
    have hz : ∑ j ∈ Finset.range N, -(H 0 j + V j N) = 0 := by
      rw [Finset.sum_neg_distrib, z, neg_zero]
    have hb := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz B hlast
    rw [topH B (Finset.mem_range.mp hlast), hvB, hp] at hb
    contradiction

def color (x : ℤ) : Fin 3 := ⟨(x % 3).toNat, by omega⟩

lemma separated {x y : ℤ} (h : x % 3 ≠ y % 3) : color x ≠ color y := by
  intro he
  have h' : (x % 3).toNat = (y % 3).toNat := congrArg Fin.val he
  omega

lemma separated_near {x y : ℤ} (h : x - y = 1 ∨ x - y = -1 ∨ x - y = 2 ∨ x - y = -2) :
    color x ≠ color y := by
  apply separated
  intro hz
  rcases h with h | h | h | h <;> omega

def topHeight (N b i j : ℕ) : ℤ :=
  let q : ℤ := if b + 1 = N then b else (b : ℤ) + 1
  if i = 0 then (j : ℤ) - 2 * max ((j : ℤ) - b) 0
  else (i : ℤ) + j - 2 - 2 * max ((j : ℤ) - max 1 (q + 1 - i)) 0

def leftHeight (a i j : ℕ) : ℤ :=
  (i : ℤ) + j - 2 * min (i : ℤ) 1 - 2 * max 0 ((i : ℤ) - a - 1) -
    2 * (if 0 < j ∧ a < i then 1 else 0)

def bottomHeight (N b i j : ℕ) : ℤ :=
  let w : ℤ := if i = N then b else min ((i : ℤ) - 1) ((b : ℤ) - 1)
  if i = 0 then j else (i : ℤ) + j - 2 - 2 * min (max ((j : ℤ) - 1) 0) w

lemma cut_main {n a b i j : ℕ} (h : deleted n a b i j = 1) :
    (i ≠ a ∨ j ≠ b) ∧ i ≠ 0 ∧ j = 0 := by
  unfold deleted diagonal at h
  split_ifs at h <;> omega

lemma cut_anti {n a b i j : ℕ} (h : deleted n a b i j = 2) :
    (i ≠ a ∨ j ≠ b) ∧ (i = 0 ∨ (j ≠ 0 ∧ i + 2 = n)) := by
  unfold deleted diagonal at h
  split_ifs at h <;> omega

set_option maxHeartbeats 5000000 in
lemma top_colors (N b : ℕ) (hN : 2 ≤ N) (hb : b < N) :
    OK (N + 1) (deleted (N + 1) 0 b) (fun i j => color (topHeight N b i j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj
    apply separated_near
    simp only [topHeight, max_def, Nat.cast_add, Nat.cast_one]
    split_ifs <;> (first | exact False.elim (by assumption) | omega)
  · intro i j hi hj
    apply separated_near
    simp only [topHeight, max_def, Nat.cast_add, Nat.cast_one]
    split_ifs <;> (first | exact False.elim (by assumption) | omega)
  · intro i j hi hj
    constructor
    · intro hd
      obtain ⟨_, hip, hjp⟩ := cut_main hd
      subst j
      apply separated_near
      simp only [topHeight, max_def, Nat.cast_add, Nat.cast_one]
      split_ifs <;> (first | exact False.elim (by assumption) | omega)
    · intro hd
      obtain ⟨hn, ht | ⟨hjz, hbot⟩⟩ := cut_anti hd
      · subst i
        apply separated_near
        simp only [topHeight, max_def, Nat.cast_add, Nat.cast_one]
        split_ifs <;> (first | exact False.elim (by assumption) | omega)
      · apply separated_near
        simp only [topHeight, max_def, Nat.cast_add, Nat.cast_one]
        split_ifs <;> (first | exact False.elim (by assumption) | omega)

set_option maxHeartbeats 5000000 in
lemma left_colors (N a : ℕ) (hN : 2 ≤ N) (ha : 0 < a) (ha' : a < N) :
    OK (N + 1) (deleted (N + 1) a 0) (fun i j => color (leftHeight a i j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj
    apply separated_near
    simp only [leftHeight, max_def, min_def, Nat.cast_add, Nat.cast_one]
    split_ifs <;> omega
  · intro i j hi hj
    apply separated_near
    simp only [leftHeight, max_def, min_def, Nat.cast_add, Nat.cast_one]
    split_ifs <;> omega
  · intro i j hi hj
    constructor
    · intro hd
      obtain ⟨hn, hi', hj'⟩ := cut_main hd
      subst j
      apply separated_near
      simp only [leftHeight, max_def, min_def, Nat.cast_add, Nat.cast_one]
      split_ifs <;> omega
    · intro hd
      obtain ⟨_, ht | ⟨hjz, hbot⟩⟩ := cut_anti hd
      · subst i
        apply separated_near
        simp only [leftHeight, max_def, min_def, Nat.cast_add, Nat.cast_one]
        split_ifs <;> omega
      · apply separated_near
        simp only [leftHeight, max_def, min_def, Nat.cast_add, Nat.cast_one]
        split_ifs <;> omega

set_option maxHeartbeats 5000000 in
lemma bottom_colors (N a b : ℕ) (hN : 2 ≤ N) (ha : a + 1 = N) (hb : 0 < b) (hb' : b < N) :
    OK (N + 1) (deleted (N + 1) a b) (fun i j => color (bottomHeight N b i j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj
    apply separated_near
    simp only [bottomHeight, max_def, min_def, Nat.cast_add, Nat.cast_one]
    split_ifs <;> (first | exact False.elim (by assumption) | omega)
  · intro i j hi hj
    apply separated_near
    simp only [bottomHeight, max_def, min_def, Nat.cast_add, Nat.cast_one]
    split_ifs <;> (first | exact False.elim (by assumption) | omega)
  · intro i j hi hj
    constructor
    · intro hd
      obtain ⟨_, hi', hj'⟩ := cut_main hd
      subst j
      apply separated_near
      simp only [bottomHeight, max_def, min_def, Nat.cast_add, Nat.cast_one]
      split_ifs <;> (first | exact False.elim (by assumption) | omega)
    · intro hd
      obtain ⟨hn, ht | ⟨hjz, hbot⟩⟩ := cut_anti hd
      · subst i
        apply separated_near
        simp only [bottomHeight, max_def, min_def, Nat.cast_add, Nat.cast_one]
        split_ifs <;> (first | exact False.elim (by assumption) | omega)
      · apply separated_near
        simp only [bottomHeight, max_def, min_def, Nat.cast_add, Nat.cast_one]
        split_ifs <;> (first | exact False.elim (by assumption) | omega)

lemma deletion_colored (N a b : ℕ) (hN : 2 ≤ N) (ha : a < N) (hb : b < N)
    (hd : diagonal (N + 1) a b ≠ 0) : ∃ c, OK (N + 1) (deleted (N + 1) a b) c := by
  by_cases h₁ : a = 0
  · subst a
    exact ⟨_, top_colors N b hN hb⟩
  by_cases h₂ : b = 0
  · subst b
    exact ⟨_, left_colors N a hN (by omega) ha⟩
  have h₃ : a + 2 = N + 1 := by simpa [diagonal, h₁, h₂] using hd
  exact ⟨_, bottom_colors N a b hN (by omega) (by omega) hb⟩

end PEqualNP.Outside.L_lib_30710_aux

theorem PEqualNP.Outside.L_lib_30710 :
    ¬ (∃ n : ℕ, 3 ≤ n ∧
  (let d : ℕ → ℕ → ℕ := fun i j => if i = 0 then 2 else if j = 0 then 1 else if i + 2 = n then 2 else 0
   let ok : (ℕ → ℕ → ℕ) → (ℕ → ℕ → Fin 3) → Prop := fun e col =>
     (∀ i j : ℕ, i < n → j + 1 < n → col i j ≠ col i (j + 1)) ∧
     (∀ i j : ℕ, i + 1 < n → j < n → col i j ≠ col (i + 1) j) ∧
     (∀ i j : ℕ, i + 1 < n → j + 1 < n →
       (e i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧
       (e i j = 2 → col i (j + 1) ≠ col (i + 1) j))
   (∃ col : ℕ → ℕ → Fin 3, ok d col) ∨
   (∃ a b : ℕ, a + 1 < n ∧ b + 1 < n ∧ d a b ≠ 0 ∧
     ¬ ∃ col : ℕ → ℕ → Fin 3, ok (fun i j => if i = a ∧ j = b then 0 else d i j) col))) := by
  rintro ⟨n, hn, h⟩
  let N := n - 1
  have he : n = N + 1 := by dsimp [N]; omega
  have hN : 2 ≤ N := by dsimp [N]; omega
  rw [he] at h
  rcases h with h | ⟨a, b, ha, hb, hd, hbad⟩
  · exact L_lib_30710_aux.uncolorable N hN h
  · exact hbad (L_lib_30710_aux.deletion_colored N a b hN (by omega) (by omega) hd)
