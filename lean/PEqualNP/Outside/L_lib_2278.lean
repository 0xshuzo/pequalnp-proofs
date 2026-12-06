import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2278

def step (u v : Fin 3) : Int :=
  if (u.val + 1) % 3 = v.val then 1 else -1

def sign (seed : Bool) (i : Nat) : Int :=
  if i < 18 ∨ (seed = true ∧ 28 ≤ i ∧ i < 31) then 1 else -1

def mesh (k x y : Nat) : Prop :=
  x % (4 * k) ≤ k ∨ y % (4 * k) ≤ k

def color (z : Int) : Fin 3 :=
  ⟨(z % 3).toNat, by
    have h0 : 0 ≤ z % 3 := Int.emod_nonneg z (by omega)
    have h3 : z % 3 < 3 := Int.emod_lt_of_pos z (by omega)
    omega⟩

lemma step_color (u v s : Int) (hs : s = 1 ∨ s = -1) (h : (v - u - s) % 3 = 0) :
    color u ≠ color v ∧ step (color u) (color v) = s := by
  have hu0 : 0 ≤ u % 3 := Int.emod_nonneg u (by omega)
  have hu3 : u % 3 < 3 := Int.emod_lt_of_pos u (by omega)
  have hv0 : 0 ≤ v % 3 := Int.emod_nonneg v (by omega)
  have hv3 : v % 3 < 3 := Int.emod_lt_of_pos v (by omega)
  have hmod : (v % 3 - u % 3 - s) % 3 = 0 := by omega
  constructor
  · intro heq
    have hval : (color u).val = (color v).val := congrArg Fin.val heq
    simp only [color] at hval
    omega
  · simp only [step, color]
    split_ifs with hc <;> omega

lemma step_ne_values (u v : Fin 3) (h : u ≠ v) :
    (step u v = 1 ∨ step u v = -1) ∧ ((v.val : Int) - (u.val : Int) - step u v) % 3 = 0 := by
  have hu : u.val < 3 := u.isLt
  have hv : v.val < 3 := v.isLt
  have hne : u.val ≠ v.val := fun hval => h (Fin.ext hval)
  simp only [step]
  split_ifs with hc
  · exact ⟨Or.inl rfl, by omega⟩
  · exact ⟨Or.inr rfl, by omega⟩

lemma step_symm (u v : Fin 3) (h : u ≠ v) : step v u = -step u v := by
  have hu : u.val < 3 := u.isLt
  have hv : v.val < 3 := v.isLt
  have hne : u.val ≠ v.val := fun hval => h (Fin.ext hval)
  simp only [step]
  split_ifs <;> omega

lemma step_abs_le (u v : Fin 3) : -1 ≤ step u v ∧ step u v ≤ 1 := by
  simp only [step]
  split_ifs <;> omega

def hedge (f : Nat → Nat → Fin 3) (x₀ x₁ y : Nat) : Int :=
  ∑ i ∈ Finset.range (x₁ - x₀), step (f (x₀ + i) y) (f (x₀ + i + 1) y)

def vedge (f : Nat → Nat → Fin 3) (x y₀ y₁ : Nat) : Int :=
  ∑ i ∈ Finset.range (y₁ - y₀), step (f x (y₀ + i)) (f x (y₀ + i + 1))

def circ (f : Nat → Nat → Fin 3) (x₀ x₁ y₀ y₁ : Nat) : Int :=
  hedge f x₀ x₁ y₀ + vedge f x₁ y₀ y₁ - hedge f x₀ x₁ y₁ - vedge f x₀ y₀ y₁

lemma hedge_abs_le (f : Nat → Nat → Fin 3) {x₀ x₁ : Nat} (_ : x₀ ≤ x₁) (y : Nat) :
    -((x₁ - x₀ : Nat) : Int) ≤ hedge f x₀ x₁ y ∧ hedge f x₀ x₁ y ≤ ((x₁ - x₀ : Nat) : Int) := by
  simp only [hedge]
  have hle : ∀ n : Nat, -(n : Int) ≤ ∑ i ∈ Finset.range n, step (f (x₀ + i) y) (f (x₀ + i + 1) y) ∧
      ∑ i ∈ Finset.range n, step (f (x₀ + i) y) (f (x₀ + i + 1) y) ≤ (n : Int) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hs := step_abs_le (f (x₀ + n) y) (f (x₀ + n + 1) y)
      omega
  exact hle (x₁ - x₀)

lemma vedge_abs_le (f : Nat → Nat → Fin 3) (x : Nat) {y₀ y₁ : Nat} (_ : y₀ ≤ y₁) :
    -((y₁ - y₀ : Nat) : Int) ≤ vedge f x y₀ y₁ ∧ vedge f x y₀ y₁ ≤ ((y₁ - y₀ : Nat) : Int) := by
  simp only [vedge]
  have hle : ∀ n : Nat, -(n : Int) ≤ ∑ i ∈ Finset.range n, step (f x (y₀ + i)) (f x (y₀ + i + 1)) ∧
      ∑ i ∈ Finset.range n, step (f x (y₀ + i)) (f x (y₀ + i + 1)) ≤ (n : Int) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hs := step_abs_le (f x (y₀ + n)) (f x (y₀ + n + 1))
      omega
  exact hle (y₁ - y₀)

lemma hedge_split (f : Nat → Nat → Fin 3) (x₀ x₁ x₂ : Nat) (h1 : x₀ ≤ x₁) (h2 : x₁ ≤ x₂) (y : Nat) :
    hedge f x₀ x₂ y = hedge f x₀ x₁ y + hedge f x₁ x₂ y := by
  simp only [hedge]
  have hlen : x₂ - x₀ = (x₁ - x₀) + (x₂ - x₁) := by omega
  rw [hlen, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have ha : x₀ + (x₁ - x₀ + i) = x₁ + i := by omega
  rw [ha]

lemma vedge_split (f : Nat → Nat → Fin 3) (x y₀ y₁ y₂ : Nat) (h1 : y₀ ≤ y₁) (h2 : y₁ ≤ y₂) :
    vedge f x y₀ y₂ = vedge f x y₀ y₁ + vedge f x y₁ y₂ := by
  simp only [vedge]
  have hlen : y₂ - y₀ = (y₁ - y₀) + (y₂ - y₁) := by omega
  rw [hlen, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have ha : y₀ + (y₁ - y₀ + i) = y₁ + i := by omega
  rw [ha]

lemma circ_split_x (f : Nat → Nat → Fin 3) (x₀ x₁ x₂ : Nat) (h1 : x₀ ≤ x₁) (h2 : x₁ ≤ x₂)
    (y₀ y₁ : Nat) :
    circ f x₀ x₂ y₀ y₁ = circ f x₀ x₁ y₀ y₁ + circ f x₁ x₂ y₀ y₁ := by
  simp only [circ]
  rw [hedge_split f x₀ x₁ x₂ h1 h2 y₀, hedge_split f x₀ x₁ x₂ h1 h2 y₁]
  ring

lemma circ_split_y (f : Nat → Nat → Fin 3) (x₀ x₁ y₀ y₁ y₂ : Nat)
    (h1 : y₀ ≤ y₁) (h2 : y₁ ≤ y₂) :
    circ f x₀ x₁ y₀ y₂ = circ f x₀ x₁ y₀ y₁ + circ f x₀ x₁ y₁ y₂ := by
  simp only [circ]
  rw [vedge_split f x₁ y₀ y₁ y₂ h1 h2, vedge_split f x₀ y₀ y₁ y₂ h1 h2]
  ring

lemma unit_square_curl (f : Nat → Nat → Fin 3) (x y : Nat)
    (h1 : f x y ≠ f (x + 1) y)
    (h2 : f (x + 1) y ≠ f (x + 1) (y + 1))
    (h3 : f x (y + 1) ≠ f (x + 1) (y + 1))
    (h4 : f x y ≠ f x (y + 1)) :
    circ f x (x + 1) y (y + 1) = 0 := by
  have s1 := step_ne_values _ _ h1
  have s2 := step_ne_values _ _ h2
  have s3 := step_ne_values _ _ h3
  have s4 := step_ne_values _ _ h4
  have hc : circ f x (x + 1) y (y + 1) =
      step (f x y) (f (x + 1) y) + step (f (x + 1) y) (f (x + 1) (y + 1)) -
      step (f x (y + 1)) (f (x + 1) (y + 1)) - step (f x y) (f x (y + 1)) := by
    simp only [circ, hedge, vedge]
    simp
  rw [hc]
  omega

lemma rect_curl (f : Nat → Nat → Fin 3) (k : Nat)
    (hproper : ∀ x ≤ 9 * k, ∀ y ≤ 9 * k, mesh k x y →
      (x < 9 * k → mesh k (x + 1) y → f x y ≠ f (x + 1) y) ∧
      (y < 9 * k → mesh k x (y + 1) → f x y ≠ f x (y + 1)))
    {x₀ x₁ y₀ y₁ : Nat} (hx01 : x₀ ≤ x₁) (hx1 : x₁ ≤ 9 * k)
    (hy01 : y₀ ≤ y₁) (hy1 : y₁ ≤ 9 * k)
    (hmesh : ∀ x y, x₀ ≤ x → x ≤ x₁ → y₀ ≤ y → y ≤ y₁ → mesh k x y) :
    circ f x₀ x₁ y₀ y₁ = 0 := by
  have hcol : ∀ x, x₀ ≤ x → x < x₁ → circ f x (x + 1) y₀ y₁ = 0 := by
    intro x hax hxb
    have hrow : ∀ m, y₀ + m ≤ y₁ → circ f x (x + 1) y₀ (y₀ + m) = 0 := by
      intro m hm
      induction m with
      | zero => simp [circ, hedge, vedge]
      | succ m ih =>
        have hstep : y₀ + (m + 1) = y₀ + m + 1 := by omega
        rw [hstep, circ_split_y f x (x + 1) y₀ (y₀ + m) (y₀ + m + 1) (by omega) (by omega)]
        rw [ih (by omega)]
        have hsq : circ f x (x + 1) (y₀ + m) (y₀ + m + 1) = 0 := by
          apply unit_square_curl
          · exact (hproper x (by omega) (y₀ + m) (by omega) (hmesh x (y₀ + m) (by omega) (by omega) (by omega) (by omega))).1
              (by omega) (hmesh (x + 1) (y₀ + m) (by omega) (by omega) (by omega) (by omega))
          · exact (hproper (x + 1) (by omega) (y₀ + m) (by omega) (hmesh (x + 1) (y₀ + m) (by omega) (by omega) (by omega) (by omega))).2
              (by omega) (hmesh (x + 1) (y₀ + m + 1) (by omega) (by omega) (by omega) (by omega))
          · exact (hproper x (by omega) (y₀ + m + 1) (by omega) (hmesh x (y₀ + m + 1) (by omega) (by omega) (by omega) (by omega))).1
              (by omega) (hmesh (x + 1) (y₀ + m + 1) (by omega) (by omega) (by omega) (by omega))
          · exact (hproper x (by omega) (y₀ + m) (by omega) (hmesh x (y₀ + m) (by omega) (by omega) (by omega) (by omega))).2
              (by omega) (hmesh x (y₀ + m + 1) (by omega) (by omega) (by omega) (by omega))
        omega
    have heq : y₁ = y₀ + (y₁ - y₀) := by omega
    rw [heq]
    exact hrow (y₁ - y₀) (by omega)
  have hfull : ∀ n, x₀ + n ≤ x₁ → circ f x₀ (x₀ + n) y₀ y₁ = 0 := by
    intro n hn
    induction n with
    | zero => simp [circ, hedge, vedge]
    | succ n ih =>
      have hstep : x₀ + (n + 1) = x₀ + n + 1 := by omega
      rw [hstep, circ_split_x f x₀ (x₀ + n) (x₀ + n + 1) (by omega) (by omega) y₀ y₁]
      rw [ih (by omega), hcol (x₀ + n) (by omega) (by omega)]
      simp
  have heq : x₁ = x₀ + (x₁ - x₀) := by omega
  rw [heq]
  exact hfull (x₁ - x₀) (by omega)

lemma strip_mod_le {k x : Nat} (hk : 0 < k)
    (hx : x ≤ k ∨ (4 * k ≤ x ∧ x ≤ 5 * k) ∨ (8 * k ≤ x ∧ x ≤ 9 * k)) :
    x % (4 * k) ≤ k := by
  rcases hx with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Nat.le_trans (Nat.mod_le x (4 * k)) h
  · have : x = 4 * k + (x - 4 * k) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · have : x = 8 * k + (x - 8 * k) := by omega
    have h8 : 8 * k = 4 * k * 2 := by omega
    rw [this, h8, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega

lemma mesh_of_strips {k x y : Nat} (hk : 0 < k)
    (h : (x ≤ k ∨ (4 * k ≤ x ∧ x ≤ 5 * k) ∨ (8 * k ≤ x ∧ x ≤ 9 * k)) ∨
         (y ≤ k ∨ (4 * k ≤ y ∧ y ≤ 5 * k) ∨ (8 * k ≤ y ∧ y ≤ 9 * k))) :
    mesh k x y := by
  rcases h with hx | hy
  · exact Or.inl (strip_mod_le hk hx)
  · exact Or.inr (strip_mod_le hk hy)

lemma hedge_sum_const (f : Nat → Nat → Fin 3) (y : Nat) (D : Nat) (c : Int)
    (h : ∀ i < D, step (f i y) (f (i + 1) y) = c)
    {a b : Nat} (_ : a ≤ b) (hb : b ≤ D) :
    hedge f a b y = ((b - a : Nat) : Int) * c := by
  simp only [hedge]
  have heq : ∑ i ∈ Finset.range (b - a), step (f (a + i) y) (f (a + i + 1) y) =
      ∑ _i ∈ Finset.range (b - a), c := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    exact h (a + i) (by omega)
  rw [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma vedge_sum_const (f : Nat → Nat → Fin 3) (x : Nat) (D : Nat) (c : Int)
    (h : ∀ i < D, step (f x i) (f x (i + 1)) = c)
    {a b : Nat} (_ : a ≤ b) (hb : b ≤ D) :
    vedge f x a b = ((b - a : Nat) : Int) * c := by
  simp only [vedge]
  have heq : ∑ i ∈ Finset.range (b - a), step (f x (a + i)) (f x (a + i + 1)) =
      ∑ _i ∈ Finset.range (b - a), c := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    exact h (a + i) (by omega)
  rw [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma vedge_sum_const_sub (f : Nat → Nat → Fin 3) (x lo hi : Nat) (c : Int)
    (h : ∀ j, lo ≤ j → j < hi → step (f x j) (f x (j + 1)) = c)
    {a b : Nat} (ha : lo ≤ a) (_ : a ≤ b) (hb : b ≤ hi) :
    vedge f x a b = ((b - a : Nat) : Int) * c := by
  simp only [vedge]
  have heq : ∑ i ∈ Finset.range (b - a), step (f x (a + i)) (f x (a + i + 1)) =
      ∑ _i ∈ Finset.range (b - a), c := by
    apply Finset.sum_congr rfl
    intro i hi_mem
    rw [Finset.mem_range] at hi_mem
    exact h (a + i) (by omega) (by omega)
  rw [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma outer_edges_props (f : Nat → Nat → Fin 3) (seed : Bool) (k : Nat) (hk : 0 < k)
    (hproper : ∀ x ≤ 9 * k, ∀ y ≤ 9 * k, mesh k x y →
      (x < 9 * k → mesh k (x + 1) y → f x y ≠ f (x + 1) y) ∧
      (y < 9 * k → mesh k x (y + 1) → f x y ≠ f x (y + 1)))
    (hbdy : ∀ i < 9 * k,
      step (f i 0) (f (i + 1) 0) = sign seed (i / k) ∧
      step (f (9 * k) i) (f (9 * k) (i + 1)) = sign seed (9 + i / k) ∧
      step (f (9 * k - i) (9 * k)) (f (9 * k - (i + 1)) (9 * k)) = sign seed (18 + i / k) ∧
      step (f 0 (9 * k - i)) (f 0 (9 * k - (i + 1))) = sign seed (27 + i / k)) :
    (∀ i < 9 * k, step (f i 0) (f (i + 1) 0) = 1) ∧
    (∀ i < 9 * k, step (f (9 * k) i) (f (9 * k) (i + 1)) = 1) ∧
    (∀ j < 9 * k, step (f j (9 * k)) (f (j + 1) (9 * k)) = 1) ∧
    (∀ j < 5 * k, step (f 0 j) (f 0 (j + 1)) = 1) ∧
    (∀ j, 5 * k ≤ j → j < 8 * k → step (f 0 j) (f 0 (j + 1)) = if seed = true then -1 else 1) ∧
    (∀ j, 8 * k ≤ j → j < 9 * k → step (f 0 j) (f 0 (j + 1)) = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hq : i / k < 9 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
    have hs := (hbdy i hi).1
    simp only [sign] at hs
    split_ifs at hs with hc
    · exact hs
    · omega
  · intro i hi
    have hq : i / k < 9 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
    have hs := (hbdy i hi).2.1
    simp only [sign] at hs
    split_ifs at hs with hc
    · exact hs
    · omega
  · intro j hj
    let i := 9 * k - 1 - j
    have hi : i < 9 * k := by omega
    have hq : i / k < 9 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
    have hnot : ∀ q : Nat, q < 9 → ¬(18 + q < 18 ∨ (seed = true ∧ 28 ≤ 18 + q ∧ 18 + q < 31)) :=
      fun q hq' => by omega
    have hs := (hbdy i hi).2.2.1
    have hidx1 : 9 * k - i = j + 1 := by omega
    have hidx2 : 9 * k - (i + 1) = j := by omega
    rw [hidx1, hidx2] at hs
    simp only [sign] at hs
    rw [if_neg (hnot (i / k) hq)] at hs
    have hne : f j (9 * k) ≠ f (j + 1) (9 * k) :=
      (hproper j (by omega) (9 * k) (le_refl _) (mesh_of_strips hk (Or.inr (Or.inr (Or.inr ⟨by omega, le_refl _⟩))))).1
        (by omega) (mesh_of_strips hk (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
    rw [step_symm (f j (9 * k)) (f (j + 1) (9 * k)) hne] at hs
    omega
  · intro j hj
    let i := 9 * k - 1 - j
    have hi : i < 9 * k := by omega
    have hq : 4 ≤ i / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
    have hs := (hbdy i hi).2.2.2
    have hidx1 : 9 * k - i = j + 1 := by omega
    have hidx2 : 9 * k - (i + 1) = j := by omega
    rw [hidx1, hidx2] at hs
    simp only [sign] at hs
    split_ifs at hs with hc
    · omega
    · have hne : f 0 j ≠ f 0 (j + 1) :=
        (hproper 0 (by omega) j (by omega) (mesh_of_strips hk (Or.inl (Or.inl (by omega))))).2
          (by omega) (mesh_of_strips hk (Or.inl (Or.inl (by omega))))
      rw [step_symm (f 0 j) (f 0 (j + 1)) hne] at hs
      omega
  · intro j hj1 hj2
    let i := 9 * k - 1 - j
    have hi : i < 9 * k := by omega
    have hq1 : 1 ≤ i / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
    have hq2 : i / k < 4 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
    have hs := (hbdy i hi).2.2.2
    have hidx1 : 9 * k - i = j + 1 := by omega
    have hidx2 : 9 * k - (i + 1) = j := by omega
    rw [hidx1, hidx2] at hs
    have hne : f 0 j ≠ f 0 (j + 1) :=
      (hproper 0 (by omega) j (by omega) (mesh_of_strips hk (Or.inl (Or.inl (by omega))))).2
        (by omega) (mesh_of_strips hk (Or.inl (Or.inl (by omega))))
    rw [step_symm (f 0 j) (f 0 (j + 1)) hne] at hs
    simp only [sign] at hs
    cases seed <;> split_ifs at hs <;> simp_all <;> omega
  · intro j hj1 hj2
    let i := 9 * k - 1 - j
    have hi : i < 9 * k := by omega
    have hq : i / k < 1 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
    have hnot : ∀ q : Nat, q < 1 → ¬(27 + q < 18 ∨ (seed = true ∧ 28 ≤ 27 + q ∧ 27 + q < 31)) :=
      fun q hq' => by omega
    have hs := (hbdy i hi).2.2.2
    have hidx1 : 9 * k - i = j + 1 := by omega
    have hidx2 : 9 * k - (i + 1) = j := by omega
    rw [hidx1, hidx2] at hs
    simp only [sign] at hs
    rw [if_neg (hnot (i / k) hq)] at hs
    have hne : f 0 j ≠ f 0 (j + 1) :=
      (hproper 0 (by omega) j (by omega) (mesh_of_strips hk (Or.inl (Or.inl (by omega))))).2
        (by omega) (mesh_of_strips hk (Or.inl (Or.inl (by omega))))
    rw [step_symm (f 0 j) (f 0 (j + 1)) hne] at hs
    omega

lemma holes_from_circ (f : Nat → Nat → Fin 3) (k : Nat) (w : Fin 2 × Fin 2 → Int)
    (hholes : ∀ q : Fin 2 × Fin 2,
      let x := q.1.val * (4 * k) + k
      let y := q.2.val * (4 * k) + k
      (∑ i ∈ Finset.range (3 * k),
        (step (f (x + i) y) (f (x + i + 1) y) + step (f (x + 3 * k) (y + i)) (f (x + 3 * k) (y + i + 1)) -
         step (f (x + i) (y + 3 * k)) (f (x + i + 1) (y + 3 * k)) - step (f x (y + i)) (f x (y + i + 1)))) = 6 * w q) :
    circ f k (4 * k) k (4 * k) = 6 * w (0, 0) ∧
    circ f (5 * k) (8 * k) k (4 * k) = 6 * w (1, 0) ∧
    circ f k (4 * k) (5 * k) (8 * k) = 6 * w (0, 1) ∧
    circ f (5 * k) (8 * k) (5 * k) (8 * k) = 6 * w (1, 1) := by
  have hconv : ∀ x y,
      (∑ i ∈ Finset.range (3 * k),
        (step (f (x + i) y) (f (x + i + 1) y) + step (f (x + 3 * k) (y + i)) (f (x + 3 * k) (y + i + 1)) -
         step (f (x + i) (y + 3 * k)) (f (x + i + 1) (y + 3 * k)) - step (f x (y + i)) (f x (y + i + 1)))) =
      circ f x (x + 3 * k) y (y + 3 * k) := by
    intro x y
    simp only [circ, hedge, vedge]
    have hx : x + 3 * k - x = 3 * k := by omega
    have hy : y + 3 * k - y = 3 * k := by omega
    rw [hx, hy]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 := hholes (0, 0)
    dsimp at h0
    rw [hconv] at h0
    have ha : 0 * (4 * k) + k = k := by omega
    have hb : k + 3 * k = 4 * k := by omega
    rw [ha, hb] at h0
    exact h0
  · have h0 := hholes (1, 0)
    dsimp at h0
    rw [hconv] at h0
    have ha : 1 * (4 * k) + k = 5 * k := by omega
    have hb : 0 * (4 * k) + k = k := by omega
    have hc : 5 * k + 3 * k = 8 * k := by omega
    have hd : k + 3 * k = 4 * k := by omega
    rw [ha, hb, hc, hd] at h0
    exact h0
  · have h0 := hholes (0, 1)
    dsimp at h0
    rw [hconv] at h0
    have ha : 0 * (4 * k) + k = k := by omega
    have hb : 1 * (4 * k) + k = 5 * k := by omega
    have hc : k + 3 * k = 4 * k := by omega
    have hd : 5 * k + 3 * k = 8 * k := by omega
    rw [ha, hb, hc, hd] at h0
    exact h0
  · have h0 := hholes (1, 1)
    dsimp at h0
    rw [hconv] at h0
    have ha : 1 * (4 * k) + k = 5 * k := by omega
    have hb : 5 * k + 3 * k = 8 * k := by omega
    rw [ha, hb] at h0
    exact h0

lemma circ_total_split (f : Nat → Nat → Fin 3) (k : Nat) (hk : 0 < k)
    (hproper : ∀ x ≤ 9 * k, ∀ y ≤ 9 * k, mesh k x y →
      (x < 9 * k → mesh k (x + 1) y → f x y ≠ f (x + 1) y) ∧
      (y < 9 * k → mesh k x (y + 1) → f x y ≠ f x (y + 1))) :
    circ f 0 (9 * k) 0 (9 * k) =
      circ f k (4 * k) k (4 * k) + circ f (5 * k) (8 * k) k (4 * k) +
      circ f k (4 * k) (5 * k) (8 * k) + circ f (5 * k) (8 * k) (5 * k) (8 * k) ∧
    circ f 0 (4 * k) (5 * k) (9 * k) = circ f k (4 * k) (5 * k) (8 * k) ∧
    circ f 0 (9 * k) (5 * k) (9 * k) =
      circ f k (4 * k) (5 * k) (8 * k) + circ f (5 * k) (8 * k) (5 * k) (8 * k) ∧
    circ f (5 * k) (9 * k) 0 (9 * k) =
      circ f (5 * k) (8 * k) k (4 * k) + circ f (5 * k) (8 * k) (5 * k) (8 * k) ∧
    circ f (5 * k) (9 * k) 0 (4 * k) = circ f (5 * k) (8 * k) k (4 * k) ∧
    circ f (5 * k) (9 * k) (5 * k) (9 * k) = circ f (5 * k) (8 * k) (5 * k) (8 * k) ∧
    circ f 0 (4 * k) 0 (4 * k) = circ f k (4 * k) k (4 * k) := by
  have zr : ∀ x₀ x₁ y₀ y₁, x₀ ≤ x₁ → x₁ ≤ 9 * k → y₀ ≤ y₁ → y₁ ≤ 9 * k →
      (∀ x y, x₀ ≤ x → x ≤ x₁ → y₀ ≤ y → y ≤ y₁ → mesh k x y) →
      circ f x₀ x₁ y₀ y₁ = 0 :=
    fun x₀ x₁ y₀ y₁ hx1 hx2 hy1 hy2 hm => rect_curl f k hproper hx1 hx2 hy1 hy2 hm
  have hz_top_strip : ∀ a b, a ≤ b → b ≤ 9 * k → circ f a b (8 * k) (9 * k) = 0 :=
    fun a b h1 h2 => zr a b (8 * k) (9 * k) h1 h2 (by omega) (by omega)
      fun x y _ _ hy1 hy2 => mesh_of_strips hk (Or.inr (Or.inr (Or.inr ⟨hy1, hy2⟩)))
  have hz_mid_strip : ∀ a b, a ≤ b → b ≤ 9 * k → circ f a b (4 * k) (5 * k) = 0 :=
    fun a b h1 h2 => zr a b (4 * k) (5 * k) h1 h2 (by omega) (by omega)
      fun x y _ _ hy1 hy2 => mesh_of_strips hk (Or.inr (Or.inr (Or.inl ⟨hy1, hy2⟩)))
  have hz_bot_strip : ∀ a b, a ≤ b → b ≤ 9 * k → circ f a b 0 k = 0 :=
    fun a b h1 h2 => zr a b 0 k h1 h2 (by omega) (by omega)
      fun x y _ _ _ hy2 => mesh_of_strips hk (Or.inr (Or.inl hy2))
  have hz_left_strip : ∀ c d, c ≤ d → d ≤ 9 * k → circ f 0 k c d = 0 :=
    fun c d h1 h2 => zr 0 k c d (by omega) (by omega) h1 h2
      fun x y _ hx2 _ _ => mesh_of_strips hk (Or.inl (Or.inl hx2))
  have hz_cen_strip : ∀ c d, c ≤ d → d ≤ 9 * k → circ f (4 * k) (5 * k) c d = 0 :=
    fun c d h1 h2 => zr (4 * k) (5 * k) c d (by omega) (by omega) h1 h2
      fun x y hx1 hx2 _ _ => mesh_of_strips hk (Or.inl (Or.inr (Or.inl ⟨hx1, hx2⟩)))
  have hz_right_strip : ∀ c d, c ≤ d → d ≤ 9 * k → circ f (8 * k) (9 * k) c d = 0 :=
    fun c d h1 h2 => zr (8 * k) (9 * k) c d (by omega) (by omega) h1 h2
      fun x y hx1 hx2 _ _ => mesh_of_strips hk (Or.inl (Or.inr (Or.inr ⟨hx1, hx2⟩)))
  have hq01_left : circ f 0 (4 * k) (5 * k) (9 * k) = circ f k (4 * k) (5 * k) (8 * k) := by
    rw [circ_split_y f 0 (4 * k) (5 * k) (8 * k) (9 * k) (by omega) (by omega)]
    rw [hz_top_strip 0 (4 * k) (by omega) (by omega), add_zero]
    rw [circ_split_x f 0 k (4 * k) (by omega) (by omega) (5 * k) (8 * k)]
    rw [hz_left_strip (5 * k) (8 * k) (by omega) (by omega), zero_add]
  have htop_half : circ f 0 (9 * k) (5 * k) (9 * k) =
      circ f k (4 * k) (5 * k) (8 * k) + circ f (5 * k) (8 * k) (5 * k) (8 * k) := by
    rw [circ_split_x f 0 (4 * k) (9 * k) (by omega) (by omega) (5 * k) (9 * k)]
    rw [circ_split_x f (4 * k) (5 * k) (9 * k) (by omega) (by omega) (5 * k) (9 * k)]
    rw [hz_cen_strip (5 * k) (9 * k) (by omega) (by omega)]
    rw [circ_split_y f (5 * k) (9 * k) (5 * k) (8 * k) (9 * k) (by omega) (by omega)]
    rw [hz_top_strip (5 * k) (9 * k) (by omega) (by omega), add_zero]
    rw [circ_split_x f (5 * k) (8 * k) (9 * k) (by omega) (by omega) (5 * k) (8 * k)]
    rw [hz_right_strip (5 * k) (8 * k) (by omega) (by omega), add_zero]
    rw [hq01_left, zero_add]
  have hq10_bot : circ f (5 * k) (9 * k) 0 (4 * k) = circ f (5 * k) (8 * k) k (4 * k) := by
    rw [circ_split_y f (5 * k) (9 * k) 0 k (4 * k) (by omega) (by omega)]
    rw [hz_bot_strip (5 * k) (9 * k) (by omega) (by omega), zero_add]
    rw [circ_split_x f (5 * k) (8 * k) (9 * k) (by omega) (by omega) k (4 * k)]
    rw [hz_right_strip k (4 * k) (by omega) (by omega), add_zero]
  have hq11_top : circ f (5 * k) (9 * k) (5 * k) (9 * k) = circ f (5 * k) (8 * k) (5 * k) (8 * k) := by
    rw [circ_split_y f (5 * k) (9 * k) (5 * k) (8 * k) (9 * k) (by omega) (by omega)]
    rw [hz_top_strip (5 * k) (9 * k) (by omega) (by omega), add_zero]
    rw [circ_split_x f (5 * k) (8 * k) (9 * k) (by omega) (by omega) (5 * k) (8 * k)]
    rw [hz_right_strip (5 * k) (8 * k) (by omega) (by omega), add_zero]
  have hright_half : circ f (5 * k) (9 * k) 0 (9 * k) =
      circ f (5 * k) (8 * k) k (4 * k) + circ f (5 * k) (8 * k) (5 * k) (8 * k) := by
    rw [circ_split_y f (5 * k) (9 * k) 0 (4 * k) (9 * k) (by omega) (by omega)]
    rw [circ_split_y f (5 * k) (9 * k) (4 * k) (5 * k) (9 * k) (by omega) (by omega)]
    rw [hz_mid_strip (5 * k) (9 * k) (by omega) (by omega), hq10_bot, hq11_top, zero_add]
  have hq00_bot : circ f 0 (4 * k) 0 (4 * k) = circ f k (4 * k) k (4 * k) := by
    rw [circ_split_y f 0 (4 * k) 0 k (4 * k) (by omega) (by omega)]
    rw [hz_bot_strip 0 (4 * k) (by omega) (by omega), zero_add]
    rw [circ_split_x f 0 k (4 * k) (by omega) (by omega) k (4 * k)]
    rw [hz_left_strip k (4 * k) (by omega) (by omega), zero_add]
  have hbot_half : circ f 0 (9 * k) 0 (4 * k) =
      circ f k (4 * k) k (4 * k) + circ f (5 * k) (8 * k) k (4 * k) := by
    rw [circ_split_x f 0 (4 * k) (9 * k) (by omega) (by omega) 0 (4 * k)]
    rw [circ_split_x f (4 * k) (5 * k) (9 * k) (by omega) (by omega) 0 (4 * k)]
    rw [hz_cen_strip 0 (4 * k) (by omega) (by omega), hq00_bot, hq10_bot, zero_add]
  have htot : circ f 0 (9 * k) 0 (9 * k) =
      circ f k (4 * k) k (4 * k) + circ f (5 * k) (8 * k) k (4 * k) +
      circ f k (4 * k) (5 * k) (8 * k) + circ f (5 * k) (8 * k) (5 * k) (8 * k) := by
    rw [circ_split_y f 0 (9 * k) 0 (4 * k) (9 * k) (by omega) (by omega)]
    rw [circ_split_y f 0 (9 * k) (4 * k) (5 * k) (9 * k) (by omega) (by omega)]
    rw [hz_mid_strip 0 (9 * k) (by omega) (by omega), hbot_half, htop_half]
    ring
  exact ⟨htot, hq01_left, htop_half, hright_half, hq10_bot, hq11_top, hq00_bot⟩

lemma wire_necessary (k : Nat) (hk : 0 < k) (x y : Int) (w : Fin 2 × Fin 2 → Int)
    (hw00 : w (0, 0) = 0) (hw10 : w (1, 0) = 0) (hw01 : w (0, 1) = -x) (hw11 : w (1, 1) = y)
    (f : Nat → Nat → Fin 3)
    (hproper : ∀ x' ≤ 9 * k, ∀ y' ≤ 9 * k, mesh k x' y' →
      (x' < 9 * k → mesh k (x' + 1) y' → f x' y' ≠ f (x' + 1) y') ∧
      (y' < 9 * k → mesh k x' (y' + 1) → f x' y' ≠ f x' (y' + 1)))
    (hbdy : ∀ i < 9 * k,
      step (f i 0) (f (i + 1) 0) = sign false (i / k) ∧
      step (f (9 * k) i) (f (9 * k) (i + 1)) = sign false (9 + i / k) ∧
      step (f (9 * k - i) (9 * k)) (f (9 * k - (i + 1)) (9 * k)) = sign false (18 + i / k) ∧
      step (f 0 (9 * k - i)) (f 0 (9 * k - (i + 1))) = sign false (27 + i / k))
    (hholes : ∀ q : Fin 2 × Fin 2,
      let x₀ := q.1.val * (4 * k) + k
      let y₀ := q.2.val * (4 * k) + k
      (∑ i ∈ Finset.range (3 * k),
        (step (f (x₀ + i) y₀) (f (x₀ + i + 1) y₀) + step (f (x₀ + 3 * k) (y₀ + i)) (f (x₀ + 3 * k) (y₀ + i + 1)) -
         step (f (x₀ + i) (y₀ + 3 * k)) (f (x₀ + i + 1) (y₀ + 3 * k)) - step (f x₀ (y₀ + i)) (f x₀ (y₀ + i + 1)))) =
      6 * w q) :
    x = y ∧ 0 ≤ x ∧ x ≤ (k : Int) := by
  have h1 := outer_edges_props f false k hk hproper hbdy
  have hh := holes_from_circ f k w hholes
  rw [hw00, hw10, hw01, hw11] at hh
  have hs := circ_total_split f k hk hproper
  have hbot : ∀ a b, a ≤ b → b ≤ 9 * k → hedge f a b 0 = ((b - a : Nat) : Int) := by
    intro a b h1' h2'
    rw [hedge_sum_const f 0 (9 * k) 1 h1.1 h1' h2', mul_one]
  have hright : ∀ a b, a ≤ b → b ≤ 9 * k → vedge f (9 * k) a b = ((b - a : Nat) : Int) := by
    intro a b h1' h2'
    rw [vedge_sum_const f (9 * k) (9 * k) 1 h1.2.1 h1' h2', mul_one]
  have htop : ∀ a b, a ≤ b → b ≤ 9 * k → hedge f a b (9 * k) = ((b - a : Nat) : Int) := by
    intro a b h1' h2'
    rw [hedge_sum_const f (9 * k) (9 * k) 1 h1.2.2.1 h1' h2', mul_one]
  have hleft : ∀ a b, a ≤ b → b ≤ 9 * k → vedge f 0 a b = ((b - a : Nat) : Int) := by
    intro a b h1' h2'
    rw [vedge_sum_const f 0 (9 * k) 1 ?_ h1' h2', mul_one]
    intro j hj
    rcases lt_or_ge j (5 * k) with hj5 | hj5
    · exact h1.2.2.2.1 j hj5
    · rcases lt_or_ge j (8 * k) with hj8 | hj8
      · have h58 := h1.2.2.2.2.1 j hj5 hj8
        simp only [Bool.false_eq_true, ↓reduceIte] at h58
        exact h58
      · exact h1.2.2.2.2.2 j hj8 hj
  have hxy : x = y := by
    have hcirc0 : circ f 0 (9 * k) 0 (9 * k) = 0 := by
      simp only [circ]
      rw [hbot 0 (9 * k) (by omega) (le_refl _), hright 0 (9 * k) (by omega) (le_refl _),
          htop 0 (9 * k) (by omega) (le_refl _), hleft 0 (9 * k) (by omega) (le_refl _)]
      omega
    omega
  have hx0 : 0 ≤ x := by
    have hq01 : circ f 0 (4 * k) (5 * k) (9 * k) = -6 * x := by
      rw [hs.2.1]
      omega
    simp only [circ] at hq01
    rw [htop 0 (4 * k) (by omega) (by omega), hleft (5 * k) (9 * k) (by omega) (by omega)] at hq01
    have hb1 := hedge_abs_le f (x₀ := 0) (x₁ := 4 * k) (by omega) (5 * k)
    have hb2 := vedge_abs_le f (4 * k) (y₀ := 5 * k) (y₁ := 9 * k) (by omega)
    omega
  have hyk : y ≤ (k : Int) := by
    have hl1 : circ f 0 k (5 * k) (8 * k) = 0 :=
      rect_curl f k hproper (by omega) (by omega) (by omega) (by omega)
        fun u _ _ hu2 _ _ => mesh_of_strips hk (Or.inl (Or.inl hu2))
    have hl2 : circ f 0 (5 * k) (8 * k) (9 * k) = 0 :=
      rect_curl f k hproper (by omega) (by omega) (by omega) (by omega)
        fun _ v _ _ hv1 hv2 => mesh_of_strips hk (Or.inr (Or.inr (Or.inr ⟨hv1, hv2⟩)))
    have hl3 : circ f (5 * k) (9 * k) (5 * k) (9 * k) = 6 * y := by
      rw [hs.2.2.2.2.2.1]
      omega
    have hsum : circ f 0 k (5 * k) (8 * k) + circ f 0 (5 * k) (8 * k) (9 * k) +
        circ f (5 * k) (9 * k) (5 * k) (9 * k) = 6 * y := by omega
    simp only [circ] at hsum
    rw [hedge_split f 0 k (5 * k) (by omega) (by omega) (8 * k)] at hsum
    rw [vedge_split f (5 * k) (5 * k) (8 * k) (9 * k) (by omega) (by omega)] at hsum
    rw [hright (5 * k) (9 * k) (by omega) (le_refl _),
        htop 0 (5 * k) (by omega) (by omega),
        htop (5 * k) (9 * k) (by omega) (le_refl _),
        hleft (5 * k) (8 * k) (by omega) (by omega),
        hleft (8 * k) (9 * k) (by omega) (le_refl _)] at hsum
    have hb1 := hedge_abs_le f (x₀ := 0) (x₁ := k) (by omega) (5 * k)
    have hb2 := vedge_abs_le f k (y₀ := 5 * k) (y₁ := 8 * k) (by omega)
    have hb3 := hedge_abs_le f (x₀ := k) (x₁ := 5 * k) (by omega) (8 * k)
    have hb4 := vedge_abs_le f (5 * k) (y₀ := 5 * k) (y₁ := 8 * k) (by omega)
    have hb5 := hedge_abs_le f (x₀ := 5 * k) (x₁ := 9 * k) (by omega) (5 * k)
    omega
  exact ⟨hxy, hx0, by omega⟩

lemma triple_necessary (k : Nat) (hk : 0 < k) (a b c : Int) (w : Fin 2 × Fin 2 → Int)
    (hw01 : w (0, 1) = 0) (hw11 : w (1, 1) = a) (hw00 : w (0, 0) = b) (hw10 : w (1, 0) = c)
    (f : Nat → Nat → Fin 3)
    (hproper : ∀ x' ≤ 9 * k, ∀ y' ≤ 9 * k, mesh k x' y' →
      (x' < 9 * k → mesh k (x' + 1) y' → f x' y' ≠ f (x' + 1) y') ∧
      (y' < 9 * k → mesh k x' (y' + 1) → f x' y' ≠ f x' (y' + 1)))
    (hbdy : ∀ i < 9 * k,
      step (f i 0) (f (i + 1) 0) = sign true (i / k) ∧
      step (f (9 * k) i) (f (9 * k) (i + 1)) = sign true (9 + i / k) ∧
      step (f (9 * k - i) (9 * k)) (f (9 * k - (i + 1)) (9 * k)) = sign true (18 + i / k) ∧
      step (f 0 (9 * k - i)) (f 0 (9 * k - (i + 1))) = sign true (27 + i / k))
    (hholes : ∀ q : Fin 2 × Fin 2,
      let x₀ := q.1.val * (4 * k) + k
      let y₀ := q.2.val * (4 * k) + k
      (∑ i ∈ Finset.range (3 * k),
        (step (f (x₀ + i) y₀) (f (x₀ + i + 1) y₀) + step (f (x₀ + 3 * k) (y₀ + i)) (f (x₀ + 3 * k) (y₀ + i + 1)) -
         step (f (x₀ + i) (y₀ + 3 * k)) (f (x₀ + i + 1) (y₀ + 3 * k)) - step (f x₀ (y₀ + i)) (f x₀ (y₀ + i + 1)))) =
      6 * w q) :
    a + b + c = (k : Int) ∧
      -(k : Int) ≤ a ∧ a ≤ (k : Int) ∧ -(k : Int) ≤ b ∧ b ≤ (k : Int) ∧
      0 ≤ c ∧ c ≤ 2 * (k : Int) := by
  have h1 := outer_edges_props f true k hk hproper hbdy
  have hh := holes_from_circ f k w hholes
  rw [hw00, hw10, hw01, hw11] at hh
  have hs := circ_total_split f k hk hproper
  have hbot : ∀ u v, u ≤ v → v ≤ 9 * k → hedge f u v 0 = ((v - u : Nat) : Int) := by
    intro u v h1' h2'
    rw [hedge_sum_const f 0 (9 * k) 1 h1.1 h1' h2', mul_one]
  have hright : ∀ u v, u ≤ v → v ≤ 9 * k → vedge f (9 * k) u v = ((v - u : Nat) : Int) := by
    intro u v h1' h2'
    rw [vedge_sum_const f (9 * k) (9 * k) 1 h1.2.1 h1' h2', mul_one]
  have htop : ∀ u v, u ≤ v → v ≤ 9 * k → hedge f u v (9 * k) = ((v - u : Nat) : Int) := by
    intro u v h1' h2'
    rw [hedge_sum_const f (9 * k) (9 * k) 1 h1.2.2.1 h1' h2', mul_one]
  have hleft_bot : ∀ u v, u ≤ v → v ≤ 5 * k → vedge f 0 u v = ((v - u : Nat) : Int) := by
    intro u v h1' h2'
    rw [vedge_sum_const_sub f 0 0 (5 * k) 1 (fun j _ hj => h1.2.2.2.1 j hj) (Nat.zero_le u) h1' h2', mul_one]
  have hleft_mid : ∀ u v, 5 * k ≤ u → u ≤ v → v ≤ 8 * k → vedge f 0 u v = -((v - u : Nat) : Int) := by
    intro u v hu h1' h2'
    rw [vedge_sum_const_sub f 0 (5 * k) (8 * k) (-1) (fun j hj1 hj2 => by
      have h58 := h1.2.2.2.2.1 j hj1 hj2
      simp only [↓reduceIte] at h58
      exact h58) hu h1' h2']
    ring
  have hleft_top : ∀ u v, 8 * k ≤ u → u ≤ v → v ≤ 9 * k → vedge f 0 u v = ((v - u : Nat) : Int) := by
    intro u v hu h1' h2'
    rw [vedge_sum_const_sub f 0 (8 * k) (9 * k) 1 (fun j hj1 hj2 => h1.2.2.2.2.2 j hj1 hj2) hu h1' h2', mul_one]
  have hsum_eq : a + b + c = (k : Int) := by
    have hcirc_tot : circ f 0 (9 * k) 0 (9 * k) = 6 * (k : Int) := by
      simp only [circ]
      rw [hbot 0 (9 * k) (by omega) (le_refl _), hright 0 (9 * k) (by omega) (le_refl _),
          htop 0 (9 * k) (by omega) (le_refl _)]
      rw [vedge_split f 0 0 (5 * k) (9 * k) (by omega) (by omega)]
      rw [vedge_split f 0 (5 * k) (8 * k) (9 * k) (by omega) (by omega)]
      rw [hleft_bot 0 (5 * k) (by omega) (le_refl _),
          hleft_mid (5 * k) (8 * k) (le_refl _) (by omega) (le_refl _),
          hleft_top (8 * k) (9 * k) (le_refl _) (by omega) (le_refl _)]
      omega
    omega
  have ha_le : a ≤ (k : Int) := by
    have hloop : circ f 0 (9 * k) (5 * k) (9 * k) = 6 * a := by
      rw [hs.2.2.1]
      omega
    simp only [circ] at hloop
    rw [hright (5 * k) (9 * k) (by omega) (le_refl _),
        htop 0 (9 * k) (by omega) (le_refl _),
        vedge_split f 0 (5 * k) (8 * k) (9 * k) (by omega) (by omega),
        hleft_mid (5 * k) (8 * k) (le_refl _) (by omega) (le_refl _),
        hleft_top (8 * k) (9 * k) (le_refl _) (by omega) (le_refl _)] at hloop
    have hb1 := hedge_abs_le f (x₀ := 0) (x₁ := 9 * k) (by omega) (5 * k)
    omega
  have hb_le : b ≤ (k : Int) := by
    have hloop : circ f (5 * k) (9 * k) 0 (9 * k) = 6 * (a + c) := by
      rw [hs.2.2.2.1]
      omega
    simp only [circ] at hloop
    rw [hbot (5 * k) (9 * k) (by omega) (le_refl _),
        hright 0 (9 * k) (by omega) (le_refl _),
        htop (5 * k) (9 * k) (by omega) (le_refl _)] at hloop
    have hb1 := vedge_abs_le f (5 * k) (y₀ := 0) (y₁ := 9 * k) (by omega)
    omega
  have hc_ge : 0 ≤ c := by
    have hloop : circ f (5 * k) (9 * k) 0 (4 * k) = 6 * c := by
      rw [hs.2.2.2.2.1]
      omega
    simp only [circ] at hloop
    rw [hbot (5 * k) (9 * k) (by omega) (le_refl _),
        hright 0 (4 * k) (by omega) (by omega)] at hloop
    have hb1 := hedge_abs_le f (x₀ := 5 * k) (x₁ := 9 * k) (by omega) (4 * k)
    have hb2 := vedge_abs_le f (5 * k) (y₀ := 0) (y₁ := 4 * k) (by omega)
    omega
  have hc_le : c ≤ 2 * (k : Int) := by
    have hl1 : circ f (5 * k) (9 * k) 0 k = 0 :=
      rect_curl f k hproper (by omega) (by omega) (by omega) (by omega)
        fun _ _ _ _ _ hy2 => mesh_of_strips hk (Or.inr (Or.inl hy2))
    have hl2 : circ f (8 * k) (9 * k) k (4 * k) = 0 :=
      rect_curl f k hproper (by omega) (by omega) (by omega) (by omega)
        fun x _ hx1 hx2 _ _ => mesh_of_strips hk (Or.inl (Or.inr (Or.inr ⟨hx1, hx2⟩)))
    have hl : circ f (5 * k) (9 * k) 0 k + circ f (8 * k) (9 * k) k (4 * k) = 0 := by omega
    simp only [circ] at hl
    rw [hedge_split f (5 * k) (8 * k) (9 * k) (by omega) (by omega) k] at hl
    rw [hedge_split f (5 * k) (8 * k) (9 * k) (by omega) (by omega) 0] at hl
    rw [hbot (5 * k) (8 * k) (by omega) (by omega),
        hbot (8 * k) (9 * k) (by omega) (le_refl _),
        hright 0 k (by omega) (by omega),
        hright k (4 * k) (by omega) (by omega)] at hl
    have hb_bot := hedge_abs_le f (x₀ := 5 * k) (x₁ := 8 * k) (by omega) k
    have hb_right := vedge_abs_le f (8 * k) (y₀ := k) (y₁ := 4 * k) (by omega)
    have hb_cap1 := hedge_abs_le f (x₀ := 8 * k) (x₁ := 9 * k) (by omega) (4 * k)
    have hb_cap2 := vedge_abs_le f (5 * k) (y₀ := 0) (y₁ := k) (by omega)
    have hq10 : circ f (5 * k) (8 * k) k (4 * k) = 6 * c := hh.2.1
    simp only [circ] at hq10
    have hb_top := hedge_abs_le f (x₀ := 5 * k) (x₁ := 8 * k) (by omega) (4 * k)
    have hb_left := vedge_abs_le f (5 * k) (y₀ := k) (y₁ := 4 * k) (by omega)
    omega
  have ha_ge : -(k : Int) ≤ a := by
    have hl1 : circ f (5 * k) (9 * k) (5 * k) (9 * k) = 6 * a := by
      rw [hs.2.2.2.2.2.1]
      omega
    have hl2 : circ f (8 * k) (9 * k) 0 (5 * k) = 0 :=
      rect_curl f k hproper (by omega) (by omega) (by omega) (by omega)
        fun x _ hx1 hx2 _ _ => mesh_of_strips hk (Or.inl (Or.inr (Or.inr ⟨hx1, hx2⟩)))
    have hl3 : circ f (5 * k) (8 * k) 0 k = 0 :=
      rect_curl f k hproper (by omega) (by omega) (by omega) (by omega)
        fun _ _ _ _ _ hy2 => mesh_of_strips hk (Or.inr (Or.inl hy2))
    have hsum : circ f (5 * k) (9 * k) (5 * k) (9 * k) +
        circ f (8 * k) (9 * k) 0 (5 * k) + circ f (5 * k) (8 * k) 0 k = 6 * a := by omega
    simp only [circ] at hsum
    rw [hedge_split f (5 * k) (8 * k) (9 * k) (by omega) (by omega) (5 * k)] at hsum
    rw [vedge_split f (8 * k) 0 k (5 * k) (by omega) (by omega)] at hsum
    rw [hbot (5 * k) (8 * k) (by omega) (by omega),
        hbot (8 * k) (9 * k) (by omega) (le_refl _),
        hright 0 (5 * k) (by omega) (by omega),
        hright (5 * k) (9 * k) (by omega) (le_refl _),
        htop (5 * k) (9 * k) (by omega) (le_refl _)] at hsum
    have hb1 := hedge_abs_le f (x₀ := 5 * k) (x₁ := 8 * k) (by omega) k
    have hb2 := vedge_abs_le f (8 * k) (y₀ := k) (y₁ := 5 * k) (by omega)
    have hb3 := hedge_abs_le f (x₀ := 5 * k) (x₁ := 8 * k) (by omega) (5 * k)
    have hb4 := vedge_abs_le f (5 * k) (y₀ := 5 * k) (y₁ := 9 * k) (by omega)
    have hb5 := vedge_abs_le f (5 * k) (y₀ := 0) (y₁ := k) (by omega)
    omega
  have hb_ge : -(k : Int) ≤ b := by
    have hl1 : circ f 0 (4 * k) 0 (4 * k) = 6 * b := by
      rw [hs.2.2.2.2.2.2]
      omega
    have hl2 : circ f (4 * k) (9 * k) 0 k = 0 :=
      rect_curl f k hproper (by omega) (by omega) (by omega) (by omega)
        fun _ _ _ _ _ hy2 => mesh_of_strips hk (Or.inr (Or.inl hy2))
    have hl3 : circ f (8 * k) (9 * k) k (4 * k) = 0 :=
      rect_curl f k hproper (by omega) (by omega) (by omega) (by omega)
        fun x _ hx1 hx2 _ _ => mesh_of_strips hk (Or.inl (Or.inr (Or.inr ⟨hx1, hx2⟩)))
    have hsum : circ f 0 (4 * k) 0 (4 * k) +
        circ f (4 * k) (9 * k) 0 k + circ f (8 * k) (9 * k) k (4 * k) = 6 * b := by omega
    simp only [circ] at hsum
    rw [hedge_split f (4 * k) (8 * k) (9 * k) (by omega) (by omega) 0] at hsum
    rw [hedge_split f (4 * k) (8 * k) (9 * k) (by omega) (by omega) k] at hsum
    rw [vedge_split f (4 * k) 0 k (4 * k) (by omega) (by omega)] at hsum
    rw [hbot 0 (4 * k) (by omega) (by omega),
        hbot (4 * k) (8 * k) (by omega) (by omega),
        hbot (8 * k) (9 * k) (by omega) (le_refl _),
        hright 0 k (by omega) (by omega),
        hright k (4 * k) (by omega) (by omega),
        hleft_bot 0 (4 * k) (by omega) (by omega)] at hsum
    have hb1 := hedge_abs_le f (x₀ := 0) (x₁ := 4 * k) (by omega) (4 * k)
    have hb2 := vedge_abs_le f (4 * k) (y₀ := k) (y₁ := 4 * k) (by omega)
    have hb3 := hedge_abs_le f (x₀ := 4 * k) (x₁ := 8 * k) (by omega) k
    have hb4 := vedge_abs_le f (8 * k) (y₀ := k) (y₁ := 4 * k) (by omega)
    have hb5 := hedge_abs_le f (x₀ := 8 * k) (x₁ := 9 * k) (by omega) (4 * k)
    omega
  exact ⟨hsum_eq, ha_ge, ha_le, hb_ge, hb_le, hc_ge, hc_le⟩

def walk (d : Int) (n i : Nat) : Int :=
  let p : Int := (↑n + d) / 2
  if (i : Int) ≤ p then (i : Int) else 2 * p - (i : Int)

lemma walk_zero (d : Int) (n : Nat) (hd : -(n : Int) ≤ d) :
    walk d n 0 = 0 := by
  simp only [walk]
  split_ifs <;> omega

lemma walk_end (d : Int) (n : Nat) (h1 : -(n : Int) ≤ d) (h2 : d ≤ (n : Int))
    (hpar : ((n : Int) + d) % 2 = 0) :
    walk d n n = d := by
  simp only [walk]
  split_ifs with h <;> omega

lemma walk_step (d : Int) (n i : Nat) (hi : i < n)
    (h1 : -(n : Int) ≤ d) (h2 : d ≤ (n : Int)) (hpar : ((n : Int) + d) % 2 = 0) :
    walk d n (i + 1) - walk d n i = 1 ∨ walk d n (i + 1) - walk d n i = -1 := by
  simp only [walk]
  split_ifs with hA hB <;> omega

lemma mesh_not_interior_x {k u v : Nat} (hk : 0 < k)
    (h1 : 5 * k < v) (h2 : v < 8 * k) (hm : mesh k u v) :
    u ≤ k ∨ (4 * k ≤ u ∧ u ≤ 5 * k) ∨ 8 * k ≤ u := by
  have hvmod : ¬(v % (4 * k) ≤ k) := by
    have hv : v = 4 * k + (v - 4 * k) := by omega
    rw [hv, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  rcases hm with hum | hv
  · by_contra hno
    have hcase : (k < u ∧ u < 4 * k) ∨ (5 * k < u ∧ u < 8 * k) := by omega
    rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [Nat.mod_eq_of_lt (by omega)] at hum
      omega
    · have hu : u = 4 * k + (u - 4 * k) := by omega
      rw [hu, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hum
      omega
  · exact absurd hv hvmod

lemma mesh_not_interior_y {k u v : Nat} (hk : 0 < k)
    (h1 : (k < u ∧ u < 4 * k) ∨ (5 * k < u ∧ u < 8 * k)) (hm : mesh k u v) :
    v ≤ k ∨ (4 * k ≤ v ∧ v ≤ 5 * k) ∨ 8 * k ≤ v := by
  have humod : ¬(u % (4 * k) ≤ k) := by
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hu : u = 4 * k + (u - 4 * k) := by omega
      rw [hu, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
  rcases hm with hu | hvm
  · exact absurd hu humod
  · by_contra hno
    have hcase : (k < v ∧ v < 4 * k) ∨ (5 * k < v ∧ v < 8 * k) := by omega
    rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [Nat.mod_eq_of_lt (by omega)] at hvm
      omega
    · have hv : v = 4 * k + (v - 4 * k) := by omega
      rw [hv, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hvm
      omega

lemma sum_range_tele (g : Nat → Int) (n : Nat) :
    ∑ i ∈ Finset.range n, (g (i + 1) - g i) = g n - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

lemma sum_range_tele_shift (g : Nat → Int) (n : Nat) (s0 : Int) (hn : 0 < n)
    (h0 : step (color (g 0)) (color (g 1)) = s0)
    (hrest : ∀ i, 1 ≤ i → i < n → step (color (g i)) (color (g (i + 1))) = g (i + 1) - g i) :
    ∑ i ∈ Finset.range n, step (color (g i)) (color (g (i + 1))) = s0 + (g n - g 1) := by
  have hsplit : n = 1 + (n - 1) := by omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_one, h0]
  have hsub : ∑ i ∈ Finset.range (n - 1), step (color (g (1 + i))) (color (g (1 + i + 1))) =
      ∑ i ∈ Finset.range (n - 1), (g (1 + (i + 1)) - g (1 + i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have ha : 1 + i + 1 = 1 + (i + 1) := by omega
    rw [ha]
    exact hrest (1 + i) (by omega) (by omega)
  rw [hsub, sum_range_tele (fun t => g (1 + t)) (n - 1)]

def hWire (k : Nat) (x : Int) (u v : Nat) : Int :=
  if x = 0 then (u : Int) + (v : Int)
  else if 4 * k ≤ u ∧ u ≤ 5 * k ∧ 5 * k < v ∧ v ≤ 8 * k then
    (u : Int) + (5 * (k : Int) + 6 * x - 1) + walk (3 * (k : Int) - 6 * x + 1) (3 * k - 1) (v - (5 * k + 1))
  else
    (u : Int) + (v : Int)

lemma wire_sufficient (k : Nat) (hk : 0 < k) (x : Int) (hx0 : 0 ≤ x) (hxk : x ≤ (k : Int)) :
    let f := fun u v => color (hWire k x u v)
    (f 0 0).val = 0 ∧
    (∀ u ≤ 9 * k, ∀ v ≤ 9 * k, mesh k u v →
      (u < 9 * k → mesh k (u + 1) v → f u v ≠ f (u + 1) v) ∧
      (v < 9 * k → mesh k u (v + 1) → f u v ≠ f u (v + 1))) ∧
    (∀ i < 9 * k,
      step (f i 0) (f (i + 1) 0) = sign false (i / k) ∧
      step (f (9 * k) i) (f (9 * k) (i + 1)) = sign false (9 + i / k) ∧
      step (f (9 * k - i) (9 * k)) (f (9 * k - (i + 1)) (9 * k)) = sign false (18 + i / k) ∧
      step (f 0 (9 * k - i)) (f 0 (9 * k - (i + 1))) = sign false (27 + i / k)) ∧
    (∀ q : Fin 2 × Fin 2,
      let x₀ := q.1.val * (4 * k) + k
      let y₀ := q.2.val * (4 * k) + k
      (∑ i ∈ Finset.range (3 * k),
        (step (f (x₀ + i) y₀) (f (x₀ + i + 1) y₀) + step (f (x₀ + 3 * k) (y₀ + i)) (f (x₀ + 3 * k) (y₀ + i + 1)) -
         step (f (x₀ + i) (y₀ + 3 * k)) (f (x₀ + i + 1) (y₀ + 3 * k)) - step (f x₀ (y₀ + i)) (f x₀ (y₀ + i + 1)))) =
      6 * (if q = (0, 1) then -x else if q = (1, 1) then x else 0)) := by
  intro f
  have hwalk_end : x ≠ 0 →
      walk (3 * (k : Int) - 6 * x + 1) (3 * k - 1) (3 * k - 1) = 3 * (k : Int) - 6 * x + 1 := by
    intro hxne
    apply walk_end <;> omega
  have hwalk_zero : x ≠ 0 → walk (3 * (k : Int) - 6 * x + 1) (3 * k - 1) 0 = 0 := by
    intro hxne
    apply walk_zero
    omega
  have htop_match : ∀ u v, v = 8 * k → hWire k x u v = (u : Int) + (v : Int) := by
    intro u v hv
    simp only [hWire]
    split_ifs with hx hcond
    · rfl
    · have hidx : v - (5 * k + 1) = 3 * k - 1 := by omega
      rw [hidx, hwalk_end hx]
      omega
    · rfl
  have hstep_horiz : ∀ u v, u < 9 * k → v ≤ 9 * k → mesh k u v → mesh k (u + 1) v →
      hWire k x (u + 1) v - hWire k x u v = 1 := by
    intro u v _ _ hmu hmu1
    by_cases hx : x = 0
    · simp only [hWire, hx, ↓reduceIte]; omega
    · by_cases hv8 : v = 8 * k
      · rw [htop_match (u + 1) v hv8, htop_match u v hv8]; omega
      · by_cases hv58 : 5 * k < v ∧ v < 8 * k
        · have hu1 := mesh_not_interior_x hk hv58.1 hv58.2 hmu
          have hu2 := mesh_not_interior_x hk hv58.1 hv58.2 hmu1
          by_cases hu45 : 4 * k ≤ u ∧ u < 5 * k
          · simp only [hWire, hx, ↓reduceIte]
            rw [if_pos ⟨by omega, by omega, hv58.1, by omega⟩,
                if_pos ⟨by omega, by omega, hv58.1, by omega⟩]
            omega
          · have hout1 : ¬(4 * k ≤ u ∧ u ≤ 5 * k ∧ 5 * k < v ∧ v ≤ 8 * k) := by omega
            have hout2 : ¬(4 * k ≤ u + 1 ∧ u + 1 ≤ 5 * k ∧ 5 * k < v ∧ v ≤ 8 * k) := by omega
            simp only [hWire, hx, ↓reduceIte, hout1, hout2]
            omega
        · have hout1 : ¬(4 * k ≤ u ∧ u ≤ 5 * k ∧ 5 * k < v ∧ v ≤ 8 * k) := by omega
          have hout2 : ¬(4 * k ≤ u + 1 ∧ u + 1 ≤ 5 * k ∧ 5 * k < v ∧ v ≤ 8 * k) := by omega
          simp only [hWire, hx, ↓reduceIte, hout1, hout2]
          omega
  have hstep_vert : ∀ u v, u ≤ 9 * k → v < 9 * k →
      ∃ s : Int, (s = 1 ∨ s = -1) ∧ (hWire k x u (v + 1) - hWire k x u v - s) % 3 = 0 ∧
        (¬(4 * k ≤ u ∧ u ≤ 5 * k ∧ 5 * k ≤ v ∧ v < 8 * k) → hWire k x u (v + 1) - hWire k x u v = 1) := by
    intro u v _ _
    by_cases hx : x = 0
    · refine ⟨1, Or.inl rfl, ?_, fun _ => ?_⟩ <;> (simp only [hWire, hx, ↓reduceIte]; omega)
    · by_cases hreg : 4 * k ≤ u ∧ u ≤ 5 * k ∧ 5 * k ≤ v ∧ v < 8 * k
      · by_cases hv5 : v = 5 * k
        · refine ⟨-1, Or.inr rfl, ?_, fun h => absurd hreg h⟩
          simp only [hWire, hx, ↓reduceIte, hv5]
          have hc1 : ¬(4 * k ≤ u ∧ u ≤ 5 * k ∧ 5 * k < 5 * k ∧ 5 * k ≤ 8 * k) := by omega
          have hc2 : 4 * k ≤ u ∧ u ≤ 5 * k ∧ 5 * k < 5 * k + 1 ∧ 5 * k + 1 ≤ 8 * k := ⟨hreg.1, hreg.2.1, by omega, by omega⟩
          rw [if_neg hc1, if_pos hc2]
          have hz : 5 * k + 1 - (5 * k + 1) = 0 := by omega
          rw [hz, hwalk_zero hx]
          omega
        · have h5v : 5 * k < v := by omega
          have hws : walk (3 * (k : Int) - 6 * x + 1) (3 * k - 1) (v + 1 - (5 * k + 1)) -
              walk (3 * (k : Int) - 6 * x + 1) (3 * k - 1) (v - (5 * k + 1)) = 1 ∨
              walk (3 * (k : Int) - 6 * x + 1) (3 * k - 1) (v + 1 - (5 * k + 1)) -
              walk (3 * (k : Int) - 6 * x + 1) (3 * k - 1) (v - (5 * k + 1)) = -1 := by
            have heq : v + 1 - (5 * k + 1) = (v - (5 * k + 1)) + 1 := by omega
            rw [heq]
            apply walk_step <;> omega
          rcases hws with hw1 | hw1
          · refine ⟨1, Or.inl rfl, ?_, fun h => absurd hreg h⟩
            simp only [hWire, hx, ↓reduceIte]
            rw [ite_eq_left ⟨hreg.1, hreg.2.1, by omega, by omega⟩,
                ite_eq_left ⟨hreg.1, hreg.2.1, by omega, by omega⟩]
            omega
          · refine ⟨-1, Or.inr rfl, ?_, fun h => absurd hreg h⟩
            simp only [hWire, hx, ↓reduceIte]
            rw [ite_eq_left ⟨hreg.1, hreg.2.1, by omega, by omega⟩,
                ite_eq_left ⟨hreg.1, hreg.2.1, by omega, by omega⟩]
            omega
      · refine ⟨1, Or.inl rfl, ?_, fun _ => ?_⟩
        · by_cases hv8 : v = 8 * k
          · have hc1 : ¬(4 * k ≤ u ∧ u ≤ 5 * k ∧ 5 * k < v + 1 ∧ v + 1 ≤ 8 * k) := by omega
            rw [htop_match u v hv8]
            simp only [hWire, hx, ↓reduceIte, hc1]
            omega
          · have hc1 : ¬(4 * k ≤ u ∧ u ≤ 5 * k ∧ 5 * k < v ∧ v ≤ 8 * k) := by omega
            have hc2 : ¬(4 * k ≤ u ∧ u ≤ 5 * k ∧ 5 * k < v + 1 ∧ v + 1 ≤ 8 * k) := by omega
            simp only [hWire, hx, ↓reduceIte, hc1, hc2]
            omega
        · by_cases hv8 : v = 8 * k
          · have hc1 : ¬(4 * k ≤ u ∧ u ≤ 5 * k ∧ 5 * k < v + 1 ∧ v + 1 ≤ 8 * k) := by omega
            rw [htop_match u v hv8]
            simp only [hWire, hx, ↓reduceIte, hc1]
            omega
          · have hc1 : ¬(4 * k ≤ u ∧ u ≤ 5 * k ∧ 5 * k < v ∧ v ≤ 8 * k) := by omega
            have hc2 : ¬(4 * k ≤ u ∧ u ≤ 5 * k ∧ 5 * k < v + 1 ∧ v + 1 ≤ 8 * k) := by omega
            simp only [hWire, hx, ↓reduceIte, hc1, hc2]
            omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h00 : hWire k x 0 0 = 0 := by
      simp only [hWire]
      split_ifs <;> omega
    simp only [f, h00, color]
    decide
  · intro u hu v hv hmu
    constructor
    · intro hu9 hmu1
      exact (step_color _ _ 1 (Or.inl rfl) (by rw [hstep_horiz u v hu9 hv hmu hmu1]; omega)).1
    · intro hv9 _
      rcases hstep_vert u v hu hv9 with ⟨s, hs, hmod, _⟩
      exact (step_color _ _ s hs hmod).1
  · intro i hi
    have hq : i / k < 9 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
    have h1 : step (f i 0) (f (i + 1) 0) = sign false (i / k) := by
      have hm0 : mesh k i 0 := mesh_of_strips hk (Or.inr (Or.inl (Nat.zero_le k)))
      have hm1 : mesh k (i + 1) 0 := mesh_of_strips hk (Or.inr (Or.inl (Nat.zero_le k)))
      have hsc := (step_color _ _ 1 (Or.inl rfl) (by rw [hstep_horiz i 0 hi (Nat.zero_le _) hm0 hm1]; omega)).2
      simp only [sign]
      rw [if_pos (Or.inl (by omega))]
      exact hsc
    have h2 : step (f (9 * k) i) (f (9 * k) (i + 1)) = sign false (9 + i / k) := by
      rcases hstep_vert (9 * k) i (le_refl _) hi with ⟨s, hs, hmod, hnot⟩
      have hdiff : hWire k x (9 * k) (i + 1) - hWire k x (9 * k) i = 1 := hnot (by omega)
      have hsc := (step_color _ _ 1 (Or.inl rfl) (by rw [hdiff]; omega)).2
      simp only [sign]
      rw [if_pos (Or.inl (by omega))]
      exact hsc
    have h3 : step (f (9 * k - i) (9 * k)) (f (9 * k - (i + 1)) (9 * k)) = sign false (18 + i / k) := by
      let j := 9 * k - (i + 1)
      have hj : j < 9 * k := by omega
      have ha : 9 * k - i = j + 1 := by omega
      have hb : 9 * k - (i + 1) = j := rfl
      rw [ha, hb]
      have hm0 : mesh k j (9 * k) := mesh_of_strips hk (Or.inr (Or.inr (Or.inr ⟨by omega, le_refl _⟩)))
      have hm1 : mesh k (j + 1) (9 * k) := mesh_of_strips hk (Or.inr (Or.inr (Or.inr ⟨by omega, le_refl _⟩)))
      have hsc := step_color (hWire k x j (9 * k)) (hWire k x (j + 1) (9 * k)) 1 (Or.inl rfl)
        (by rw [hstep_horiz j (9 * k) hj (le_refl _) hm0 hm1]; omega)
      dsimp only [f]
      rw [step_symm _ _ hsc.1, hsc.2]
      have hcond : ∀ q : Nat, q < 9 → sign false (18 + q) = -1 := by
        intro q hq; simp only [sign]; rw [ite_eq_right (by omega)]
      exact (hcond (i / k) hq).symm
    have h4 : step (f 0 (9 * k - i)) (f 0 (9 * k - (i + 1))) = sign false (27 + i / k) := by
      let j := 9 * k - (i + 1)
      have hj : j < 9 * k := by omega
      have ha : 9 * k - i = j + 1 := by omega
      have hb : 9 * k - (i + 1) = j := rfl
      rw [ha, hb]
      rcases hstep_vert 0 j (Nat.zero_le _) hj with ⟨s, hs, hmod, hnot⟩
      have hdiff : hWire k x 0 (j + 1) - hWire k x 0 j = 1 := hnot (by omega)
      have hsc := step_color (hWire k x 0 j) (hWire k x 0 (j + 1)) 1 (Or.inl rfl) (by rw [hdiff]; omega)
      dsimp only [f]
      rw [step_symm _ _ hsc.1, hsc.2]
      have hcond : ∀ q : Nat, q < 9 → sign false (27 + q) = -1 := by
        intro q hq; simp only [sign]
        rw [ite_eq_right (by intro h; rcases h with h1 | ⟨h1, _⟩; omega; exact Bool.noConfusion h1)]
      exact (hcond (i / k) hq).symm
    exact ⟨h1, h2, h3, h4⟩
  · intro q
    have hedge_one : ∀ x₀ v, x₀ + 3 * k ≤ 9 * k → v ≤ 9 * k →
        (∀ i < 3 * k, mesh k (x₀ + i) v ∧ mesh k (x₀ + i + 1) v) →
        hedge f x₀ (x₀ + 3 * k) v = 3 * (k : Int) := by
      intro x₀ v hx₀ hv hm
      simp only [hedge]
      have hlen : x₀ + 3 * k - x₀ = 3 * k := by omega
      rw [hlen]
      have heq : ∑ i ∈ Finset.range (3 * k), step (f (x₀ + i) v) (f (x₀ + i + 1) v) =
          ∑ _i ∈ Finset.range (3 * k), (1 : Int) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        exact (step_color _ _ 1 (Or.inl rfl)
          (by rw [hstep_horiz (x₀ + i) v (by omega) hv (hm i hi).1 (hm i hi).2]; omega)).2
      rw [heq, Finset.sum_const, Finset.card_range]
      simp
    have hvedge_out : ∀ u y₀, u ≤ 9 * k → y₀ + 3 * k ≤ 9 * k →
        (¬(4 * k ≤ u ∧ u ≤ 5 * k) ∨ y₀ + 3 * k ≤ 5 * k) →
        vedge f u y₀ (y₀ + 3 * k) = 3 * (k : Int) := by
      intro u y₀ hu hy₀ hnot
      simp only [vedge]
      have hlen : y₀ + 3 * k - y₀ = 3 * k := by omega
      rw [hlen]
      have heq : ∑ i ∈ Finset.range (3 * k), step (f u (y₀ + i)) (f u (y₀ + i + 1)) =
          ∑ _i ∈ Finset.range (3 * k), (1 : Int) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rcases hstep_vert u (y₀ + i) hu (by omega) with ⟨_, _, _, hn⟩
        have hdiff : hWire k x u (y₀ + i + 1) - hWire k x u (y₀ + i) = 1 := by
          apply hn
          rcases hnot with hnu | hny <;> omega
        exact (step_color _ _ 1 (Or.inl rfl) (by rw [hdiff]; omega)).2
      rw [heq, Finset.sum_const, Finset.card_range]
      simp
    have hvedge_cut : ∀ u, 4 * k ≤ u → u ≤ 5 * k →
        vedge f u (5 * k) (8 * k) = 3 * (k : Int) - 6 * x := by
      intro u hu1 hu2
      by_cases hx : x = 0
      · rw [hx]
        have h3 : 8 * k = 5 * k + 3 * k := by omega
        rw [h3]
        simp only [vedge]
        have hlen : 5 * k + 3 * k - 5 * k = 3 * k := by omega
        rw [hlen]
        have heq : ∑ i ∈ Finset.range (3 * k), step (f u (5 * k + i)) (f u (5 * k + i + 1)) =
            ∑ _i ∈ Finset.range (3 * k), (1 : Int) := by
          apply Finset.sum_congr rfl
          intro i _
          exact (step_color _ _ 1 (Or.inl rfl) (by simp only [hWire, hx, ↓reduceIte]; omega)).2
        rw [heq, Finset.sum_const, Finset.card_range]
        simp
      · simp only [vedge]
        have hlen : 8 * k - 5 * k = 3 * k := by omega
        rw [hlen]
        have hstep_g : ∀ i < 3 * k, step (color (hWire k x u (5 * k + i))) (color (hWire k x u (5 * k + i + 1))) =
            if i = 0 then -1 else hWire k x u (5 * k + i + 1) - hWire k x u (5 * k + i) := by
          intro i hi
          by_cases hi0 : i = 0
          · rw [hi0, if_pos rfl]
            have hc1 : ¬(4 * k ≤ u ∧ u ≤ 5 * k ∧ 5 * k < 5 * k + 0 ∧ 5 * k + 0 ≤ 8 * k) := by omega
            have hc2 : 4 * k ≤ u ∧ u ≤ 5 * k ∧ 5 * k < 5 * k + 0 + 1 ∧ 5 * k + 0 + 1 ≤ 8 * k := ⟨hu1, hu2, by omega, by omega⟩
            apply (step_color _ _ (-1) (Or.inr rfl) _).2
            simp only [hWire, hx, ↓reduceIte]
            rw [if_neg hc1, if_pos hc2]
            have hz : 5 * k + 0 + 1 - (5 * k + 1) = 0 := by omega
            rw [hz, hwalk_zero hx]
            omega
          · rw [if_neg hi0]
            have hc1 : 4 * k ≤ u ∧ u ≤ 5 * k ∧ 5 * k < 5 * k + i ∧ 5 * k + i ≤ 8 * k := ⟨hu1, hu2, by omega, by omega⟩
            have hc2 : 4 * k ≤ u ∧ u ≤ 5 * k ∧ 5 * k < 5 * k + i + 1 ∧ 5 * k + i + 1 ≤ 8 * k := ⟨hu1, hu2, by omega, by omega⟩
            have hws : walk (3 * (k : Int) - 6 * x + 1) (3 * k - 1) (5 * k + i + 1 - (5 * k + 1)) -
                walk (3 * (k : Int) - 6 * x + 1) (3 * k - 1) (5 * k + i - (5 * k + 1)) = 1 ∨
                walk (3 * (k : Int) - 6 * x + 1) (3 * k - 1) (5 * k + i + 1 - (5 * k + 1)) -
                walk (3 * (k : Int) - 6 * x + 1) (3 * k - 1) (5 * k + i - (5 * k + 1)) = -1 := by
              have heq2 : 5 * k + i + 1 - (5 * k + 1) = (5 * k + i - (5 * k + 1)) + 1 := by omega
              rw [heq2]
              exact walk_step _ _ _ (by omega) (by omega) (by omega) (by omega)
            have hdiff : hWire k x u (5 * k + i + 1) - hWire k x u (5 * k + i) = 1 ∨
                hWire k x u (5 * k + i + 1) - hWire k x u (5 * k + i) = -1 := by
              simp only [hWire, hx, ↓reduceIte]
              rw [if_pos hc1, if_pos hc2]
              omega
            rcases hdiff with hd | hd
            · rw [hd]; exact (step_color _ _ 1 (Or.inl rfl) (by rw [hd]; omega)).2
            · rw [hd]; exact (step_color _ _ (-1) (Or.inr rfl) (by rw [hd]; omega)).2
        have htele := sum_range_tele_shift (fun i => hWire k x u (5 * k + i)) (3 * k) (-1) (by omega)
          (by simpa using hstep_g 0 (by omega))
          (fun i hi1 hi2 => by
            have hg := hstep_g i hi2
            simp only [if_neg (by omega : i ≠ 0)] at hg
            exact hg)
        have hsum_eq : ∑ i ∈ Finset.range (3 * k), step (f u (5 * k + i)) (f u (5 * k + i + 1)) =
            -1 + (hWire k x u (5 * k + 3 * k) - hWire k x u (5 * k + 1)) := htele
        rw [hsum_eq]
        have he8 : 5 * k + 3 * k = 8 * k := by omega
        rw [he8, htop_match u (8 * k) rfl]
        have hc1 : 4 * k ≤ u ∧ u ≤ 5 * k ∧ 5 * k < 5 * k + 1 ∧ 5 * k + 1 ≤ 8 * k := ⟨hu1, hu2, by omega, by omega⟩
        simp only [hWire, hx, ↓reduceIte]
        rw [if_pos hc1]
        have hz : 5 * k + 1 - (5 * k + 1) = 0 := by omega
        rw [hz, hwalk_zero hx]
        omega
    have hconv : ∀ x₀ y₀,
        (∑ i ∈ Finset.range (3 * k),
          (step (f (x₀ + i) y₀) (f (x₀ + i + 1) y₀) + step (f (x₀ + 3 * k) (y₀ + i)) (f (x₀ + 3 * k) (y₀ + i + 1)) -
           step (f (x₀ + i) (y₀ + 3 * k)) (f (x₀ + i + 1) (y₀ + 3 * k)) - step (f x₀ (y₀ + i)) (f x₀ (y₀ + i + 1)))) =
        circ f x₀ (x₀ + 3 * k) y₀ (y₀ + 3 * k) := by
      intro x₀ y₀
      simp only [circ, hedge, vedge]
      have hx_eq : x₀ + 3 * k - x₀ = 3 * k := by omega
      have hy_eq : y₀ + 3 * k - y₀ = 3 * k := by omega
      rw [hx_eq, hy_eq]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    dsimp
    rw [hconv]
    rcases q with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have hi2 : i = 0 ∨ i = 1 := by omega
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
    · have ha : 0 * (4 * k) + k = k := by omega
      have hb : k + 3 * k = 4 * k := by omega
      rw [ha]
      simp only [circ]
      rw [hedge_one k k (by omega) (by omega) (fun _ _ => ⟨mesh_of_strips hk (Or.inr (Or.inl (le_refl _))), mesh_of_strips hk (Or.inr (Or.inl (le_refl _)))⟩)]
      rw [hedge_one k (k + 3 * k) (by omega) (by omega) (fun _ _ => ⟨mesh_of_strips hk (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))), mesh_of_strips hk (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))⟩)]
      rw [hvedge_out (k + 3 * k) k (by omega) (by omega) (Or.inr (by omega))]
      rw [hvedge_out k k (by omega) (by omega) (Or.inr (by omega))]
      have hq : ((⟨0, hi⟩ : Fin 2), (⟨0, hj⟩ : Fin 2)) = (0, 0) := rfl
      rw [hq]
      simp
    · have ha : 0 * (4 * k) + k = k := by omega
      have hb : 1 * (4 * k) + k = 5 * k := by omega
      have hc : k + 3 * k = 4 * k := by omega
      have hd : 5 * k + 3 * k = 8 * k := by omega
      rw [ha, hb]
      simp only [circ]
      rw [hedge_one k (5 * k) (by omega) (by omega) (fun _ _ => ⟨mesh_of_strips hk (Or.inr (Or.inr (Or.inl ⟨by omega, le_refl _⟩))), mesh_of_strips hk (Or.inr (Or.inr (Or.inl ⟨by omega, le_refl _⟩)))⟩)]
      rw [hedge_one k (5 * k + 3 * k) (by omega) (by omega) (fun _ _ => ⟨mesh_of_strips hk (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))), mesh_of_strips hk (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))⟩)]
      rw [hc, hd, hvedge_cut (4 * k) (le_refl _) (by omega)]
      rw [← hd, hvedge_out k (5 * k) (by omega) (by omega) (Or.inl (by omega))]
      have hif : ((⟨0, hi⟩ : Fin 2), (⟨1, hj⟩ : Fin 2)) = (0, 1) := rfl
      rw [hif]
      simp
    · have ha : 1 * (4 * k) + k = 5 * k := by omega
      have hb : 0 * (4 * k) + k = k := by omega
      rw [ha, hb]
      simp only [circ]
      rw [hedge_one (5 * k) k (by omega) (by omega) (fun _ _ => ⟨mesh_of_strips hk (Or.inr (Or.inl (le_refl _))), mesh_of_strips hk (Or.inr (Or.inl (le_refl _)))⟩)]
      rw [hedge_one (5 * k) (k + 3 * k) (by omega) (by omega) (fun _ _ => ⟨mesh_of_strips hk (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))), mesh_of_strips hk (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))⟩)]
      rw [hvedge_out (5 * k + 3 * k) k (by omega) (by omega) (Or.inr (by omega))]
      rw [hvedge_out (5 * k) k (by omega) (by omega) (Or.inr (by omega))]
      have hq : ((⟨1, hi⟩ : Fin 2), (⟨0, hj⟩ : Fin 2)) = (1, 0) := rfl
      rw [hq]
      simp
    · have ha : 1 * (4 * k) + k = 5 * k := by omega
      have hb : 5 * k + 3 * k = 8 * k := by omega
      rw [ha]
      simp only [circ]
      rw [hedge_one (5 * k) (5 * k) (by omega) (by omega) (fun _ _ => ⟨mesh_of_strips hk (Or.inr (Or.inr (Or.inl ⟨by omega, le_refl _⟩))), mesh_of_strips hk (Or.inr (Or.inr (Or.inl ⟨by omega, le_refl _⟩)))⟩)]
      rw [hedge_one (5 * k) (5 * k + 3 * k) (by omega) (by omega) (fun _ _ => ⟨mesh_of_strips hk (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))), mesh_of_strips hk (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))⟩)]
      rw [hvedge_out (5 * k + 3 * k) (5 * k) (by omega) (by omega) (Or.inl (by omega))]
      rw [hb, hvedge_cut (5 * k) (by omega) (le_refl _)]
      have hq : ((⟨1, hi⟩ : Fin 2), (⟨1, hj⟩ : Fin 2)) = (1, 1) := rfl
      rw [hq]
      simp

def hcVal (k : Nat) (a b : Int) : Int :=
  max (9 * (k : Int)) (max (9 * (k : Int) + 6 * a) (9 * (k : Int) - 6 * b))

def g1 (k : Nat) (a b : Int) (v : Nat) : Int :=
  let hc := hcVal k a b
  (hc - 4 * (k : Int)) + walk (12 * (k : Int) - hc) (3 * k) (v - 5 * k)

def g2 (k : Nat) (a b : Int) (u : Nat) : Int :=
  let hc := hcVal k a b
  12 * (k : Int) + walk (hc - 12 * (k : Int)) (3 * k) (u - k)

def g3 (k : Nat) (a b : Int) (v : Nat) : Int :=
  let hc := hcVal k a b
  if v ≤ k then 5 * (k : Int)
  else if b = 0 then 5 * (k : Int) + walk (hc - 12 * (k : Int)) (3 * k) (v - k)
  else
    let sb : Int := if 0 < b then 1 else -1
    (5 * (k : Int) - 6 * b + sb) + walk (hc - 12 * (k : Int) + 6 * b - sb) (3 * k - 1) (v - (k + 1))

def g4 (k : Nat) (a b : Int) (u : Nat) : Int :=
  let hc := hcVal k a b
  if u ≤ 5 * k then hc + (k : Int)
  else if a = 0 then (hc + (k : Int)) + walk (12 * (k : Int) - hc) (3 * k) (u - 5 * k)
  else
    let sa : Int := if 0 < a then 1 else -1
    (hc + (k : Int) - 6 * a + sa) + walk (12 * (k : Int) + 6 * a - hc - sa) (3 * k - 1) (u - (5 * k + 1))

def hTriple (k : Nat) (a b : Int) (u v : Nat) : Int :=
  if u ≤ k ∧ 5 * k < v ∧ v ≤ 8 * k then (u : Int) + 16 * (k : Int) - (v : Int)
  else if 1 ≤ u ∧ u ≤ k ∧ v = 5 * k then (u : Int) + 11 * (k : Int)
  else if k < u ∧ u ≤ 4 * k ∧ v = 5 * k then g2 k a b u
  else if k < u ∧ u ≤ 4 * k ∧ 4 * k ≤ v ∧ v < 5 * k then g2 k a b u - 6 * (k : Int) - (5 * (k : Int) - (v : Int))
  else if 4 * k ≤ u ∧ u ≤ 5 * k ∧ 5 * k ≤ v ∧ v ≤ 8 * k then g1 k a b v + (u : Int)
  else if 4 * k < u ∧ u ≤ 5 * k ∧ 4 * k ≤ v ∧ v < 5 * k then hcVal k a b + ((u : Int) - 4 * (k : Int)) - (5 * (k : Int) - (v : Int))
  else if 4 * k ≤ u ∧ u ≤ 5 * k ∧ k < v ∧ v ≤ 4 * k then
    g3 k a b v + ((u : Int) - 4 * (k : Int)) + (if 4 * k < u then 6 * (k : Int) else 0)
  else if 5 * k < u ∧ u ≤ 8 * k ∧ 4 * k ≤ v ∧ v ≤ 5 * k then g4 k a b u - (5 * (k : Int) - (v : Int))
  else (u : Int) + (v : Int)

lemma hcVal_mod_two (k : Nat) (a b : Int) : (hcVal k a b - 9 * (k : Int)) % 2 = 0 := by
  simp only [hcVal]
  rcases le_total (9 * (k : Int) + 6 * a) (9 * (k : Int) - 6 * b) with h1 | h1 <;>
  rcases le_total (9 * (k : Int)) (max (9 * (k : Int) + 6 * a) (9 * (k : Int) - 6 * b)) with h2 | h2 <;>
  omega

lemma hcVal_bounds (k : Nat) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int)) :
    9 * (k : Int) ≤ hcVal k a b ∧ hcVal k a b ≤ 15 * (k : Int) ∧
    9 * (k : Int) + 6 * a ≤ hcVal k a b ∧ hcVal k a b ≤ 15 * (k : Int) + 6 * a ∧
    9 * (k : Int) - 6 * b ≤ hcVal k a b ∧ hcVal k a b ≤ 15 * (k : Int) - 6 * b := by
  simp only [hcVal]
  omega

lemma g1_props (k : Nat) (hk : 0 < k) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int)) :
    let hc := hcVal k a b
    g1 k a b (5 * k) = hc - 4 * (k : Int) ∧
    g1 k a b (8 * k) = 8 * (k : Int) ∧
    (∀ v, 5 * k ≤ v → v < 8 * k → g1 k a b (v + 1) - g1 k a b v = 1 ∨ g1 k a b (v + 1) - g1 k a b v = -1) := by
  have hb := hcVal_bounds k a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hmod2 := hcVal_mod_two k a b
  refine ⟨?_, ?_, ?_⟩
  · simp only [g1, Nat.sub_self]
    rw [walk_zero _ _ (by omega)]
    ring
  · simp only [g1]
    have hlen : 8 * k - 5 * k = 3 * k := by omega
    rw [hlen, walk_end _ _ (by omega) (by omega) (by omega)]
    ring
  · intro v hv1 hv2
    simp only [g1]
    have heq : v + 1 - 5 * k = (v - 5 * k) + 1 := by omega
    rw [heq]
    have hws := walk_step (12 * (k : Int) - hcVal k a b) (3 * k) (v - 5 * k) (by omega) (by omega) (by omega) (by omega)
    omega

lemma g2_props (k : Nat) (hk : 0 < k) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int)) :
    g2 k a b k = 12 * (k : Int) ∧
    g2 k a b (4 * k) = hcVal k a b ∧
    (∀ u, k ≤ u → u < 4 * k → g2 k a b (u + 1) - g2 k a b u = 1 ∨ g2 k a b (u + 1) - g2 k a b u = -1) := by
  have hb := hcVal_bounds k a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hmod2 := hcVal_mod_two k a b
  refine ⟨?_, ?_, ?_⟩
  · simp only [g2, Nat.sub_self]
    rw [walk_zero _ _ (by omega)]
    ring
  · simp only [g2]
    have hlen : 4 * k - k = 3 * k := by omega
    rw [hlen, walk_end _ _ (by omega) (by omega) (by omega)]
    ring
  · intro u hu1 hu2
    simp only [g2]
    have heq : u + 1 - k = (u - k) + 1 := by omega
    rw [heq]
    have hws := walk_step (hcVal k a b - 12 * (k : Int)) (3 * k) (u - k) (by omega) (by omega) (by omega) (by omega)
    omega

lemma g3_props (k : Nat) (hk : 0 < k) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int)) :
    g3 k a b k = 5 * (k : Int) ∧
    g3 k a b (4 * k) = hcVal k a b - 7 * (k : Int) ∧
    (∀ v, k < v → v < 4 * k → g3 k a b (v + 1) - g3 k a b v = 1 ∨ g3 k a b (v + 1) - g3 k a b v = -1) ∧
    (∃ s : Int, (s = 1 ∨ s = -1) ∧ (g3 k a b (k + 1) - 5 * (k : Int) + 6 * b - s) % 3 = 0 ∧
      g3 k a b (k + 1) - 5 * (k : Int) + 6 * b = s) := by
  have hb := hcVal_bounds k a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hmod2 := hcVal_mod_two k a b
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [g3, le_refl, ↓reduceIte]
  · simp only [g3]
    have hnot : ¬(4 * k ≤ k) := by omega
    rw [if_neg hnot]
    split_ifs with hb0 hbp
    · have hlen : 4 * k - k = 3 * k := by omega
      rw [hlen, walk_end _ _ (by omega) (by omega) (by omega)]
      ring
    · have hlen : 4 * k - (k + 1) = 3 * k - 1 := by omega
      rw [hlen, walk_end _ _ (by omega) (by omega) (by omega)]; ring
    · have hlen : 4 * k - (k + 1) = 3 * k - 1 := by omega
      rw [hlen, walk_end _ _ (by omega) (by omega) (by omega)]; ring
  · intro v hv1 hv2
    simp only [g3]
    have hn1 : ¬(v ≤ k) := by omega
    have hn2 : ¬(v + 1 ≤ k) := by omega
    rw [if_neg hn1, if_neg hn2]
    split_ifs with hb0 hbp
    · have heq : v + 1 - k = (v - k) + 1 := by omega
      rw [heq]
      have hws := walk_step (hcVal k a b - 12 * (k : Int)) (3 * k) (v - k) (by omega) (by omega) (by omega) (by omega)
      omega
    · have heq : v + 1 - (k + 1) = (v - (k + 1)) + 1 := by omega
      rw [heq]
      have hws := walk_step (hcVal k a b - 12 * (k : Int) + 6 * b - 1) (3 * k - 1) (v - (k + 1)) (by omega) (by omega) (by omega) (by omega)
      omega
    · have heq : v + 1 - (k + 1) = (v - (k + 1)) + 1 := by omega
      rw [heq]
      have hws := walk_step (hcVal k a b - 12 * (k : Int) + 6 * b - -1) (3 * k - 1) (v - (k + 1)) (by omega) (by omega) (by omega) (by omega)
      omega
  · simp only [g3]
    have hn : ¬(k + 1 ≤ k) := by omega
    rw [if_neg hn]
    split_ifs with hb0 hbp
    · subst hb0
      have h10 : k + 1 - k = 1 := by omega
      rw [h10]
      have hws := walk_step (hcVal k a 0 - 12 * (k : Int)) (3 * k) 0 (by omega) (by omega) (by omega) (by omega)
      rw [walk_zero _ _ (by omega)] at hws
      simp only [Nat.zero_add] at hws
      rcases hws with hw | hw
      · exact ⟨1, Or.inl rfl, by omega, by omega⟩
      · exact ⟨-1, Or.inr rfl, by omega, by omega⟩
    · rw [Nat.sub_self, walk_zero _ _ (by omega)]
      exact ⟨1, Or.inl rfl, by omega, by omega⟩
    · rw [Nat.sub_self, walk_zero _ _ (by omega)]
      exact ⟨-1, Or.inr rfl, by omega, by omega⟩

lemma g4_props (k : Nat) (hk : 0 < k) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int)) :
    g4 k a b (5 * k) = hcVal k a b + (k : Int) ∧
    g4 k a b (8 * k) = 13 * (k : Int) ∧
    (∀ u, 5 * k < u → u < 8 * k → g4 k a b (u + 1) - g4 k a b u = 1 ∨ g4 k a b (u + 1) - g4 k a b u = -1) ∧
    (∃ s : Int, (s = 1 ∨ s = -1) ∧ (g4 k a b (5 * k + 1) - (hcVal k a b + (k : Int)) + 6 * a - s) % 3 = 0 ∧
      g4 k a b (5 * k + 1) - (hcVal k a b + (k : Int)) + 6 * a = s) := by
  have hb := hcVal_bounds k a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hmod2 := hcVal_mod_two k a b
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [g4, le_refl, ↓reduceIte]
  · simp only [g4]
    have hn : ¬(8 * k ≤ 5 * k) := by omega
    rw [if_neg hn]
    split_ifs with ha0 hap
    · have hlen : 8 * k - 5 * k = 3 * k := by omega
      rw [hlen, walk_end _ _ (by omega) (by omega) (by omega)]
      ring
    · have hlen : 8 * k - (5 * k + 1) = 3 * k - 1 := by omega
      rw [hlen, walk_end _ _ (by omega) (by omega) (by omega)]
      ring
    · have hlen : 8 * k - (5 * k + 1) = 3 * k - 1 := by omega
      rw [hlen, walk_end _ _ (by omega) (by omega) (by omega)]
      ring
  · intro u hu1 hu2
    simp only [g4]
    have hn1 : ¬(u ≤ 5 * k) := by omega
    have hn2 : ¬(u + 1 ≤ 5 * k) := by omega
    rw [if_neg hn1, if_neg hn2]
    split_ifs with ha0 hap
    · have heq : u + 1 - 5 * k = (u - 5 * k) + 1 := by omega
      rw [heq]
      have hws := walk_step (12 * (k : Int) - hcVal k a b) (3 * k) (u - 5 * k) (by omega) (by omega) (by omega) (by omega)
      omega
    · have heq : u + 1 - (5 * k + 1) = (u - (5 * k + 1)) + 1 := by omega
      rw [heq]
      have hws := walk_step (12 * (k : Int) + 6 * a - hcVal k a b - 1) (3 * k - 1) (u - (5 * k + 1)) (by omega) (by omega) (by omega) (by omega)
      omega
    · have heq : u + 1 - (5 * k + 1) = (u - (5 * k + 1)) + 1 := by omega
      rw [heq]
      have hws := walk_step (12 * (k : Int) + 6 * a - hcVal k a b - -1) (3 * k - 1) (u - (5 * k + 1)) (by omega) (by omega) (by omega) (by omega)
      omega
  · simp only [g4]
    have hn : ¬(5 * k + 1 ≤ 5 * k) := by omega
    rw [if_neg hn]
    split_ifs with ha0 hap
    · subst ha0
      have h10 : 5 * k + 1 - 5 * k = 1 := by omega
      rw [h10]
      have hws := walk_step (12 * (k : Int) - hcVal k 0 b) (3 * k) 0 (by omega) (by omega) (by omega) (by omega)
      rw [walk_zero _ _ (by omega)] at hws
      simp only [Nat.zero_add] at hws
      rcases hws with hw | hw
      · exact ⟨1, Or.inl rfl, by omega, by omega⟩
      · exact ⟨-1, Or.inr rfl, by omega, by omega⟩
    · rw [Nat.sub_self, walk_zero _ _ (by omega)]
      exact ⟨1, Or.inl rfl, by omega, by omega⟩
    · rw [Nat.sub_self, walk_zero _ _ (by omega)]
      exact ⟨-1, Or.inr rfl, by omega, by omega⟩

lemma hTriple_outer (k : Nat) (hk : 0 < k) (a b : Int) (u v : Nat)
    (h : v ≤ k ∨ 8 * k < v) :
    hTriple k a b u v = (u : Int) + (v : Int) := by
  rw [hTriple]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma hTriple_row8k (k : Nat) (hk : 0 < k) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int)) (u : Nat) :
    hTriple k a b u (8 * k) = (u : Int) + 8 * (k : Int) := by
  have hg1 := g1_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  by_cases h1 : u ≤ k
  · rw [hTriple, if_pos ⟨h1, by omega, le_refl _⟩]; omega
  · by_cases h5 : 4 * k ≤ u ∧ u ≤ 5 * k
    · rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos ⟨h5.1, h5.2, by omega, le_refl _⟩, hg1.2.1]; omega
    · rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega

lemma hTriple_row5k (k : Nat) (hk : 0 < k) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int)) (u : Nat) :
    hTriple k a b u (5 * k) =
      if u = 0 then 5 * (k : Int)
      else if u ≤ k then (u : Int) + 11 * (k : Int)
      else if u ≤ 4 * k then g2 k a b u
      else if u ≤ 5 * k then hcVal k a b + ((u : Int) - 4 * (k : Int))
      else if u ≤ 8 * k then g4 k a b u
      else (u : Int) + 5 * (k : Int) := by
  have hg1 := g1_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  by_cases h0 : u = 0
  · subst h0
    rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    omega
  · by_cases h1 : u ≤ k
    · rw [hTriple, if_neg (by omega), if_pos ⟨by omega, h1, rfl⟩,
          if_neg h0, if_pos h1]
    · by_cases h4 : u ≤ 4 * k
      · rw [hTriple, if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, h4, rfl⟩,
            if_neg h0, if_neg h1, if_pos h4]
      · by_cases h5 : u ≤ 5 * k
        · rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_pos ⟨by omega, h5, le_refl _, by omega⟩,
              if_neg h0, if_neg h1, if_neg h4, if_pos h5, hg1.1]
          omega
        · by_cases h8 : u ≤ 8 * k
          · rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_pos ⟨by omega, h8, by omega, le_refl _⟩,
                if_neg h0, if_neg h1, if_neg h4, if_neg h5, if_pos h8]
            omega
          · rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_neg h0, if_neg h1, if_neg h4, if_neg h5, if_neg h8]
            omega

lemma hTriple_band45 (k : Nat) (hk : 0 < k) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int))
    {u v : Nat} (hv1 : 4 * k ≤ v) (hv2 : v < 5 * k) :
    hTriple k a b u v =
      if u ≤ k then (u : Int) + (v : Int)
      else if u ≤ 4 * k then g2 k a b u - 6 * (k : Int) - (5 * (k : Int) - (v : Int))
      else if u ≤ 5 * k then hcVal k a b + ((u : Int) - 4 * (k : Int)) - (5 * (k : Int) - (v : Int))
      else if u ≤ 8 * k then g4 k a b u - (5 * (k : Int) - (v : Int))
      else (u : Int) + (v : Int) := by
  by_cases h1 : u ≤ k
  · rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1]
  · by_cases h4 : u ≤ 4 * k
    · rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos ⟨by omega, h4, hv1, hv2⟩, if_neg h1, if_pos h4]
    · by_cases h5 : u ≤ 5 * k
      · rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_pos ⟨by omega, h5, hv1, hv2⟩, if_neg h1, if_neg h4, if_pos h5]
      · by_cases h8 : u ≤ 8 * k
        · rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_pos ⟨by omega, h8, hv1, by omega⟩, if_neg h1, if_neg h4, if_neg h5, if_pos h8]
        · rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg h1, if_neg h4, if_neg h5, if_neg h8]

lemma hTriple_col0 (k : Nat) (hk : 0 < k) (v : Nat) :
    hTriple k a b 0 v =
      if 5 * k < v ∧ v ≤ 8 * k then 16 * (k : Int) - (v : Int) else (v : Int) := by
  by_cases h58 : 5 * k < v ∧ v ≤ 8 * k
  · rw [hTriple, if_pos ⟨Nat.zero_le _, h58⟩, if_pos h58]; omega
  · rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h58]; omega

lemma hTriple_col_le_k (k : Nat) (hk : 0 < k) {u : Nat} (hu0 : 0 < u) (huk : u ≤ k) (v : Nat) :
    hTriple k a b u v =
      if 5 * k < v ∧ v ≤ 8 * k then (u : Int) + 16 * (k : Int) - (v : Int)
      else if v = 5 * k then (u : Int) + 11 * (k : Int)
      else (u : Int) + (v : Int) := by
  by_cases h58 : 5 * k < v ∧ v ≤ 8 * k
  · rw [hTriple, if_pos ⟨huk, h58⟩, if_pos h58]
  · by_cases h5 : v = 5 * k
    · rw [hTriple, if_neg (by omega), if_pos ⟨hu0, huk, h5⟩, if_neg h58, if_pos h5]
    · rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h58, if_neg h5]

lemma hTriple_col4k (k : Nat) (hk : 0 < k) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int)) (v : Nat) :
    hTriple k a b (4 * k) v =
      if 5 * k ≤ v ∧ v ≤ 8 * k then g1 k a b v + 4 * (k : Int)
      else if 4 * k ≤ v ∧ v < 5 * k then hcVal k a b - 6 * (k : Int) - (5 * (k : Int) - (v : Int))
      else if k < v ∧ v ≤ 4 * k then g3 k a b v
      else 4 * (k : Int) + (v : Int) := by
  have hg1 := g1_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hg2 := g2_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hg3 := g3_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  by_cases h58 : 5 * k ≤ v ∧ v ≤ 8 * k
  · rw [if_pos h58]
    by_cases hv5 : v = 5 * k
    · subst hv5
      rw [hTriple, if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, le_refl _, rfl⟩,
          hg2.2.1, hg1.1]
      ring
    · rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos ⟨le_refl _, by omega, h58⟩]
      omega
  · by_cases h45 : 4 * k ≤ v ∧ v < 5 * k
    · rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos ⟨by omega, le_refl _, h45⟩, if_neg h58, if_pos h45, hg2.2.1]
    · by_cases hk4 : k < v ∧ v ≤ 4 * k
      · rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_pos ⟨le_refl _, by omega, hk4⟩,
            if_neg h58, if_neg h45, if_pos hk4, if_neg (lt_irrefl _)]
        omega
      · rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg h58, if_neg h45, if_neg hk4]
        omega

lemma hTriple_col_45 (k : Nat) (hk : 0 < k) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int))
    {u : Nat} (hu1 : 4 * k < u) (hu2 : u ≤ 5 * k) (v : Nat) :
    hTriple k a b u v =
      if 5 * k ≤ v ∧ v ≤ 8 * k then g1 k a b v + (u : Int)
      else if 4 * k ≤ v ∧ v < 5 * k then hcVal k a b + ((u : Int) - 4 * (k : Int)) - (5 * (k : Int) - (v : Int))
      else if k < v ∧ v ≤ 4 * k then g3 k a b v + ((u : Int) - 4 * (k : Int)) + 6 * (k : Int)
      else (u : Int) + (v : Int) := by
  by_cases h58 : 5 * k ≤ v ∧ v ≤ 8 * k
  · rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos ⟨by omega, hu2, h58⟩, if_pos h58]
  · by_cases h45 : 4 * k ≤ v ∧ v < 5 * k
    · rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos ⟨hu1, hu2, h45⟩, if_neg h58, if_pos h45]
    · by_cases hk4 : k < v ∧ v ≤ 4 * k
      · rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, hu2, hk4⟩,
            if_neg h58, if_neg h45, if_pos hk4, if_pos hu1]
      · rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg h58, if_neg h45, if_neg hk4]

lemma hTriple_col_ge8k (k : Nat) (hk : 0 < k) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int))
    {u : Nat} (hu : 8 * k ≤ u) (v : Nat) :
    hTriple k a b u v = (u : Int) + (v : Int) := by
  have hg4 := g4_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  by_cases h8 : u = 8 * k ∧ 4 * k ≤ v ∧ v ≤ 5 * k
  · rcases h8 with ⟨rfl, hv4, hv5⟩
    rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos ⟨by omega, le_refl _, hv4, hv5⟩, hg4.2.1]
    omega
  · rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma hTriple_horiz (k : Nat) (hk : 0 < k) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int))
    (u v : Nat) (hu9 : u < 9 * k) (hv9 : v ≤ 9 * k) (hmu : mesh k u v) (hmu1 : mesh k (u + 1) v) :
    ∃ s : Int, (s = 1 ∨ s = -1) ∧ (hTriple k a b (u + 1) v - hTriple k a b u v - s) % 3 = 0 ∧
      (v = 0 ∨ v = 9 * k → hTriple k a b (u + 1) v - hTriple k a b u v = 1) := by
  have hg1 := g1_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hg2 := g2_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hg4 := g4_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  by_cases hvb : v = 0 ∨ v = 9 * k
  · refine ⟨1, Or.inl rfl, ?_, fun _ => ?_⟩
    all_goals
      rw [hTriple_outer k hk a b u v (by rcases hvb with rfl | rfl <;> omega),
          hTriple_outer k hk a b (u + 1) v (by rcases hvb with rfl | rfl <;> omega)]
      omega
  · have hv58 : (5 * k < v ∧ v < 8 * k) ∨ v = 8 * k ∨ v = 5 * k ∨ (4 * k ≤ v ∧ v < 5 * k) ∨
        (k < v ∧ v < 4 * k) ∨ (0 < v ∧ v ≤ k) ∨ (8 * k < v ∧ v < 9 * k) := by omega
    rcases hv58 with ⟨hv5, hv8⟩ | rfl | rfl | ⟨hv4, hv5⟩ | ⟨hvk, hv4⟩ | ⟨hv0, hvk⟩ | ⟨hv8, hv9'⟩
    · have hu1 := mesh_not_interior_x hk hv5 hv8 hmu
      have hu2 := mesh_not_interior_x hk hv5 hv8 hmu1
      have hcase : u + 1 ≤ k ∨ (4 * k ≤ u ∧ u + 1 ≤ 5 * k) ∨ 8 * k ≤ u := by omega
      refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
      rcases hcase with hc | ⟨hc1, hc2⟩ | hc
      · have h1 : hTriple k a b u v = (u : Int) + 16 * (k : Int) - (v : Int) := by
          rw [hTriple, if_pos ⟨by omega, hv5, by omega⟩]
        have h2 : hTriple k a b (u + 1) v = ((u + 1 : Nat) : Int) + 16 * (k : Int) - (v : Int) := by
          rw [hTriple, if_pos ⟨hc, hv5, by omega⟩]
        rw [h1, h2]; omega
      · have h1 : hTriple k a b u v = g1 k a b v + (u : Int) := by
          rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_pos ⟨hc1, by omega, by omega, by omega⟩]
        have h2 : hTriple k a b (u + 1) v = g1 k a b v + ((u + 1 : Nat) : Int) := by
          rw [hTriple, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_pos ⟨by omega, hc2, by omega, by omega⟩]
        rw [h1, h2]; omega
      · rw [hTriple_col_ge8k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hc,
            hTriple_col_ge8k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega)]
        omega
    · refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
      rw [hTriple_row8k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 u,
          hTriple_row8k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (u + 1)]
      omega
    · have hcases : u = 0 ∨ (0 < u ∧ u < k) ∨ u = k ∨ (k < u ∧ u < 4 * k) ∨ u = 4 * k ∨
          (4 * k < u ∧ u < 5 * k) ∨ u = 5 * k ∨ (5 * k < u ∧ u < 8 * k) ∨ u = 8 * k ∨ 8 * k < u := by omega
      rcases hcases with rfl | ⟨hu0, huk⟩ | huk_eq | ⟨huk, hu4k⟩ | rfl | ⟨hu4k, hu5k⟩ | rfl | ⟨hu5k, hu8k⟩ | rfl | hu8k
      · have h1 : hTriple k a b 0 (5 * k) = 5 * (k : Int) := by
          rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 0, ite_eq_left rfl]
        have h2 : hTriple k a b 1 (5 * k) = 1 + 11 * (k : Int) := by
          rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 1,
              ite_eq_right (by omega), ite_eq_left (by omega)]
          omega
        refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
        rw [h1, h2]; omega
      · have h1 : hTriple k a b u (5 * k) = (u : Int) + 11 * (k : Int) := by
          rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 u,
              ite_eq_right (by omega), ite_eq_left (by omega)]
        have h2 : hTriple k a b (u + 1) (5 * k) = ((u + 1 : Nat) : Int) + 11 * (k : Int) := by
          rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (u + 1),
              ite_eq_right (by omega), ite_eq_left (by omega)]
        refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
        rw [h1, h2]; omega
      · rw [huk_eq]
        have h1 : hTriple k a b k (5 * k) = g2 k a b k := by
          rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 k,
              ite_eq_right (by omega), ite_eq_left (le_refl _), hg2.1]
          omega
        have h2 : hTriple k a b (k + 1) (5 * k) = g2 k a b (k + 1) := by
          rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (k + 1),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        have hws := hg2.2.2 k (le_refl _) (by omega)
        rcases hws with hs | hs
        · refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
          rw [h1, h2]; omega
        · refine ⟨-1, Or.inr rfl, ?_, fun h => absurd h hvb⟩
          rw [h1, h2]; omega
      · have h1 : hTriple k a b u (5 * k) = g2 k a b u := by
          rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 u,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        have h2 : hTriple k a b (u + 1) (5 * k) = g2 k a b (u + 1) := by
          rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (u + 1),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        have hws := hg2.2.2 u (by omega) hu4k
        rcases hws with hs | hs
        · refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
          rw [h1, h2]; omega
        · refine ⟨-1, Or.inr rfl, ?_, fun h => absurd h hvb⟩
          rw [h1, h2]; omega
      · have h1 : hTriple k a b (4 * k) (5 * k) = hcVal k a b := by
          rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (4 * k),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (le_refl _), hg2.2.1]
        have h2 : hTriple k a b (4 * k + 1) (5 * k) = hcVal k a b + 1 := by
          rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (4 * k + 1),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          omega
        refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
        rw [h1, h2]; omega
      · have h1 : hTriple k a b u (5 * k) = hcVal k a b + ((u : Int) - 4 * (k : Int)) := by
          rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 u,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        have h2 : hTriple k a b (u + 1) (5 * k) = hcVal k a b + (((u + 1 : Nat) : Int) - 4 * (k : Int)) := by
          rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (u + 1),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
        rw [h1, h2]; omega
      · have h1 : hTriple k a b (5 * k) (5 * k) = hcVal k a b + (k : Int) := by
          rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (5 * k),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (le_refl _)]
          omega
        have h2 : hTriple k a b (5 * k + 1) (5 * k) = g4 k a b (5 * k + 1) := by
          rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (5 * k + 1),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left (by omega)]
        rcases hg4.2.2.2 with ⟨s, hs, hmod, _⟩
        refine ⟨s, hs, ?_, fun h => absurd h hvb⟩
        rw [h1, h2]; omega
      · have h1 : hTriple k a b u (5 * k) = g4 k a b u := by
          rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 u,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left (by omega)]
        have h2 : hTriple k a b (u + 1) (5 * k) = g4 k a b (u + 1) := by
          rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (u + 1),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left (by omega)]
        have hws := hg4.2.2.1 u hu5k hu8k
        rcases hws with hs | hs
        · refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
          rw [h1, h2]; omega
        · refine ⟨-1, Or.inr rfl, ?_, fun h => absurd h hvb⟩
          rw [h1, h2]; omega
      · have h1 : hTriple k a b (8 * k) (5 * k) = 13 * (k : Int) := by
          rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (8 * k),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left (le_refl _), hg4.2.1]
        have h2 : hTriple k a b (8 * k + 1) (5 * k) = ((8 * k + 1 : Nat) : Int) + 5 * (k : Int) := by
          rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (8 * k + 1),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega)]
        refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
        rw [h1, h2]; omega
      · have h1 : hTriple k a b u (5 * k) = (u : Int) + 5 * (k : Int) := by
          rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 u,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega)]
        have h2 : hTriple k a b (u + 1) (5 * k) = ((u + 1 : Nat) : Int) + 5 * (k : Int) := by
          rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (u + 1),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega)]
        refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
        rw [h1, h2]; omega
    · have hcases : u < k ∨ u = k ∨ (k < u ∧ u < 4 * k) ∨ u = 4 * k ∨
          (4 * k < u ∧ u < 5 * k) ∨ u = 5 * k ∨ (5 * k < u ∧ u < 8 * k) ∨ u = 8 * k ∨ 8 * k < u := by omega
      rcases hcases with huk | huk_eq | ⟨huk, hu4k⟩ | rfl | ⟨hu4k, hu5k⟩ | rfl | ⟨hu5k, hu8k⟩ | rfl | hu8k
      · have h1 : hTriple k a b u v = (u : Int) + (v : Int) := by
          rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hv4 hv5, ite_eq_left (by omega)]
        have h2 : hTriple k a b (u + 1) v = ((u + 1 : Nat) : Int) + (v : Int) := by
          rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hv4 hv5, ite_eq_left (by omega)]
        refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
        rw [h1, h2]; omega
      · rw [huk_eq]
        have h1 : hTriple k a b k v = g2 k a b k - 6 * (k : Int) - (5 * (k : Int) - (v : Int)) := by
          rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hv4 hv5, ite_eq_left (le_refl _), hg2.1]
          omega
        have h2 : hTriple k a b (k + 1) v = g2 k a b (k + 1) - 6 * (k : Int) - (5 * (k : Int) - (v : Int)) := by
          rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hv4 hv5,
              ite_eq_right (by omega), ite_eq_left (by omega)]
        have hws := hg2.2.2 k (le_refl _) (by omega)
        rcases hws with hs | hs
        · refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
          rw [h1, h2]; omega
        · refine ⟨-1, Or.inr rfl, ?_, fun h => absurd h hvb⟩
          rw [h1, h2]; omega
      · have h1 : hTriple k a b u v = g2 k a b u - 6 * (k : Int) - (5 * (k : Int) - (v : Int)) := by
          rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hv4 hv5,
              ite_eq_right (by omega), ite_eq_left (by omega)]
        have h2 : hTriple k a b (u + 1) v = g2 k a b (u + 1) - 6 * (k : Int) - (5 * (k : Int) - (v : Int)) := by
          rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hv4 hv5,
              ite_eq_right (by omega), ite_eq_left (by omega)]
        have hws := hg2.2.2 u (by omega) hu4k
        rcases hws with hs | hs
        · refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
          rw [h1, h2]; omega
        · refine ⟨-1, Or.inr rfl, ?_, fun h => absurd h hvb⟩
          rw [h1, h2]; omega
      · have h1 : hTriple k a b (4 * k) v = hcVal k a b - 6 * (k : Int) - (5 * (k : Int) - (v : Int)) := by
          rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hv4 hv5,
              ite_eq_right (by omega), ite_eq_left (le_refl _), hg2.2.1]
        have h2 : hTriple k a b (4 * k + 1) v = hcVal k a b + 1 - (5 * (k : Int) - (v : Int)) := by
          rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hv4 hv5,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          omega
        refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
        rw [h1, h2]; omega
      · have h1 : hTriple k a b u v = hcVal k a b + ((u : Int) - 4 * (k : Int)) - (5 * (k : Int) - (v : Int)) := by
          rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hv4 hv5,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        have h2 : hTriple k a b (u + 1) v = hcVal k a b + (((u + 1 : Nat) : Int) - 4 * (k : Int)) - (5 * (k : Int) - (v : Int)) := by
          rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hv4 hv5,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
        rw [h1, h2]; omega
      · have h1 : hTriple k a b (5 * k) v = hcVal k a b + (k : Int) - (5 * (k : Int) - (v : Int)) := by
          rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hv4 hv5,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (le_refl _)]
          omega
        have h2 : hTriple k a b (5 * k + 1) v = g4 k a b (5 * k + 1) - (5 * (k : Int) - (v : Int)) := by
          rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hv4 hv5,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rcases hg4.2.2.2 with ⟨s, hs, hmod, _⟩
        refine ⟨s, hs, ?_, fun h => absurd h hvb⟩
        rw [h1, h2]; omega
      · have h1 : hTriple k a b u v = g4 k a b u - (5 * (k : Int) - (v : Int)) := by
          rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hv4 hv5,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        have h2 : hTriple k a b (u + 1) v = g4 k a b (u + 1) - (5 * (k : Int) - (v : Int)) := by
          rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hv4 hv5,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        have hws := hg4.2.2.1 u hu5k hu8k
        rcases hws with hs | hs
        · refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
          rw [h1, h2]; omega
        · refine ⟨-1, Or.inr rfl, ?_, fun h => absurd h hvb⟩
          rw [h1, h2]; omega
      · have h1 : hTriple k a b (8 * k) v = 8 * (k : Int) + (v : Int) := by
          rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hv4 hv5,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_left (le_refl _), hg4.2.1]
          omega
        have h2 : hTriple k a b (8 * k + 1) v = ((8 * k + 1 : Nat) : Int) + (v : Int) := by
          rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hv4 hv5,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
        rw [h1, h2]; omega
      · have h1 : hTriple k a b u v = (u : Int) + (v : Int) := by
          rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hv4 hv5,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have h2 : hTriple k a b (u + 1) v = ((u + 1 : Nat) : Int) + (v : Int) := by
          rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hv4 hv5,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
        rw [h1, h2]; omega
    · have hmodv : ¬(v % (4 * k) ≤ k) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hu2 : (u + 1 ≤ k) ∨ (4 * k ≤ u ∧ u + 1 ≤ 5 * k) ∨ (8 * k ≤ u) := by
        rcases hmu with hu | hv
        · rcases hmu1 with hu' | hv'
          · by_contra hbad
            have h1 : (k < u ∧ u < 4 * k) ∨ (5 * k < u ∧ u < 8 * k) ∨ u = k ∨ u = 5 * k := by omega
            rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | rfl | rfl
            · rw [Nat.mod_eq_of_lt (by omega)] at hu; omega
            · have hx : u = 4 * k + (u - 4 * k) := by omega
              rw [hx, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hu; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hu'; omega
            · have hx : 5 * k + 1 = 4 * k + (k + 1) := by omega
              rw [hx, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hu'; omega
          · exact absurd hv' hmodv
        · exact absurd hv hmodv
      refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
      rcases hu2 with hc | ⟨hu4, hu5⟩ | hc
      · rw [hTriple_col_le_k k hk (by omega) (by omega) v]
        by_cases hu0 : u = 0
        · subst hu0; rw [hTriple_col0 k hk v]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          omega
        · rw [hTriple_col_le_k k hk (by omega) (by omega) v]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          omega
      · by_cases hu4e : u = 4 * k
        · subst hu4e
          have h1 : hTriple k a b (4 * k) v = g3 k a b v := by
            rw [hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 v,
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          have h2 : hTriple k a b (4 * k + 1) v = g3 k a b v + 1 + 6 * (k : Int) := by
            rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega) (by omega) v,
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
            omega
          rw [h1, h2]; omega
        · have h1 : hTriple k a b u v = g3 k a b v + ((u : Int) - 4 * (k : Int)) + 6 * (k : Int) := by
            rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega) (by omega) v,
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          have h2 : hTriple k a b (u + 1) v = g3 k a b v + (((u + 1 : Nat) : Int) - 4 * (k : Int)) + 6 * (k : Int) := by
            rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega) (by omega) v,
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          rw [h1, h2]; omega
      · rw [hTriple_col_ge8k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hc,
            hTriple_col_ge8k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega)]
        omega
    · refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
      rw [hTriple_outer k hk a b u v (Or.inl hvk), hTriple_outer k hk a b (u + 1) v (Or.inl hvk)]
      omega
    · refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hvb⟩
      rw [hTriple_outer k hk a b u v (Or.inr hv8), hTriple_outer k hk a b (u + 1) v (Or.inr hv8)]
      omega

lemma hTriple_vert_col4k (k : Nat) (hk : 0 < k) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int))
    (v : Nat) :
    ∃ s : Int, (s = 1 ∨ s = -1) ∧
      (hTriple k a b (4 * k) (v + 1) - hTriple k a b (4 * k) v - s) % 3 = 0 := by
  have hg1 := g1_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hg3 := g3_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hvc : v < k ∨ v = k ∨ (k < v ∧ v < 4 * k - 1) ∨ v = 4 * k - 1 ∨
      (4 * k ≤ v ∧ v < 5 * k - 1) ∨ v = 5 * k - 1 ∨ (5 * k ≤ v ∧ v < 8 * k) ∨
      v = 8 * k ∨ 8 * k < v := by omega
  rcases hvc with hvk | hvk_eq | ⟨hvk, hv4⟩ | rfl | ⟨hv4, hv5⟩ | rfl | ⟨hv5, hv8⟩ | rfl | hv8
  · have h1 : hTriple k a b (4 * k) v = 4 * (k : Int) + (v : Int) := by
      rw [hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 v,
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have h2 : hTriple k a b (4 * k) (v + 1) = 4 * (k : Int) + ((v + 1 : Nat) : Int) := by
      rw [hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (v + 1),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [h1, h2]; omega
  · rw [hvk_eq]
    have h1 : hTriple k a b (4 * k) k = 5 * (k : Int) := by
      rw [hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 k,
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
    have h2 : hTriple k a b (4 * k) (k + 1) = g3 k a b (k + 1) := by
      rw [hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (k + 1),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    rcases hg3.2.2.2 with ⟨s, hs, hmod, _⟩
    refine ⟨s, hs, ?_⟩
    rw [h1, h2]; omega
  · have h1 : hTriple k a b (4 * k) v = g3 k a b v := by
      rw [hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 v,
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have h2 : hTriple k a b (4 * k) (v + 1) = g3 k a b (v + 1) := by
      rw [hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (v + 1),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have hws := hg3.2.2.1 v hvk (by omega)
    rcases hws with hs | hs
    · exact ⟨1, Or.inl rfl, by rw [h1, h2]; omega⟩
    · exact ⟨-1, Or.inr rfl, by rw [h1, h2]; omega⟩
  · have h1 : hTriple k a b (4 * k) (4 * k - 1) = g3 k a b (4 * k - 1) := by
      rw [hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (4 * k - 1),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have h2 : hTriple k a b (4 * k) (4 * k) = g3 k a b (4 * k) := by
      rw [hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (4 * k),
          ite_eq_right (by omega), ite_eq_left (by omega), hg3.2.1]
      omega
    have hws := hg3.2.2.1 (4 * k - 1) (by omega) (by omega)
    rw [show 4 * k - 1 + 1 = 4 * k by omega] at hws
    rw [show 4 * k - 1 + 1 = 4 * k by omega, h1, h2]
    rcases hws with hs | hs
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  · have h1 : hTriple k a b (4 * k) v = hcVal k a b - 6 * (k : Int) - (5 * (k : Int) - (v : Int)) := by
      rw [hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 v,
          ite_eq_right (by omega), ite_eq_left (by omega)]
    have h2 : hTriple k a b (4 * k) (v + 1) = hcVal k a b - 6 * (k : Int) - (5 * (k : Int) - ((v + 1 : Nat) : Int)) := by
      rw [hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (v + 1),
          ite_eq_right (by omega), ite_eq_left (by omega)]
    exact ⟨1, Or.inl rfl, by rw [h1, h2]; omega⟩
  · have h1 : hTriple k a b (4 * k) (5 * k - 1) = hcVal k a b - 6 * (k : Int) - 1 := by
      rw [hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (5 * k - 1),
          ite_eq_right (by omega), ite_eq_left (by omega)]
      omega
    have h2 : hTriple k a b (4 * k) (5 * k) = hcVal k a b := by
      rw [hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (5 * k),
          ite_eq_left (by omega), hg1.1]
      ring
    rw [show 5 * k - 1 + 1 = 5 * k by omega, h1, h2]
    exact ⟨1, Or.inl rfl, by omega⟩
  · have h1 : hTriple k a b (4 * k) v = g1 k a b v + 4 * (k : Int) := by
      rw [hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 v, ite_eq_left (by omega)]
    have h2 : hTriple k a b (4 * k) (v + 1) = g1 k a b (v + 1) + 4 * (k : Int) := by
      rw [hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (v + 1), ite_eq_left (by omega)]
    have hws := hg1.2.2 v hv5 hv8
    rcases hws with hs | hs
    · exact ⟨1, Or.inl rfl, by rw [h1, h2]; omega⟩
    · exact ⟨-1, Or.inr rfl, by rw [h1, h2]; omega⟩
  · have h1 : hTriple k a b (4 * k) (8 * k) = 12 * (k : Int) := by
      rw [hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (8 * k),
          ite_eq_left (by omega), hg1.2.1]
      ring
    have h2 : hTriple k a b (4 * k) (8 * k + 1) = 4 * (k : Int) + ((8 * k + 1 : Nat) : Int) := by
      rw [hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (8 * k + 1),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨1, Or.inl rfl, by rw [h1, h2]; omega⟩
  · have h1 : hTriple k a b (4 * k) v = 4 * (k : Int) + (v : Int) := by
      rw [hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 v,
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have h2 : hTriple k a b (4 * k) (v + 1) = 4 * (k : Int) + ((v + 1 : Nat) : Int) := by
      rw [hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (v + 1),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨1, Or.inl rfl, by rw [h1, h2]; omega⟩

lemma hTriple_vert_col45 (k : Nat) (hk : 0 < k) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int))
    {u : Nat} (hu4gt : 4 * k < u) (hu5k : u ≤ 5 * k) (v : Nat) :
    ∃ s : Int, (s = 1 ∨ s = -1) ∧
      (hTriple k a b u (v + 1) - hTriple k a b u v - s) % 3 = 0 := by
  have hg1 := g1_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hg3 := g3_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hvc : v < k ∨ v = k ∨ (k < v ∧ v < 4 * k - 1) ∨ v = 4 * k - 1 ∨
      (4 * k ≤ v ∧ v < 5 * k - 1) ∨ v = 5 * k - 1 ∨ (5 * k ≤ v ∧ v < 8 * k) ∨
      v = 8 * k ∨ 8 * k < v := by omega
  rcases hvc with hvk | hvk_eq | ⟨hvk, hv4⟩ | rfl | ⟨hv4, hv5⟩ | rfl | ⟨hv5, hv8⟩ | rfl | hv8
  · have h1 : hTriple k a b u v = (u : Int) + (v : Int) := by
      rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hu4gt hu5k v,
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have h2 : hTriple k a b u (v + 1) = (u : Int) + ((v + 1 : Nat) : Int) := by
      rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hu4gt hu5k (v + 1),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨1, Or.inl rfl, by rw [h1, h2]; omega⟩
  · rw [hvk_eq]
    have h1 : hTriple k a b u k = (u : Int) + (k : Int) := by
      rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hu4gt hu5k k,
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have h2 : hTriple k a b u (k + 1) = g3 k a b (k + 1) + ((u : Int) - 4 * (k : Int)) + 6 * (k : Int) := by
      rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hu4gt hu5k (k + 1),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    rcases hg3.2.2.2 with ⟨s, hs, hmod, _⟩
    exact ⟨s, hs, by rw [h1, h2]; omega⟩
  · have h1 : hTriple k a b u v = g3 k a b v + ((u : Int) - 4 * (k : Int)) + 6 * (k : Int) := by
      rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hu4gt hu5k v,
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have h2 : hTriple k a b u (v + 1) = g3 k a b (v + 1) + ((u : Int) - 4 * (k : Int)) + 6 * (k : Int) := by
      rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hu4gt hu5k (v + 1),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have hws := hg3.2.2.1 v hvk (by omega)
    rcases hws with hs | hs
    · exact ⟨1, Or.inl rfl, by rw [h1, h2]; omega⟩
    · exact ⟨-1, Or.inr rfl, by rw [h1, h2]; omega⟩
  · have h1 : hTriple k a b u (4 * k - 1) = g3 k a b (4 * k - 1) + ((u : Int) - 4 * (k : Int)) + 6 * (k : Int) := by
      rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hu4gt hu5k (4 * k - 1),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have h2 : hTriple k a b u (4 * k) = g3 k a b (4 * k) + ((u : Int) - 4 * (k : Int)) + 6 * (k : Int) := by
      rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hu4gt hu5k (4 * k),
          ite_eq_right (by omega), ite_eq_left (by omega), hg3.2.1]
      omega
    have hws := hg3.2.2.1 (4 * k - 1) (by omega) (by omega)
    rw [show 4 * k - 1 + 1 = 4 * k by omega] at hws
    rw [show 4 * k - 1 + 1 = 4 * k by omega, h1, h2]
    rcases hws with hs | hs
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  · have h1 : hTriple k a b u v = hcVal k a b + ((u : Int) - 4 * (k : Int)) - (5 * (k : Int) - (v : Int)) := by
      rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hu4gt hu5k v,
          ite_eq_right (by omega), ite_eq_left (by omega)]
    have h2 : hTriple k a b u (v + 1) = hcVal k a b + ((u : Int) - 4 * (k : Int)) - (5 * (k : Int) - ((v + 1 : Nat) : Int)) := by
      rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hu4gt hu5k (v + 1),
          ite_eq_right (by omega), ite_eq_left (by omega)]
    exact ⟨1, Or.inl rfl, by rw [h1, h2]; omega⟩
  · have h1 : hTriple k a b u (5 * k - 1) = hcVal k a b + ((u : Int) - 4 * (k : Int)) - 1 := by
      rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hu4gt hu5k (5 * k - 1),
          ite_eq_right (by omega), ite_eq_left (by omega)]
      omega
    have h2 : hTriple k a b u (5 * k) = hcVal k a b - 4 * (k : Int) + (u : Int) := by
      rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hu4gt hu5k (5 * k),
          ite_eq_left (by omega), hg1.1]
    rw [show 5 * k - 1 + 1 = 5 * k by omega, h1, h2]
    exact ⟨1, Or.inl rfl, by omega⟩
  · have h1 : hTriple k a b u v = g1 k a b v + (u : Int) := by
      rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hu4gt hu5k v, ite_eq_left (by omega)]
    have h2 : hTriple k a b u (v + 1) = g1 k a b (v + 1) + (u : Int) := by
      rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hu4gt hu5k (v + 1), ite_eq_left (by omega)]
    have hws := hg1.2.2 v hv5 hv8
    rcases hws with hs | hs
    · exact ⟨1, Or.inl rfl, by rw [h1, h2]; omega⟩
    · exact ⟨-1, Or.inr rfl, by rw [h1, h2]; omega⟩
  · have h1 : hTriple k a b u (8 * k) = 8 * (k : Int) + (u : Int) := by
      rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hu4gt hu5k (8 * k),
          ite_eq_left (by omega), hg1.2.1]
    have h2 : hTriple k a b u (8 * k + 1) = (u : Int) + ((8 * k + 1 : Nat) : Int) := by
      rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hu4gt hu5k (8 * k + 1),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨1, Or.inl rfl, by rw [h1, h2]; omega⟩
  · have h1 : hTriple k a b u v = (u : Int) + (v : Int) := by
      rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hu4gt hu5k v,
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have h2 : hTriple k a b u (v + 1) = (u : Int) + ((v + 1 : Nat) : Int) := by
      rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hu4gt hu5k (v + 1),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨1, Or.inl rfl, by rw [h1, h2]; omega⟩

lemma hTriple_vert (k : Nat) (hk : 0 < k) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int))
    (u v : Nat) (hu9 : u ≤ 9 * k) (hv9 : v < 9 * k) (hmu : mesh k u v) (hmu1 : mesh k u (v + 1)) :
    ∃ s : Int, (s = 1 ∨ s = -1) ∧ (hTriple k a b u (v + 1) - hTriple k a b u v - s) % 3 = 0 ∧
      (u = 9 * k → hTriple k a b u (v + 1) - hTriple k a b u v = 1) ∧
      (u = 0 → hTriple k a b u (v + 1) - hTriple k a b u v =
        if 5 * k ≤ v ∧ v < 8 * k then (if v = 5 * k then 6 * (k : Int) - 1 else -1) else 1) := by
  have hg1 := g1_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hg2 := g2_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hg3 := g3_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hg4 := g4_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  by_cases hu9e : u = 9 * k
  · subst hu9e
    refine ⟨1, Or.inl rfl, ?_, fun _ => ?_, fun h => by omega⟩
    all_goals
      rw [hTriple_col_ge8k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega),
          hTriple_col_ge8k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega)]
      omega
  have hun9 : u ≠ 9 * k := hu9e
  by_cases hu0 : u = 0
  · subst hu0
    rw [hTriple_col0 k hk v, hTriple_col0 k hk (v + 1)]
    by_cases hv58 : 5 * k ≤ v ∧ v < 8 * k
    · refine ⟨-1, Or.inr rfl, ?_, fun h => absurd h hun9, fun _ => ?_⟩
      · split_ifs <;> omega
      · split_ifs <;> omega
    · refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hun9, fun _ => ?_⟩
      · split_ifs <;> omega
      · split_ifs <;> omega
  have hun0 : u ≠ 0 := hu0
  by_cases huk : u ≤ k
  · rw [hTriple_col_le_k k hk (by omega) huk v, hTriple_col_le_k k hk (by omega) huk (v + 1)]
    by_cases hv58 : 5 * k ≤ v ∧ v < 8 * k
    · refine ⟨-1, Or.inr rfl, ?_, fun h => absurd h hun9, fun h => absurd h hun0⟩
      split_ifs <;> omega
    · refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hun9, fun h => absurd h hun0⟩
      split_ifs <;> omega
  · by_cases hu4k : u < 4 * k
    · have hv_out := mesh_not_interior_y hk (Or.inl ⟨by omega, hu4k⟩) hmu
      have hv_out1 := mesh_not_interior_y hk (Or.inl ⟨by omega, hu4k⟩) hmu1
      have hcase : (v + 1 ≤ k) ∨ (4 * k ≤ v ∧ v + 1 ≤ 5 * k) ∨ (8 * k ≤ v) := by omega
      refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hun9, fun h => absurd h hun0⟩
      rcases hcase with hc | ⟨hv4, hv5⟩ | hc
      · rw [hTriple_outer k hk a b u v (Or.inl (by omega)), hTriple_outer k hk a b u (v + 1) (Or.inl hc)]
        omega
      · rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hv4 (by omega)]
        by_cases hv5' : v + 1 = 5 * k
        · rw [hv5', hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 u]
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
              if_neg (by omega), if_pos (by omega)]
          omega
        · rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega) (by omega)]
          rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
          omega
      · by_cases hv8 : v = 8 * k
        · rw [hv8, hTriple_row8k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 u,
              hTriple_outer k hk a b u (8 * k + 1) (Or.inr (by omega))]
          omega
        · rw [hTriple_outer k hk a b u v (Or.inr (by omega)),
              hTriple_outer k hk a b u (v + 1) (Or.inr (by omega))]
          omega
    · by_cases hu5k : u ≤ 5 * k
      · by_cases hu4e : u = 4 * k
        · subst hu4e
          rcases hTriple_vert_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 v with ⟨s, hs, hmod⟩
          exact ⟨s, hs, hmod, fun h => absurd h hun9, fun h => absurd h hun0⟩
        · have hu4gt : 4 * k < u := by omega
          rcases hTriple_vert_col45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hu4gt hu5k v with ⟨s, hs, hmod⟩
          exact ⟨s, hs, hmod, fun h => absurd h hun9, fun h => absurd h hun0⟩
      · by_cases hu8k : u < 8 * k
        · have hv_out := mesh_not_interior_y hk (Or.inr ⟨by omega, hu8k⟩) hmu
          have hv_out1 := mesh_not_interior_y hk (Or.inr ⟨by omega, hu8k⟩) hmu1
          have hcase : (v + 1 ≤ k) ∨ (4 * k ≤ v ∧ v + 1 ≤ 5 * k) ∨ (8 * k ≤ v) := by omega
          refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hun9, fun h => absurd h hun0⟩
          rcases hcase with hc | ⟨hv4, hv5⟩ | hc
          · rw [hTriple_outer k hk a b u v (Or.inl (by omega)), hTriple_outer k hk a b u (v + 1) (Or.inl hc)]
            omega
          · have h1 : hTriple k a b u v = g4 k a b u - (5 * (k : Int) - (v : Int)) := by
              rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hv4 (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
            have hu5gt : ¬(u ≤ 5 * k) := hu5k
            have hu4gt : ¬(u ≤ 4 * k) := by omega
            have hukgt : ¬(u ≤ k) := by omega
            have hu0 : u ≠ 0 := hun0
            have h2 : hTriple k a b u (v + 1) = g4 k a b u - (5 * (k : Int) - ((v + 1 : Nat) : Int)) := by
              by_cases hv5' : v + 1 = 5 * k
              · rw [hv5', hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 u,
                    ite_eq_right hu0, ite_eq_right hukgt, ite_eq_right hu4gt,
                    ite_eq_right hu5gt, ite_eq_left (by omega)]
                omega
              · rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega) (by omega),
                    ite_eq_right hukgt, ite_eq_right hu4gt, ite_eq_right hu5gt, ite_eq_left (by omega)]
            rw [h1, h2]; omega
          · by_cases hv8 : v = 8 * k
            · rw [hv8, hTriple_row8k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 u,
                  hTriple_outer k hk a b u (8 * k + 1) (Or.inr (by omega))]
              omega
            · rw [hTriple_outer k hk a b u v (Or.inr (by omega)),
                  hTriple_outer k hk a b u (v + 1) (Or.inr (by omega))]
              omega
        · refine ⟨1, Or.inl rfl, ?_, fun h => absurd h hun9, fun h => absurd h hun0⟩
          rw [hTriple_col_ge8k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega),
              hTriple_col_ge8k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega)]
          omega

lemma hTriple_col4k_k4 (k : Nat) (hk : 0 < k) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int))
    {v : Nat} (hv1 : k < v) (hv2 : v ≤ 4 * k) :
    hTriple k a b (4 * k) v = g3 k a b v := by
  have hg3 := g3_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  rw [hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 v]
  by_cases hv4 : v = 4 * k
  · subst hv4; rw [ite_eq_right (by omega), ite_eq_left (by omega), hg3.2.1]; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

lemma hTriple_col_45_k4 (k : Nat) (hk : 0 < k) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int))
    {u v : Nat} (hu1 : 4 * k < u) (hu2 : u ≤ 5 * k) (hv1 : k < v) (hv2 : v ≤ 4 * k) :
    hTriple k a b u v = g3 k a b v + ((u : Int) - 4 * (k : Int)) + 6 * (k : Int) := by
  have hg3 := g3_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 hu1 hu2 v]
  by_cases hv4 : v = 4 * k
  · subst hv4; rw [ite_eq_right (by omega), ite_eq_left (by omega), hg3.2.1]; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

lemma triple_tele_h (k : Nat) (a b : Int) (x₀ y₀ : Nat) (φ : Nat → Int)
    (hφ : ∀ i ≤ 3 * k, hTriple k a b (x₀ + i) y₀ = φ i)
    (hdiff : ∀ i < 3 * k, φ (i + 1) - φ i = 1 ∨ φ (i + 1) - φ i = -1) :
    hedge (fun u v => color (hTriple k a b u v)) x₀ (x₀ + 3 * k) y₀ = φ (3 * k) - φ 0 := by
  let f := fun u v => color (hTriple k a b u v)
  simp only [hedge]
  have hlen : x₀ + 3 * k - x₀ = 3 * k := by omega
  rw [hlen]
  have heq : ∑ i ∈ Finset.range (3 * k), step (f (x₀ + i) y₀) (f (x₀ + i + 1) y₀) =
      ∑ i ∈ Finset.range (3 * k), (φ (i + 1) - φ i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have he1 := hφ i (by omega)
    have he2 := hφ (i + 1) (by omega)
    have ha : x₀ + i + 1 = x₀ + (i + 1) := by omega
    simp only [f]
    rw [he1, ha, he2]
    rcases hdiff i hi with hd | hd
    · rw [hd]; exact (step_color _ _ 1 (Or.inl rfl) (by rw [hd]; omega)).2
    · rw [hd]; exact (step_color _ _ (-1) (Or.inr rfl) (by rw [hd]; omega)).2
  rw [heq, sum_range_tele]

lemma triple_tele_v (k : Nat) (a b : Int) (x₀ y₀ : Nat) (φ : Nat → Int)
    (hφ : ∀ i ≤ 3 * k, hTriple k a b x₀ (y₀ + i) = φ i)
    (hdiff : ∀ i < 3 * k, φ (i + 1) - φ i = 1 ∨ φ (i + 1) - φ i = -1) :
    vedge (fun u v => color (hTriple k a b u v)) x₀ y₀ (y₀ + 3 * k) = φ (3 * k) - φ 0 := by
  let f := fun u v => color (hTriple k a b u v)
  simp only [vedge]
  have hlen : y₀ + 3 * k - y₀ = 3 * k := by omega
  rw [hlen]
  have heq : ∑ i ∈ Finset.range (3 * k), step (f x₀ (y₀ + i)) (f x₀ (y₀ + i + 1)) =
      ∑ i ∈ Finset.range (3 * k), (φ (i + 1) - φ i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have he1 := hφ i (by omega)
    have he2 := hφ (i + 1) (by omega)
    have ha : y₀ + i + 1 = y₀ + (i + 1) := by omega
    simp only [f]
    rw [he1, ha, he2]
    rcases hdiff i hi with hd | hd
    · rw [hd]; exact (step_color _ _ 1 (Or.inl rfl) (by rw [hd]; omega)).2
    · rw [hd]; exact (step_color _ _ (-1) (Or.inr rfl) (by rw [hd]; omega)).2
  rw [heq, sum_range_tele]

lemma triple_suff_q00 (k : Nat) (hk : 0 < k) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int)) :
    circ (fun u v => color (hTriple k a b u v)) k (4 * k) k (4 * k) = 6 * b := by
  let f := fun u v => color (hTriple k a b u v)
  have hg2 := g2_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hg3 := g3_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hb : k + 3 * k = 4 * k := by omega
  simp only [circ]
  have hbot_00 : hedge f k (4 * k) k = 3 * (k : Int) := by
    rw [← hb, triple_tele_h k a b k k (fun t => (k : Int) + (t : Int) + (k : Int))
      (fun t ht => by rw [hTriple_outer k hk a b (k + t) k (Or.inl (le_refl _))]; omega)
      (fun t _ => Or.inl (by omega))]
    omega
  have hleft_00 : vedge f k k (4 * k) = 3 * (k : Int) := by
    rw [← hb, triple_tele_v k a b k k (fun t => (k : Int) + ((k : Int) + (t : Int)))
      (fun t ht => by
        rw [hTriple_col_le_k k hk hk (le_refl _) (k + t),
            ite_eq_right (by omega), ite_eq_right (by omega)]
        omega)
      (fun t _ => Or.inl (by omega))]
    omega
  have htop_00 : hedge f k (4 * k) (4 * k) = hcVal k a b - 12 * (k : Int) := by
    nth_rw 1 [← hb]
    have heq := triple_tele_h k a b k (4 * k) (fun t => g2 k a b (k + t) - 7 * (k : Int))
      (fun t ht => by
        rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (le_refl _) (by omega)]
        by_cases ht0 : t = 0
        · subst ht0; rw [ite_eq_left (by omega), Nat.add_zero, hg2.1]; omega
        · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega)
      (fun t ht => by
        have hw := hg2.2.2 (k + t) (by omega) (by omega)
        have : k + (t + 1) = k + t + 1 := by omega
        rw [this]; omega)
    rw [heq, show k + 3 * k = 4 * k by omega, Nat.add_zero, hg2.2.1, hg2.1]; ring
  have hright_00 : vedge f (4 * k) k (4 * k) = hcVal k a b - 12 * (k : Int) + 6 * b := by
    rcases hg3.2.2.2 with ⟨s0, hs0, hmod0, hs0_eq⟩
    simp only [vedge]
    have hlen : 4 * k - k = 3 * k := by omega
    rw [hlen]
    have htele := sum_range_tele_shift (fun t => hTriple k a b (4 * k) (k + t)) (3 * k) s0 (by omega)
      (by
        have ha0 : k + 0 = k := by omega
        rw [ha0, hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 k,
            hTriple_col4k_k4 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega) (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact (step_color _ _ s0 hs0 (by omega)).2)
      (fun t ht1 ht2 => by
        rw [hTriple_col4k_k4 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega) (by omega),
            hTriple_col4k_k4 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega) (by omega)]
        rcases hg3.2.2.1 (k + t) (by omega) (by omega) with hd | hd
        · rw [show k + t + 1 = k + (t + 1) by omega] at hd
          exact (step_color _ _ 1 (Or.inl rfl) (by rw [hd]; omega)).2.trans hd.symm
        · rw [show k + t + 1 = k + (t + 1) by omega] at hd
          exact (step_color _ _ (-1) (Or.inr rfl) (by rw [hd]; omega)).2.trans hd.symm)
    have hsum_eq : ∑ t ∈ Finset.range (3 * k), step (f (4 * k) (k + t)) (f (4 * k) (k + t + 1)) =
        s0 + (hTriple k a b (4 * k) (k + 3 * k) - hTriple k a b (4 * k) (k + 1)) := htele
    rw [hsum_eq, hb,
        hTriple_col4k_k4 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega) (le_refl _),
        hTriple_col4k_k4 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega) (by omega), hg3.2.1]
    omega
  rw [hbot_00, hright_00, htop_00, hleft_00]
  ring

lemma triple_suff_q01 (k : Nat) (hk : 0 < k) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int)) :
    circ (fun u v => color (hTriple k a b u v)) k (4 * k) (5 * k) (8 * k) = 0 := by
  let f := fun u v => color (hTriple k a b u v)
  have hg1 := g1_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hg2 := g2_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hc : k + 3 * k = 4 * k := by omega
  have hd : 5 * k + 3 * k = 8 * k := by omega
  simp only [circ]
  have hbot_01 : hedge f k (4 * k) (5 * k) = hcVal k a b - 12 * (k : Int) := by
    rw [← hc]
    have heq := triple_tele_h k a b k (5 * k) (fun t => g2 k a b (k + t))
      (fun t ht => by
        rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (k + t)]
        by_cases ht0 : t = 0
        · subst ht0; rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_zero, hg2.1]; omega
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)])
      (fun t ht => by
        have hw := hg2.2.2 (k + t) (by omega) (by omega)
        have : k + (t + 1) = k + t + 1 := by omega
        rw [this]; omega)
    rw [heq, show k + 3 * k = 4 * k by omega, Nat.add_zero, hg2.2.1, hg2.1]
  have htop_01 : hedge f k (4 * k) (8 * k) = 3 * (k : Int) := by
    rw [← hc, triple_tele_h k a b k (8 * k) (fun t => (k : Int) + (t : Int) + 8 * (k : Int))
      (fun t ht => by rw [hTriple_row8k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (k + t)]; omega)
      (fun t _ => Or.inl (by omega))]
    omega
  have hright_01 : vedge f (4 * k) (5 * k) (8 * k) = 12 * (k : Int) - hcVal k a b := by
    rw [← hd]
    have heq := triple_tele_v k a b (4 * k) (5 * k) (fun t => g1 k a b (5 * k + t) + 4 * (k : Int))
      (fun t ht => by
        rw [hTriple_col4k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (5 * k + t), ite_eq_left (by omega)])
      (fun t ht => by
        have hw := hg1.2.2 (5 * k + t) (by omega) (by omega)
        have : 5 * k + (t + 1) = 5 * k + t + 1 := by omega
        rw [this]; omega)
    rw [heq, show 5 * k + 3 * k = 8 * k by omega, Nat.add_zero, hg1.2.1, hg1.1]; omega
  have hleft_01 : vedge f k (5 * k) (8 * k) = -3 * (k : Int) := by
    rw [← hd]
    have heq := triple_tele_v k a b k (5 * k) (fun t => 12 * (k : Int) - (t : Int))
      (fun t ht => by
        rw [hTriple_col_le_k k hk hk (le_refl _) (5 * k + t)]
        by_cases ht0 : t = 0
        · subst ht0; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
        · rw [ite_eq_left (by omega)]; omega)
      (fun t _ => Or.inr (by omega))
    rw [heq]; omega
  rw [hbot_01, hright_01, htop_01, hleft_01]
  ring

lemma triple_suff_q10 (k : Nat) (hk : 0 < k) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int)) :
    circ (fun u v => color (hTriple k a b u v)) (5 * k) (8 * k) k (4 * k) = 6 * c := by
  let f := fun u v => color (hTriple k a b u v)
  have hg3 := g3_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hg4 := g4_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hc : 5 * k + 3 * k = 8 * k := by omega
  have hd : k + 3 * k = 4 * k := by omega
  simp only [circ]
  have hq10_top : hedge f (5 * k) (8 * k) (4 * k) = 12 * (k : Int) - hcVal k a b + 6 * a := by
    rcases hg4.2.2.2 with ⟨s0, hs0, hmod0, hs0_eq⟩
    simp only [hedge]
    have hlen : 8 * k - 5 * k = 3 * k := by omega
    rw [hlen]
    have htele := sum_range_tele_shift (fun i => hTriple k a b (5 * k + i) (4 * k)) (3 * k) s0 (by omega)
      (by
        have ha : 5 * k + 0 = 5 * k := by omega
        rw [ha, hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (le_refl _) (by omega),
            hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (le_refl _) (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (le_refl _),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        exact (step_color _ _ s0 hs0 (by omega)).2)
      (fun i hi1 hi2 => by
        rw [hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (le_refl _) (by omega),
            hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (le_refl _) (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rcases hg4.2.2.1 (5 * k + i) (by omega) (by omega) with hd' | hd'
        · rw [show 5 * k + i + 1 = 5 * k + (i + 1) by omega] at hd'
          exact (step_color _ _ 1 (Or.inl rfl) (by omega)).2.trans (by omega)
        · rw [show 5 * k + i + 1 = 5 * k + (i + 1) by omega] at hd'
          exact (step_color _ _ (-1) (Or.inr rfl) (by omega)).2.trans (by omega))
    have hsum_eq : ∑ i ∈ Finset.range (3 * k), step (f (5 * k + i) (4 * k)) (f (5 * k + i + 1) (4 * k)) =
        s0 + (hTriple k a b (5 * k + 3 * k) (4 * k) - hTriple k a b (5 * k + 1) (4 * k)) := htele
    rw [hsum_eq, show 5 * k + 3 * k = 8 * k by omega,
        hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (le_refl _) (by omega),
        hTriple_band45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (le_refl _) (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (le_refl _),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        hg4.2.1]
    omega
  have hbot_10 : hedge f (5 * k) (8 * k) k = 3 * (k : Int) := by
    rw [← hc, triple_tele_h k a b (5 * k) k (fun t => 5 * (k : Int) + (t : Int) + (k : Int))
      (fun t ht => by rw [hTriple_outer k hk a b (5 * k + t) k (Or.inl (le_refl _))]; omega)
      (fun t _ => Or.inl (by omega))]
    omega
  have hright_10 : vedge f (8 * k) k (4 * k) = 3 * (k : Int) := by
    rw [← hd, triple_tele_v k a b (8 * k) k (fun t => 8 * (k : Int) + ((k : Int) + (t : Int)))
      (fun t ht => by rw [hTriple_col_ge8k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (le_refl _) (k + t)]; omega)
      (fun t _ => Or.inl (by omega))]
    omega
  have hleft_10 : vedge f (5 * k) k (4 * k) = hcVal k a b - 12 * (k : Int) + 6 * b := by
    rcases hg3.2.2.2 with ⟨s0, hs0, hmod0, hs0_eq⟩
    simp only [vedge]
    have hlen : 4 * k - k = 3 * k := by omega
    rw [hlen]
    have htele := sum_range_tele_shift (fun t => hTriple k a b (5 * k) (k + t)) (3 * k) s0 (by omega)
      (by
        have ha0 : k + 0 = k := by omega
        rw [ha0, hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega) (le_refl _) k,
            hTriple_col_45_k4 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega) (le_refl _) (by omega) (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact (step_color _ _ s0 hs0 (by omega)).2)
      (fun t ht1 ht2 => by
        rw [hTriple_col_45_k4 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega) (le_refl _) (by omega) (by omega),
            hTriple_col_45_k4 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega) (le_refl _) (by omega) (by omega)]
        rcases hg3.2.2.1 (k + t) (by omega) (by omega) with hd' | hd'
        · rw [show k + t + 1 = k + (t + 1) by omega] at hd'
          exact (step_color _ _ 1 (Or.inl rfl) (by omega)).2.trans (by omega)
        · rw [show k + t + 1 = k + (t + 1) by omega] at hd'
          exact (step_color _ _ (-1) (Or.inr rfl) (by omega)).2.trans (by omega))
    have hsum_eq : ∑ t ∈ Finset.range (3 * k), step (f (5 * k) (k + t)) (f (5 * k) (k + t + 1)) =
        s0 + (hTriple k a b (5 * k) (k + 3 * k) - hTriple k a b (5 * k) (k + 1)) := htele
    rw [hsum_eq, hd,
        hTriple_col_45_k4 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega) (le_refl _) (by omega) (le_refl _),
        hTriple_col_45_k4 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega) (le_refl _) (by omega) (by omega),
        hg3.2.1]
    omega
  rw [hbot_10, hright_10, hq10_top, hleft_10]
  omega

lemma triple_suff_q11 (k : Nat) (hk : 0 < k) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int)) :
    circ (fun u v => color (hTriple k a b u v)) (5 * k) (8 * k) (5 * k) (8 * k) = 6 * a := by
  let f := fun u v => color (hTriple k a b u v)
  have hg1 := g1_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hg4 := g4_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hb : 5 * k + 3 * k = 8 * k := by omega
  simp only [circ]
  have hg3_edge : hedge f (5 * k) (8 * k) (5 * k) = 12 * (k : Int) - hcVal k a b + 6 * a := by
    rcases hg4.2.2.2 with ⟨s0, hs0, hmod0, hs0_eq⟩
    simp only [hedge]
    have hlen : 8 * k - 5 * k = 3 * k := by omega
    rw [hlen]
    have htele := sum_range_tele_shift (fun i => hTriple k a b (5 * k + i) (5 * k)) (3 * k) s0 (by omega)
      (by
        have ha : 5 * k + 0 = 5 * k := by omega
        rw [ha, hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (5 * k),
            hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (5 * k + 1),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (le_refl _),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega)]
        exact (step_color _ _ s0 hs0 (by omega)).2)
      (fun i hi1 hi2 => by
        rw [hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (5 * k + i),
            hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (5 * k + (i + 1)),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega)]
        rcases hg4.2.2.1 (5 * k + i) (by omega) (by omega) with hd | hd
        · rw [show 5 * k + i + 1 = 5 * k + (i + 1) by omega] at hd
          exact (step_color _ _ 1 (Or.inl rfl) (by rw [hd]; omega)).2.trans hd.symm
        · rw [show 5 * k + i + 1 = 5 * k + (i + 1) by omega] at hd
          exact (step_color _ _ (-1) (Or.inr rfl) (by rw [hd]; omega)).2.trans hd.symm)
    have hsum_eq : ∑ i ∈ Finset.range (3 * k), step (f (5 * k + i) (5 * k)) (f (5 * k + i + 1) (5 * k)) =
        s0 + (hTriple k a b (5 * k + 3 * k) (5 * k) - hTriple k a b (5 * k + 1) (5 * k)) := htele
    rw [hsum_eq, show 5 * k + 3 * k = 8 * k by omega,
        hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (8 * k),
        hTriple_row5k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (5 * k + 1),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (le_refl _),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega),
        hg4.2.1]
    omega
  have htop_11 : hedge f (5 * k) (8 * k) (8 * k) = 3 * (k : Int) := by
    nth_rw 1 [← hb]
    rw [triple_tele_h k a b (5 * k) (8 * k) (fun t => 5 * (k : Int) + (t : Int) + 8 * (k : Int))
      (fun t ht => by rw [hTriple_row8k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (5 * k + t)]; omega)
      (fun t _ => Or.inl (by omega))]
    omega
  have hright_11 : vedge f (8 * k) (5 * k) (8 * k) = 3 * (k : Int) := by
    nth_rw 2 [← hb]
    rw [triple_tele_v k a b (8 * k) (5 * k) (fun t => 8 * (k : Int) + (5 * (k : Int) + (t : Int)))
      (fun t ht => by rw [hTriple_col_ge8k k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (le_refl _) (5 * k + t)]; omega)
      (fun t _ => Or.inl (by omega))]
    omega
  have hleft_11 : vedge f (5 * k) (5 * k) (8 * k) = 12 * (k : Int) - hcVal k a b := by
    rw [← hb]
    have heq := triple_tele_v k a b (5 * k) (5 * k) (fun t => g1 k a b (5 * k + t) + 5 * (k : Int))
      (fun t ht => by
        rw [hTriple_col_45 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (by omega) (le_refl _) (5 * k + t),
            ite_eq_left (by omega)]
        omega)
      (fun t ht => by
        have hw := hg1.2.2 (5 * k + t) (by omega) (by omega)
        have : 5 * k + (t + 1) = 5 * k + t + 1 := by omega
        rw [this]; omega)
    rw [heq, show 5 * k + 3 * k = 8 * k by omega, Nat.add_zero, hg1.2.1, hg1.1]; omega
  rw [hg3_edge, hright_11, htop_11, hleft_11]
  ring

lemma triple_sufficient (k : Nat) (hk : 0 < k) (a b c : Int)
    (hsum : a + b + c = (k : Int)) (ha1 : -(k : Int) ≤ a) (ha2 : a ≤ (k : Int))
    (hb1 : -(k : Int) ≤ b) (hb2 : b ≤ (k : Int)) (hc1 : 0 ≤ c) (hc2 : c ≤ 2 * (k : Int)) :
    let f := fun u v => color (hTriple k a b u v)
    (f 0 0).val = 0 ∧
    (∀ u ≤ 9 * k, ∀ v ≤ 9 * k, mesh k u v →
      (u < 9 * k → mesh k (u + 1) v → f u v ≠ f (u + 1) v) ∧
      (v < 9 * k → mesh k u (v + 1) → f u v ≠ f u (v + 1))) ∧
    (∀ i < 9 * k,
      step (f i 0) (f (i + 1) 0) = sign true (i / k) ∧
      step (f (9 * k) i) (f (9 * k) (i + 1)) = sign true (9 + i / k) ∧
      step (f (9 * k - i) (9 * k)) (f (9 * k - (i + 1)) (9 * k)) = sign true (18 + i / k) ∧
      step (f 0 (9 * k - i)) (f 0 (9 * k - (i + 1))) = sign true (27 + i / k)) ∧
    (∀ q : Fin 2 × Fin 2,
      let x₀ := q.1.val * (4 * k) + k
      let y₀ := q.2.val * (4 * k) + k
      (∑ i ∈ Finset.range (3 * k),
        (step (f (x₀ + i) y₀) (f (x₀ + i + 1) y₀) + step (f (x₀ + 3 * k) (y₀ + i)) (f (x₀ + 3 * k) (y₀ + i + 1)) -
         step (f (x₀ + i) (y₀ + 3 * k)) (f (x₀ + i + 1) (y₀ + 3 * k)) - step (f x₀ (y₀ + i)) (f x₀ (y₀ + i + 1)))) =
      6 * (if q = (0, 1) then 0 else if q = (1, 1) then a else if q = (0, 0) then b else c)) := by
  intro f
  have hg1 := g1_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hg2 := g2_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hg3 := g3_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  have hg4 := g4_props k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h00 : hTriple k a b 0 0 = 0 := by
      rw [hTriple_col0 k hk 0]; split_ifs <;> omega
    simp only [f, h00, color]
    decide
  · intro u hu v hv hmu
    constructor
    · intro hu9 hmu1
      rcases hTriple_horiz k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 u v hu9 hv hmu hmu1 with ⟨s, hs, hmod, _⟩
      exact (step_color _ _ s hs hmod).1
    · intro hv9 hmu1
      rcases hTriple_vert k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 u v hu hv9 hmu hmu1 with ⟨s, hs, hmod, _⟩
      exact (step_color _ _ s hs hmod).1
  · intro i hi
    have hq : i / k < 9 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
    have h1 : step (f i 0) (f (i + 1) 0) = sign true (i / k) := by
      have hm0 : mesh k i 0 := mesh_of_strips hk (Or.inr (Or.inl (Nat.zero_le k)))
      have hm1 : mesh k (i + 1) 0 := mesh_of_strips hk (Or.inr (Or.inl (Nat.zero_le k)))
      rcases hTriple_horiz k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 i 0 hi (Nat.zero_le _) hm0 hm1 with ⟨_, _, _, hbdy⟩
      have hdiff := hbdy (Or.inl rfl)
      have hsc := (step_color _ _ 1 (Or.inl rfl) (by rw [hdiff]; omega)).2
      simp only [sign]
      rw [if_pos (Or.inl (by omega))]
      exact hsc
    have h2 : step (f (9 * k) i) (f (9 * k) (i + 1)) = sign true (9 + i / k) := by
      have hm0 : mesh k (9 * k) i := mesh_of_strips hk (Or.inl (Or.inr (Or.inr ⟨by omega, le_refl _⟩)))
      have hm1 : mesh k (9 * k) (i + 1) := mesh_of_strips hk (Or.inl (Or.inr (Or.inr ⟨by omega, le_refl _⟩)))
      rcases hTriple_vert k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 (9 * k) i (le_refl _) hi hm0 hm1 with ⟨_, _, _, hbdy, _⟩
      have hdiff := hbdy rfl
      have hsc := (step_color _ _ 1 (Or.inl rfl) (by rw [hdiff]; omega)).2
      simp only [sign]
      rw [if_pos (Or.inl (by omega))]
      exact hsc
    have h3 : step (f (9 * k - i) (9 * k)) (f (9 * k - (i + 1)) (9 * k)) = sign true (18 + i / k) := by
      let j := 9 * k - (i + 1)
      have hj : j < 9 * k := by omega
      have ha : 9 * k - i = j + 1 := by omega
      have hb : 9 * k - (i + 1) = j := rfl
      rw [ha, hb]
      have hm0 : mesh k j (9 * k) := mesh_of_strips hk (Or.inr (Or.inr (Or.inr ⟨by omega, le_refl _⟩)))
      have hm1 : mesh k (j + 1) (9 * k) := mesh_of_strips hk (Or.inr (Or.inr (Or.inr ⟨by omega, le_refl _⟩)))
      rcases hTriple_horiz k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 j (9 * k) hj (le_refl _) hm0 hm1 with ⟨_, _, _, hbdy⟩
      have hdiff := hbdy (Or.inr rfl)
      have hsc := step_color (hTriple k a b j (9 * k)) (hTriple k a b (j + 1) (9 * k)) 1 (Or.inl rfl)
        (by rw [hdiff]; omega)
      dsimp only [f]
      rw [step_symm _ _ hsc.1, hsc.2]
      have hcond : ∀ q : Nat, q < 9 → sign true (18 + q) = -1 := by
        intro q hq; simp only [sign]; rw [ite_eq_right (by omega)]
      exact (hcond (i / k) hq).symm
    have h4 : step (f 0 (9 * k - i)) (f 0 (9 * k - (i + 1))) = sign true (27 + i / k) := by
      let j := 9 * k - (i + 1)
      have hj : j < 9 * k := by omega
      have ha : 9 * k - i = j + 1 := by omega
      have hb : 9 * k - (i + 1) = j := rfl
      rw [ha, hb]
      have hm0 : mesh k 0 j := mesh_of_strips hk (Or.inl (Or.inl (Nat.zero_le _)))
      have hm1 : mesh k 0 (j + 1) := mesh_of_strips hk (Or.inl (Or.inl (Nat.zero_le _)))
      rcases hTriple_vert k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2 0 j (Nat.zero_le _) hj hm0 hm1 with ⟨_, _, _, _, hbdy⟩
      have hdiff := hbdy rfl
      by_cases hj58 : 5 * k ≤ j ∧ j < 8 * k
      · rw [ite_eq_left hj58] at hdiff
        have hsc := step_color (hTriple k a b 0 j) (hTriple k a b 0 (j + 1)) (-1) (Or.inr rfl) (by
          by_cases hj5 : j = 5 * k
          · rw [ite_eq_left hj5] at hdiff; rw [hdiff]; omega
          · rw [ite_eq_right hj5] at hdiff; rw [hdiff]; omega)
        dsimp only [f]
        rw [step_symm _ _ hsc.1, hsc.2]
        have hq1 : 1 ≤ i / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
        have hq2 : i / k < 4 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
        have hcond : ∀ q : Nat, 1 ≤ q → q < 4 → sign true (27 + q) = 1 := by
          intro q hq1' hq2'; simp only [sign]; rw [ite_eq_left (Or.inr ⟨trivial, by omega, by omega⟩)]
        exact (hcond (i / k) hq1 hq2).symm
      · rw [ite_eq_right hj58] at hdiff
        have hsc := step_color (hTriple k a b 0 j) (hTriple k a b 0 (j + 1)) 1 (Or.inl rfl) (by rw [hdiff]; omega)
        dsimp only [f]
        rw [step_symm _ _ hsc.1, hsc.2]
        have hcond : ∀ q : Nat, (q = 0 ∨ (4 ≤ q ∧ q < 9)) → sign true (27 + q) = -1 := by
          intro q hqs; simp only [sign]; rw [ite_eq_right (by rcases hqs with rfl | ⟨_, _⟩ <;> omega)]
        rcases lt_or_ge j (5 * k) with hlt | hge
        · have hq4 : 4 ≤ i / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
          exact (hcond (i / k) (Or.inr ⟨hq4, hq⟩)).symm
        · have hq0 : i / k < 1 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
          exact (hcond (i / k) (Or.inl (Nat.lt_one_iff.mp hq0))).symm
    exact ⟨h1, h2, h3, h4⟩
  · intro q
    have hconv : ∀ x₀ y₀,
        (∑ i ∈ Finset.range (3 * k),
          (step (f (x₀ + i) y₀) (f (x₀ + i + 1) y₀) + step (f (x₀ + 3 * k) (y₀ + i)) (f (x₀ + 3 * k) (y₀ + i + 1)) -
           step (f (x₀ + i) (y₀ + 3 * k)) (f (x₀ + i + 1) (y₀ + 3 * k)) - step (f x₀ (y₀ + i)) (f x₀ (y₀ + i + 1)))) =
        circ f x₀ (x₀ + 3 * k) y₀ (y₀ + 3 * k) := by
      intro x₀ y₀
      simp only [circ, hedge, vedge]
      have hx_eq : x₀ + 3 * k - x₀ = 3 * k := by omega
      have hy_eq : y₀ + 3 * k - y₀ = 3 * k := by omega
      rw [hx_eq, hy_eq]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    dsimp
    rw [hconv]
    rcases q with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have hi2 : i = 0 ∨ i = 1 := by omega
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
    · have hq00 : ((⟨0, hi⟩ : Fin 2), (⟨0, hj⟩ : Fin 2)) = (0, 0) := rfl
      rw [hq00, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      simp only [Fin.val_zero]
      rw [show 0 * (4 * k) + k = k by omega, show k + 3 * k = 4 * k by omega]
      exact triple_suff_q00 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
    · have hq01 : ((⟨0, hi⟩ : Fin 2), (⟨1, hj⟩ : Fin 2)) = (0, 1) := rfl
      rw [hq01, ite_eq_left rfl]
      simp only [Fin.val_zero, Fin.val_one]
      rw [show 0 * (4 * k) + k = k by omega, show k + 3 * k = 4 * k by omega,
          show 1 * (4 * k) + k = 5 * k by omega, show 5 * k + 3 * k = 8 * k by omega]
      exact triple_suff_q01 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
    · have hq10 : ((⟨1, hi⟩ : Fin 2), (⟨0, hj⟩ : Fin 2)) = (1, 0) := rfl
      rw [hq10, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      simp only [Fin.val_zero, Fin.val_one]
      rw [show 1 * (4 * k) + k = 5 * k by omega, show 5 * k + 3 * k = 8 * k by omega,
          show 0 * (4 * k) + k = k by omega, show k + 3 * k = 4 * k by omega]
      exact triple_suff_q10 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
    · have hq11 : ((⟨1, hi⟩ : Fin 2), (⟨1, hj⟩ : Fin 2)) = (1, 1) := rfl
      rw [hq11, ite_eq_right (by decide), ite_eq_left rfl]
      simp only [Fin.val_one]
      rw [show 1 * (4 * k) + k = 5 * k by omega, show 5 * k + 3 * k = 8 * k by omega]
      exact triple_suff_q11 k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2

end PEqualNP.Outside.L_lib_2278

theorem PEqualNP.Outside.L_lib_2278 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let F := Fin 2 × Fin 2
  let attainable := fun (seed : Bool) (k : Nat) (w : F → Int) =>
    let C := Nat → Nat → Fin 3
    let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
    let sign := fun (i : Nat) => if i < 18 ∨ (seed = true ∧ 28 ≤ i ∧ i < 31) then (1 : Int) else -1
    let B := k
    let L := 3*k
    let p := B+L
    let D := 9*k
    let mesh := fun (x y : Nat) => x % p ≤ B ∨ y % p ≤ B
    ∃ f : C, (f 0 0).val = 0 ∧
      (∀ x ≤ D, ∀ y ≤ D, mesh x y →
        (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
        (y < D → mesh x (y+1) → f x y ≠ f x (y+1))) ∧
      (∀ i < D,
        step (f i 0) (f (i+1) 0) = sign (i/k) ∧
        step (f D i) (f D (i+1)) = sign (9+i/k) ∧
        step (f (D-i) D) (f (D-(i+1)) D) = sign (18+i/k) ∧
        step (f 0 (D-i)) (f 0 (D-(i+1))) = sign (27+i/k)) ∧
      ∀ q : F,
        let x := q.1.val*p+B
        let y := q.2.val*p+B
        (∑ i ∈ Finset.range L,
          (step (f (x+i) y) (f (x+i+1) y) + step (f (x+L) (y+i)) (f (x+L) (y+i+1)) -
          step (f (x+i) (y+L)) (f (x+i+1) (y+L)) - step (f x (y+i)) (f x (y+i+1)))) = 6*w q
  let wire := fun k (x y : Int) => attainable false k (fun q =>
    if q = (0,1) then -x else if q = (1,1) then y else 0)
  let triple := fun k (a b c : Int) => attainable true k (fun q =>
    if q = (0,1) then 0 else if q = (1,1) then a else if q = (0,0) then b else c)
  ∀ k : Nat, 0 < k →
    (∀ x y : Int, wire k x y ↔ x = y ∧ 0 ≤ x ∧ x ≤ (k : Int)) ∧
    (∀ a b c : Int, triple k a b c ↔ a+b+c = (k : Int) ∧
      -(k : Int) ≤ a ∧ a ≤ (k : Int) ∧ -(k : Int) ≤ b ∧ b ≤ (k : Int) ∧
      0 ≤ c ∧ c ≤ 2*(k : Int))
  ) := by
  intro F attainable wire triple k hk
  dsimp only [wire, triple, attainable, F]
  have hstep_pt : ∀ (u v : Fin 3) [d : Decidable ((u.val + 1) % 3 = v.val)],
      (@ite Int ((u.val + 1) % 3 = v.val) d 1 (-1)) =
      PEqualNP.Outside.L_lib_2278.step u v := by
    intro u v d
    dsimp [PEqualNP.Outside.L_lib_2278.step]
    by_cases h : (u.val + 1) % 3 = v.val <;> simp [h]
  have hsign_pt : ∀ (seed : Bool) (i : Nat) [d : Decidable (i < 18 ∨ (seed = true ∧ 28 ≤ i ∧ i < 31))],
      (@ite Int (i < 18 ∨ (seed = true ∧ 28 ≤ i ∧ i < 31)) d 1 (-1)) =
      PEqualNP.Outside.L_lib_2278.sign seed i := by
    intro seed i d
    dsimp [PEqualNP.Outside.L_lib_2278.sign]
    by_cases h : i < 18 ∨ (seed = true ∧ 28 ≤ i ∧ i < 31) <;> simp [h]
  have hsign_true_pt : ∀ (i : Nat) [d : Decidable (i < 18 ∨ True ∧ 28 ≤ i ∧ i < 31)],
      (@ite Int (i < 18 ∨ True ∧ 28 ≤ i ∧ i < 31) d 1 (-1)) =
      PEqualNP.Outside.L_lib_2278.sign true i := by
    intro i d
    dsimp [PEqualNP.Outside.L_lib_2278.sign]
    by_cases h : i < 18 ∨ 28 ≤ i ∧ i < 31 <;> simp [h]
  have hmesh_iff : ∀ x y : Nat,
      (x % (k + 3 * k) ≤ k ∨ y % (k + 3 * k) ≤ k) ↔ PEqualNP.Outside.L_lib_2278.mesh k x y := by
    intro x y
    dsimp [PEqualNP.Outside.L_lib_2278.mesh]
    rw [show k + 3 * k = 4 * k by omega]
  constructor
  · intro x y
    constructor
    · rintro ⟨f, hf00, hproper, hbdy, hholes⟩
      simp only [hstep_pt, hsign_pt] at hbdy
      simp only [hstep_pt] at hholes
      simp only [hmesh_iff] at hproper
      have hb_sum : k + 3 * k = 4 * k := by omega
      simp only [hb_sum] at hholes
      exact PEqualNP.Outside.L_lib_2278.wire_necessary k hk x y _
        (by simp) (by simp) (by simp) (by simp) f hproper hbdy hholes
    · rintro ⟨rfl, hx0, hxk⟩
      have hs := PEqualNP.Outside.L_lib_2278.wire_sufficient k hk x hx0 hxk
      refine ⟨fun u v => PEqualNP.Outside.L_lib_2278.color (PEqualNP.Outside.L_lib_2278.hWire k x u v),
        hs.1, ?_, ?_, ?_⟩
      · simp only [hmesh_iff]; exact hs.2.1
      · simp only [hstep_pt, hsign_pt]; exact hs.2.2.1
      · simp only [hstep_pt]
        have hb_sum : k + 3 * k = 4 * k := by omega
        simp only [hb_sum]
        intro q
        have hq := hs.2.2.2 q
        have hw_eq : (if q = (0, 1) then -x else if q = (1, 1) then x else (0 : Int)) =
            @ite Int (q = (0, 1)) (Classical.propDecidable _) (-x)
              (@ite Int (q = (1, 1)) (Classical.propDecidable _) x 0) := by
          by_cases h1 : q = (0, 1)
          · simp [h1]
          · by_cases h2 : q = (1, 1) <;> simp [h1, h2]
        rw [← hw_eq]
        exact hq
  · intro a b c
    constructor
    · rintro ⟨f, hf00, hproper, hbdy, hholes⟩
      simp only [hstep_pt, hsign_pt, hsign_true_pt] at hbdy
      simp only [hstep_pt] at hholes
      simp only [hmesh_iff] at hproper
      have hb_sum : k + 3 * k = 4 * k := by omega
      simp only [hb_sum] at hholes
      exact PEqualNP.Outside.L_lib_2278.triple_necessary k hk a b c _
        (by simp) (by simp) (by simp) (by simp) f hproper hbdy hholes
    · rintro ⟨hsum, ha1, ha2, hb1, hb2, hc1, hc2⟩
      have hs := PEqualNP.Outside.L_lib_2278.triple_sufficient k hk a b c hsum ha1 ha2 hb1 hb2 hc1 hc2
      refine ⟨fun u v => PEqualNP.Outside.L_lib_2278.color (PEqualNP.Outside.L_lib_2278.hTriple k a b u v),
        hs.1, ?_, ?_, ?_⟩
      · simp only [hmesh_iff]; exact hs.2.1
      · simp only [hstep_pt, hsign_pt, hsign_true_pt]; exact hs.2.2.1
      · simp only [hstep_pt]
        have hb_sum : k + 3 * k = 4 * k := by omega
        simp only [hb_sum]
        intro q
        have hq := hs.2.2.2 q
        have hw_eq : (if q = (0, 1) then (0 : Int) else if q = (1, 1) then a else if q = (0, 0) then b else c) =
            @ite Int (q = (0, 1)) (Classical.propDecidable _) 0
              (@ite Int (q = (1, 1)) (Classical.propDecidable _) a
                (@ite Int (q = (0, 0)) (Classical.propDecidable _) b c)) := by
          by_cases h1 : q = (0, 1)
          · simp [h1]
          · by_cases h2 : q = (1, 1)
            · simp [h1, h2]
            · by_cases h3 : q = (0, 0) <;> simp [h1, h2, h3]
        rw [← hw_eq]
        exact hq
