import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171498_aux

open PEqualNP.CircuitLowerBounds

lemma succ_mul_choose (n k : ℕ) :
    (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      have h0 : Nat.choose 1 (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
  | succ n ih =>
    cases k with
    | zero =>
      simp [Nat.choose_one_right]
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have hc1 : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
        Nat.choose_succ_succ n k
      have hc2 : Nat.choose (n + 2) (k + 2) = Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 2) :=
        Nat.choose_succ_succ (n + 1) (k + 1)
      rw [hc2]
      nlinarith

lemma two_mul_choose_two_mul_succ (m : ℕ) :
    (m + 1) * Nat.choose (2 * m + 2) (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
  have hsymm : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
    have h1 : 2 * m + 1 = m + (m + 1) := by omega
    rw [h1]
    exact Nat.choose_symm_add
  have hadd : Nat.choose (2 * m + 2) (m + 1) = 2 * Nat.choose (2 * m + 1) (m + 1) := by
    have h := Nat.choose_succ_succ (2 * m + 1) m
    have h2m : (2 * m + 1).succ = 2 * m + 2 := by omega
    have hm1 : m.succ = m + 1 := rfl
    rw [h2m, hm1, hsymm] at h
    omega
  have hmul := succ_mul_choose (2 * m) m
  rw [hadd]
  nlinarith

lemma choose_two_mul_sq_mul_le (m : ℕ) :
    (Nat.choose (2 * m) m) ^ 2 * (2 * m + 1) ≤ 4 ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 0 < (m + 1) ^ 2 := by positivity
    apply Nat.le_of_mul_le_mul_left _ hpos
    have hrec := two_mul_choose_two_mul_succ m
    have hquad : (2 * m + 1) * (2 * m + 3) ≤ 4 * (m + 1) ^ 2 := by nlinarith
    have h1 : (m + 1) ^ 2 * ((Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 * (2 * (m + 1) + 1)) =
        ((m + 1) * Nat.choose (2 * m + 2) (m + 1)) ^ 2 * (2 * m + 3) := by
      have : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [this]
      ring
    rw [h1, hrec]
    have h2 : (2 * (2 * m + 1) * Nat.choose (2 * m) m) ^ 2 * (2 * m + 3) =
        4 * ((Nat.choose (2 * m) m) ^ 2 * (2 * m + 1)) * ((2 * m + 1) * (2 * m + 3)) := by ring
    rw [h2]
    have h3 : 4 * ((Nat.choose (2 * m) m) ^ 2 * (2 * m + 1)) * ((2 * m + 1) * (2 * m + 3)) ≤
        4 * 4 ^ (2 * m) * (4 * (m + 1) ^ 2) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 ih) hquad
    have h4 : 4 * 4 ^ (2 * m) * (4 * (m + 1) ^ 2) = (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by
      have : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [this, pow_add]
      ring
    omega

lemma choose_middle_sq_mul_le (N : ℕ) :
    (Nat.choose N (N / 2)) ^ 2 * N ≤ 2 ^ (2 * N) := by
  have h4 : ∀ k : ℕ, 4 ^ k = 2 ^ (2 * k) := by
    intro k
    rw [pow_mul]
    norm_num
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · have hdiv : (2 * m) / 2 = m := by omega
    rw [hdiv, ← h4]
    calc
      (Nat.choose (2 * m) m) ^ 2 * (2 * m)
          ≤ (Nat.choose (2 * m) m) ^ 2 * (2 * m + 1) :=
            Nat.mul_le_mul_left _ (by omega)
      _ ≤ 4 ^ (2 * m) := choose_two_mul_sq_mul_le m
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv, ← h4]
    have hsymm : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
      have h1 : 2 * m + 1 = m + (m + 1) := by omega
      rw [h1]
      exact Nat.choose_symm_add
    have hadd : Nat.choose (2 * (m + 1)) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
      have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h1, Nat.choose_succ_succ, ← hsymm]
      omega
    have hbound := choose_two_mul_sq_mul_le (m + 1)
    rw [hadd] at hbound
    have h5 : 4 * ((Nat.choose (2 * m + 1) m) ^ 2 * (2 * m + 1)) ≤ 4 * 4 ^ (2 * m + 1) := by
      calc
        4 * ((Nat.choose (2 * m + 1) m) ^ 2 * (2 * m + 1))
            = (2 * Nat.choose (2 * m + 1) m) ^ 2 * (2 * m + 1) := by ring
        _ ≤ (2 * Nat.choose (2 * m + 1) m) ^ 2 * (2 * (m + 1) + 1) :=
              Nat.mul_le_mul_left _ (by omega)
        _ ≤ 4 ^ (2 * (m + 1)) := hbound
        _ = 4 * 4 ^ (2 * m + 1) := by
              have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
              rw [this, pow_succ]
              ring
    exact Nat.le_of_mul_le_mul_left h5 (by omega)

abbrev Poly (N : ℕ) := Finset (Fin N) → ZMod 2

def HasDeg {N : ℕ} (p : Poly N) (D : ℕ) : Prop :=
  ∀ S : Finset (Fin N), p S ≠ 0 → S.card ≤ D

instance instDecidableHasDeg {N : ℕ} (p : Poly N) (D : ℕ) : Decidable (HasDeg p D) :=
  inferInstanceAs (Decidable (∀ S : Finset (Fin N), p S ≠ 0 → S.card ≤ D))

def monoEval {N : ℕ} (S : Finset (Fin N)) (x : Fin N → Bool) : ZMod 2 :=
  if ∀ i ∈ S, x i = true then 1 else 0

def polyEval {N : ℕ} (p : Poly N) (x : Fin N → Bool) : ZMod 2 :=
  ∑ S : Finset (Fin N), p S * monoEval S x

def boolToZ2 (b : Bool) : ZMod 2 :=
  if b = true then 1 else 0

def onePoly (N : ℕ) : Poly N :=
  fun S => if S = ∅ then 1 else 0

def varPoly {N : ℕ} (i : Fin N) : Poly N :=
  fun S => if S = {i} then 1 else 0

def mulPoly {N : ℕ} (p q : Poly N) : Poly N :=
  fun U => ∑ S : Finset (Fin N), ∑ T : Finset (Fin N), if S ∪ T = U then p S * q T else 0

def prodPoly {N : ℕ} : ∀ {k : ℕ}, (Fin k → Poly N) → Poly N
  | 0, _ => onePoly N
  | _ + 1, f => mulPoly (f 0) (prodPoly (fun i => f i.succ))

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma boolToZ2_not (b : Bool) : boolToZ2 (!b) = 1 + boolToZ2 b := by
  cases b <;> decide

lemma monoEval_empty {N : ℕ} (x : Fin N → Bool) : monoEval (∅ : Finset (Fin N)) x = 1 := by
  simp [monoEval]

lemma monoEval_singleton {N : ℕ} (i : Fin N) (x : Fin N → Bool) :
    monoEval ({i} : Finset (Fin N)) x = boolToZ2 (x i) := by
  simp [monoEval, boolToZ2]

lemma monoEval_union {N : ℕ} (S T : Finset (Fin N)) (x : Fin N → Bool) :
    monoEval (S ∪ T) x = monoEval S x * monoEval T x := by
  unfold monoEval
  by_cases hS : ∀ i ∈ S, x i = true
  · by_cases hT : ∀ i ∈ T, x i = true
    · have hST : ∀ i ∈ S ∪ T, x i = true := by
        intro i hi
        rcases Finset.mem_union.mp hi with h | h
        · exact hS i h
        · exact hT i h
      rw [if_pos hST, if_pos hS, if_pos hT, mul_one]
    · have hST : ¬ ∀ i ∈ S ∪ T, x i = true := by
        intro h
        exact hT (fun i hi => h i (Finset.mem_union_right S hi))
      rw [if_neg hST, if_pos hS, if_neg hT, mul_zero]
  · have hST : ¬ ∀ i ∈ S ∪ T, x i = true := by
      intro h
      exact hS (fun i hi => h i (Finset.mem_union_left T hi))
    rw [if_neg hST, if_neg hS, zero_mul]

lemma monoEval_insert {N : ℕ} (a : Fin N) (S : Finset (Fin N)) (x : Fin N → Bool) :
    monoEval (insert a S) x = boolToZ2 (x a) * monoEval S x := by
  rw [← Finset.singleton_union, monoEval_union, monoEval_singleton]

lemma hasDeg_mono {N D1 D2 : ℕ} {p : Poly N} (h : HasDeg p D1) (hle : D1 ≤ D2) :
    HasDeg p D2 := fun S hS => le_trans (h S hS) hle

lemma hasDeg_zero (N D : ℕ) : HasDeg (0 : Poly N) D := by
  intro S hS
  exact absurd rfl hS

lemma hasDeg_one (N D : ℕ) : HasDeg (onePoly N) D := by
  intro S hS
  unfold onePoly at hS
  by_cases h : S = ∅
  · subst h; simp
  · simp [h] at hS

lemma hasDeg_var {N : ℕ} (i : Fin N) {D : ℕ} (hD : 1 ≤ D) : HasDeg (varPoly i) D := by
  intro S hS
  unfold varPoly at hS
  by_cases h : S = {i}
  · subst h; simpa using hD
  · simp [h] at hS

lemma hasDeg_add {N D : ℕ} {p q : Poly N} (hp : HasDeg p D) (hq : HasDeg q D) :
    HasDeg (p + q) D := by
  intro S hS
  by_cases hp0 : p S = 0
  · have hq0 : q S ≠ 0 := by
      intro hq0
      apply hS
      simp [hp0, hq0]
    exact hq S hq0
  · exact hp S hp0

lemma hasDeg_sum {N D : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Poly N)
    (h : ∀ j ∈ s, HasDeg (f j) D) : HasDeg (∑ j ∈ s, f j) D := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDeg_zero N D
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasDeg_add (h a (Finset.mem_insert_self a s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma hasDeg_mul {N D1 D2 : ℕ} {p q : Poly N} (hp : HasDeg p D1) (hq : HasDeg q D2) :
    HasDeg (mulPoly p q) (D1 + D2) := by
  intro U hU
  unfold mulPoly at hU
  have h1 : ∃ S : Finset (Fin N), (∑ T : Finset (Fin N), if S ∪ T = U then p S * q T else 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hU (Finset.sum_eq_zero (fun S _ => hall S))
  rcases h1 with ⟨S, hS⟩
  have h2 : ∃ T : Finset (Fin N), (if S ∪ T = U then p S * q T else 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hS (Finset.sum_eq_zero (fun T _ => hall T))
  rcases h2 with ⟨T, hT⟩
  by_cases heq : S ∪ T = U
  · simp only [heq, ↓reduceIte] at hT
    have hpS : p S ≠ 0 := left_ne_zero_of_mul hT
    have hqT : q T ≠ 0 := right_ne_zero_of_mul hT
    rw [← heq]
    calc
      (S ∪ T).card ≤ S.card + T.card := Finset.card_union_le S T
      _ ≤ D1 + D2 := Nat.add_le_add (hp S hpS) (hq T hqT)
  · simp [heq] at hT

lemma hasDeg_prod {N D : ℕ} : ∀ {k : ℕ} (f : Fin k → Poly N),
    (∀ i, HasDeg (f i) D) → HasDeg (prodPoly f) (k * D)
  | 0, _, _ => by
    simpa [prodPoly] using hasDeg_one N 0
  | k + 1, f, hf => by
    have h1 := hasDeg_mul (hf 0) (hasDeg_prod (fun i : Fin k => f i.succ) (fun i => hf i.succ))
    have heq : D + k * D = (k + 1) * D := by ring
    simpa [prodPoly, heq] using h1

lemma polyEval_zero {N : ℕ} (x : Fin N → Bool) : polyEval (0 : Poly N) x = 0 := by
  simp [polyEval]

lemma polyEval_one {N : ℕ} (x : Fin N → Bool) : polyEval (onePoly N) x = 1 := by
  unfold polyEval onePoly
  simp [monoEval_empty]

lemma polyEval_var {N : ℕ} (i : Fin N) (x : Fin N → Bool) :
    polyEval (varPoly i) x = boolToZ2 (x i) := by
  unfold polyEval varPoly
  simp [monoEval_singleton]

lemma polyEval_add {N : ℕ} (p q : Poly N) (x : Fin N → Bool) :
    polyEval (p + q) x = polyEval p x + polyEval q x := by
  unfold polyEval
  simp [add_mul, Finset.sum_add_distrib]

lemma polyEval_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Poly N) (x : Fin N → Bool) :
    polyEval (∑ j ∈ s, f j) x = ∑ j ∈ s, polyEval (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyEval_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, polyEval_add, ih]

lemma polyEval_mul {N : ℕ} (p q : Poly N) (x : Fin N → Bool) :
    polyEval (mulPoly p q) x = polyEval p x * polyEval q x := by
  unfold polyEval mulPoly
  calc
    ∑ U : Finset (Fin N), (∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        if S ∪ T = U then p S * q T else 0) * monoEval U x
      = ∑ U : Finset (Fin N), ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
          if S ∪ T = U then p S * q T * monoEval U x else 0 := by
            congr 1; ext U
            rw [Finset.sum_mul]
            congr 1; ext S
            rw [Finset.sum_mul]
            congr 1; ext T
            split_ifs <;> simp
    _ = ∑ S : Finset (Fin N), ∑ U : Finset (Fin N), ∑ T : Finset (Fin N),
          if S ∪ T = U then p S * q T * monoEval U x else 0 := Finset.sum_comm
    _ = ∑ S : Finset (Fin N), ∑ T : Finset (Fin N), ∑ U : Finset (Fin N),
          if S ∪ T = U then p S * q T * monoEval U x else 0 := by
            congr 1; ext S; exact Finset.sum_comm
    _ = ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
          p S * q T * monoEval (S ∪ T) x := by
            congr 1; ext S; congr 1; ext T
            simp
    _ = ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
          (p S * monoEval S x) * (q T * monoEval T x) := by
            congr 1; ext S; congr 1; ext T
            rw [monoEval_union]
            ring
    _ = (∑ S : Finset (Fin N), p S * monoEval S x) *
        (∑ T : Finset (Fin N), q T * monoEval T x) := by
            rw [Finset.sum_mul_sum]

lemma polyEval_prod {N : ℕ} : ∀ {k : ℕ} (f : Fin k → Poly N) (x : Fin N → Bool),
    polyEval (prodPoly f) x = ∏ i : Fin k, polyEval (f i) x
  | 0, _, x => by simp [prodPoly, polyEval_one]
  | _ + 1, f, x => by
    rw [prodPoly, polyEval_mul, polyEval_prod, Fin.prod_univ_succ]

lemma card_finset_sum_zero_eq_half {m : ℕ} (v : Fin m → ZMod 2) (j0 : Fin m) (hj0 : v j0 = 1) :
    2 * (Finset.univ.filter (fun S : Finset (Fin m) => ∑ j ∈ S, v j = 0)).card =
      Fintype.card (Finset (Fin m)) := by
  let τ : Finset (Fin m) → Finset (Fin m) := fun S => if j0 ∈ S then S.erase j0 else insert j0 S
  have hτ_inv : ∀ S, τ (τ S) = S := by
    intro S
    dsimp only [τ]
    by_cases h : j0 ∈ S
    · simp [h, Finset.insert_erase h]
    · simp [h, Finset.erase_insert h]
  have hτ_sum : ∀ S, ∑ j ∈ τ S, v j = (∑ j ∈ S, v j) + 1 := by
    intro S
    dsimp only [τ]
    by_cases h : j0 ∈ S
    · simp only [h, ↓reduceIte]
      have h1 : ∑ j ∈ S, v j = v j0 + ∑ j ∈ S.erase j0, v j := by
        rw [← Finset.add_sum_erase S v h]
      rw [h1, hj0]
      have h2 : (1 : ZMod 2) + (1 : ZMod 2) = 0 := by decide
      calc
        ∑ j ∈ S.erase j0, v j = (1 + 1) + ∑ j ∈ S.erase j0, v j := by rw [h2, zero_add]
        _ = (1 + ∑ j ∈ S.erase j0, v j) + 1 := by ring
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_insert h, hj0, add_comm]
  let A0 := Finset.univ.filter (fun S : Finset (Fin m) => ∑ j ∈ S, v j = 0)
  let A1 := Finset.univ.filter (fun S : Finset (Fin m) => ∑ j ∈ S, v j = 1)
  have hcard_eq : A0.card = A1.card := by
    apply Finset.card_bij (fun S _ => τ S)
    · intro S hS
      simp only [A0, A1, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      rw [hτ_sum S, hS, zero_add]
    · intro S1 _ S2 _ h
      have := congrArg τ h
      rwa [hτ_inv S1, hτ_inv S2] at this
    · intro T hT
      refine ⟨τ T, ?_, hτ_inv T⟩
      simp only [A0, A1, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      rw [hτ_sum T, hT]
      decide
  have hdisj : Disjoint A0 A1 := by
    rw [Finset.disjoint_filter]
    intro S _ h0 h1
    rw [h0] at h1
    exact zero_ne_one h1
  have hunion : A0 ∪ A1 = Finset.univ := by
    ext S
    simp only [A0, A1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact zmod2_eq_zero_or_one _
  have htot : A0.card + A1.card = Fintype.card (Finset (Fin m)) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  dsimp only [A0] at hcard_eq htot
  omega

def orTarget {N m : ℕ} (g : Fin m → Poly N) (x : Fin N → Bool) : ZMod 2 :=
  if ∃ j : Fin m, polyEval (g j) x = 1 then 1 else 0

def andTarget {N m : ℕ} (g : Fin m → Poly N) (x : Fin N → Bool) : ZMod 2 :=
  if ∀ j : Fin m, polyEval (g j) x = 1 then 1 else 0

lemma approx_or_exists {N m D ℓ : ℕ} (g : Fin m → Poly N) (hdeg : ∀ j, HasDeg (g j) D) :
    ∃ p : Poly N, HasDeg p (ℓ * D) ∧
      (Finset.univ.filter (fun x : Fin N → Bool => polyEval p x ≠ orTarget g x)).card * 2 ^ ℓ ≤
        2 ^ N := by
  let approx (R : Fin ℓ → Finset (Fin m)) : Poly N :=
    onePoly N + prodPoly (fun t : Fin ℓ => onePoly N + ∑ j ∈ R t, g j)
  have happrox_deg : ∀ R, HasDeg (approx R) (ℓ * D) := by
    intro R
    apply hasDeg_add (hasDeg_one N (ℓ * D))
    apply hasDeg_prod
    intro t
    apply hasDeg_add (hasDeg_one N D)
    exact hasDeg_sum (R t) g (fun j _ => hdeg j)
  have happrox_eval : ∀ R x,
      polyEval (approx R) x = 1 + ∏ t : Fin ℓ, (1 + ∑ j ∈ R t, polyEval (g j) x) := by
    intro R x
    dsimp only [approx]
    rw [polyEval_add, polyEval_one, polyEval_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro t _
    rw [polyEval_add, polyEval_one, polyEval_sum]
  have hpoint : ∀ x : Fin N → Bool,
      (Finset.univ.filter (fun R : Fin ℓ → Finset (Fin m) =>
        polyEval (approx R) x ≠ orTarget g x)).card * 2 ^ ℓ ≤
        Fintype.card (Fin ℓ → Finset (Fin m)) := by
    intro x
    by_cases hex : ∃ j : Fin m, polyEval (g j) x = 1
    · rcases hex with ⟨j0, hj0⟩
      have htarget : orTarget g x = 1 := by
        unfold orTarget
        rw [if_pos ⟨j0, hj0⟩]
      let goodS : Finset (Finset (Fin m)) :=
        Finset.univ.filter (fun S : Finset (Fin m) => ∑ j ∈ S, polyEval (g j) x = 0)
      have hhalf := card_finset_sum_zero_eq_half (fun j => polyEval (g j) x) j0 hj0
      have hset : Finset.univ.filter (fun R : Fin ℓ → Finset (Fin m) =>
          polyEval (approx R) x ≠ orTarget g x) =
          Fintype.piFinset (fun _ : Fin ℓ => goodS) := by
        ext R
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
          goodS, happrox_eval, htarget]
        constructor
        · intro hne t
          by_contra hnz
          have h1 : ∑ j ∈ R t, polyEval (g j) x = 1 := by
            rcases zmod2_eq_zero_or_one (∑ j ∈ R t, polyEval (g j) x) with h0 | h1
            · exact absurd h0 hnz
            · exact h1
          have hprod0 : (∏ s : Fin ℓ, (1 + ∑ j ∈ R s, polyEval (g j) x)) = 0 := by
            apply Finset.prod_eq_zero (Finset.mem_univ t)
            rw [h1]
            decide
          rw [hprod0, add_zero] at hne
          exact hne rfl
        · intro hall
          have hprod1 : (∏ s : Fin ℓ, (1 + ∑ j ∈ R s, polyEval (g j) x)) = 1 := by
            apply Finset.prod_eq_one
            intro s _
            rw [hall s, add_zero]
          rw [hprod1]
          decide
      rw [hset, Fintype.card_piFinset_const]
      apply le_of_eq
      calc
        goodS.card ^ ℓ * 2 ^ ℓ = (2 * goodS.card) ^ ℓ := by rw [mul_comm, ← mul_pow]
        _ = (Fintype.card (Finset (Fin m))) ^ ℓ := by rw [hhalf]
        _ = Fintype.card (Fin ℓ → Finset (Fin m)) := by simp
    · have hall0 : ∀ j : Fin m, polyEval (g j) x = 0 := by
        intro j
        rcases zmod2_eq_zero_or_one (polyEval (g j) x) with h0 | h1
        · exact h0
        · exact absurd ⟨j, h1⟩ hex
      have htarget : orTarget g x = 0 := by
        unfold orTarget
        rw [if_neg hex]
      have hempty : Finset.univ.filter (fun R : Fin ℓ → Finset (Fin m) =>
          polyEval (approx R) x ≠ orTarget g x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro R _
        push Not
        rw [happrox_eval, htarget]
        have hprod1 : (∏ t : Fin ℓ, (1 + ∑ j ∈ R t, polyEval (g j) x)) = 1 := by
          apply Finset.prod_eq_one
          intro t _
          simp [hall0]
        rw [hprod1]
        decide
      rw [hempty, Finset.card_empty, zero_mul]
      exact Nat.zero_le _
  let errCount (R : Fin ℓ → Finset (Fin m)) : ℕ :=
    (Finset.univ.filter (fun x : Fin N → Bool => polyEval (approx R) x ≠ orTarget g x)).card
  have hsum_swap :
      ∑ R : Fin ℓ → Finset (Fin m), errCount R =
        ∑ x : Fin N → Bool,
          (Finset.univ.filter (fun R : Fin ℓ → Finset (Fin m) =>
            polyEval (approx R) x ≠ orTarget g x)).card := by
    simp only [errCount, Finset.card_filter]
    exact Finset.sum_comm
  have hsum_bound :
      ∑ R : Fin ℓ → Finset (Fin m), (errCount R * 2 ^ ℓ) ≤
        ∑ _R : Fin ℓ → Finset (Fin m), 2 ^ N := by
    calc
      ∑ R : Fin ℓ → Finset (Fin m), (errCount R * 2 ^ ℓ)
          = (∑ R : Fin ℓ → Finset (Fin m), errCount R) * 2 ^ ℓ := by rw [Finset.sum_mul]
      _ = (∑ x : Fin N → Bool,
            (Finset.univ.filter (fun R : Fin ℓ → Finset (Fin m) =>
              polyEval (approx R) x ≠ orTarget g x)).card) * 2 ^ ℓ := by rw [hsum_swap]
      _ = ∑ x : Fin N → Bool,
            (Finset.univ.filter (fun R : Fin ℓ → Finset (Fin m) =>
              polyEval (approx R) x ≠ orTarget g x)).card * 2 ^ ℓ := by rw [Finset.sum_mul]
      _ ≤ ∑ _x : Fin N → Bool, Fintype.card (Fin ℓ → Finset (Fin m)) :=
            Finset.sum_le_sum (fun x _ => hpoint x)
      _ = 2 ^ N * Fintype.card (Fin ℓ → Finset (Fin m)) := by
            simp [Finset.sum_const]
      _ = ∑ _R : Fin ℓ → Finset (Fin m), 2 ^ N := by
            simp [Finset.sum_const, mul_comm]
  have hne : (Finset.univ : Finset (Fin ℓ → Finset (Fin m))).Nonempty :=
    ⟨fun _ => ∅, Finset.mem_univ _⟩
  obtain ⟨R0, _, hR0⟩ := Finset.exists_le_of_sum_le hne hsum_bound
  exact ⟨approx R0, happrox_deg R0, hR0⟩

lemma approx_and_exists {N m D ℓ : ℕ} (g : Fin m → Poly N) (hdeg : ∀ j, HasDeg (g j) D) :
    ∃ p : Poly N, HasDeg p (ℓ * D) ∧
      (Finset.univ.filter (fun x : Fin N → Bool => polyEval p x ≠ andTarget g x)).card * 2 ^ ℓ ≤
        2 ^ N := by
  let g' : Fin m → Poly N := fun j => onePoly N + g j
  have hdeg' : ∀ j, HasDeg (g' j) D := fun j => hasDeg_add (hasDeg_one N D) (hdeg j)
  obtain ⟨p', hp'deg, hp'err⟩ := approx_or_exists (ℓ := ℓ) g' hdeg'
  refine ⟨onePoly N + p', hasDeg_add (hasDeg_one N (ℓ * D)) hp'deg, ?_⟩
  have hfilter :
      Finset.univ.filter (fun x : Fin N → Bool => polyEval (onePoly N + p') x ≠ andTarget g x) =
      Finset.univ.filter (fun x : Fin N → Bool => polyEval p' x ≠ orTarget g' x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, polyEval_add, polyEval_one]
    have htarget : andTarget g x = 1 + orTarget g' x := by
      unfold andTarget orTarget g'
      by_cases hall : ∀ j : Fin m, polyEval (g j) x = 1
      · have hno : ¬ ∃ j : Fin m, polyEval (onePoly N + g j) x = 1 := by
          rintro ⟨j, hj⟩
          rw [polyEval_add, polyEval_one, hall j] at hj
          exact absurd hj (by decide)
        rw [if_pos hall, if_neg hno, add_zero]
      · have hex : ∃ j : Fin m, polyEval (onePoly N + g j) x = 1 := by
          push Not at hall
          rcases hall with ⟨j, hj⟩
          refine ⟨j, ?_⟩
          rw [polyEval_add, polyEval_one]
          rcases zmod2_eq_zero_or_one (polyEval (g j) x) with h0 | h1
          · rw [h0, add_zero]
          · exact absurd h1 hj
        rw [if_neg hall, if_pos hex]
        decide
    rw [htarget]
    constructor
    · intro h hEq
      apply h
      rw [hEq]
    · intro h hEq
      apply h
      have := congrArg (fun z => (1 : ZMod 2) + z) hEq
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simpa [← add_assoc, h11] using this
  rw [hfilter]
  exact hp'err

lemma list_getD_append_left {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD, List.getElem?_append_left hi]

lemma list_getD_append_right {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD, List.getElem?_append_right hi]

lemma foldr_max_ge_mem (l : List ℕ) (a : ℕ) (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at ha
  | cons b bs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact le_max_left a _
    · exact le_trans (ih hmem) (le_max_right b _)

lemma list_any_id_eq_orTarget {N m : ℕ} (g : Fin m → Poly N) (x : Fin N → Bool)
    (b : Fin m → Bool) (hb : ∀ j, polyEval (g j) x = boolToZ2 (b j)) :
    boolToZ2 ((List.ofFn b).any id) = orTarget g x := by
  unfold boolToZ2 orTarget
  by_cases h : (List.ofFn b).any id = true
  · rw [if_pos h]
    rw [List.any_eq_true] at h
    rcases h with ⟨v, hv, rfl⟩
    rw [List.mem_ofFn] at hv
    rcases hv with ⟨j, hj⟩
    have hex : ∃ j : Fin m, polyEval (g j) x = 1 := ⟨j, by rw [hb j, hj]; rfl⟩
    rw [if_pos hex]
  · rw [if_neg h]
    have hno : ¬ ∃ j : Fin m, polyEval (g j) x = 1 := by
      rintro ⟨j, hj⟩
      rw [hb j] at hj
      have hbj : b j = true := by
        cases hbv : b j
        · rw [hbv] at hj; exact absurd hj (by decide)
        · rfl
      apply h
      rw [List.any_eq_true]
      exact ⟨true, List.mem_ofFn.mpr ⟨j, hbj⟩, rfl⟩
    rw [if_neg hno]

lemma list_all_id_eq_andTarget {N m : ℕ} (g : Fin m → Poly N) (x : Fin N → Bool)
    (b : Fin m → Bool) (hb : ∀ j, polyEval (g j) x = boolToZ2 (b j)) :
    boolToZ2 ((List.ofFn b).all id) = andTarget g x := by
  unfold boolToZ2 andTarget
  by_cases h : (List.ofFn b).all id = true
  · rw [if_pos h]
    rw [List.all_eq_true] at h
    have hall : ∀ j : Fin m, polyEval (g j) x = 1 := by
      intro j
      have hbj : b j = true := h (b j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
      rw [hb j, hbj]; rfl
    rw [if_pos hall]
  · rw [if_neg h]
    have hno : ¬ ∀ j : Fin m, polyEval (g j) x = 1 := by
      intro hall
      apply h
      rw [List.all_eq_true]
      intro v hv
      rw [List.mem_ofFn] at hv
      rcases hv with ⟨j, rfl⟩
      have hj := hall j
      rw [hb j] at hj
      cases hbv : b j
      · rw [hbv] at hj; exact absurd hj (by decide)
      · rfl
    rw [if_neg hno]

lemma gates_approx {N ℓ : ℕ} (hℓ : 1 ≤ ℓ) (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∃ (ps : List (Poly N)) (E : Finset (Fin N → Bool)),
      ps.length = N + gs.length ∧
      (∀ i, HasDeg (ps.getD i 0)
        (ℓ ^ ((gs.foldl (fun d g => d ++ [(g.inputs.map fun idx => d.getD idx 0).foldr max 0 + 1])
          (List.replicate N 0)).getD i 0))) ∧
      (∀ x : Fin N → Bool, x ∉ E → ∀ i,
        polyEval (ps.getD i 0) x =
          boolToZ2 ((gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun idx => w.getD idx false)])
            (List.ofFn x)).getD i false)) ∧
      E.card * 2 ^ ℓ ≤ gs.length * 2 ^ N := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨List.ofFn (fun i : Fin N => varPoly i), ∅, ?_, ?_, ?_, ?_⟩
    · simp
    · intro i
      simp only [List.foldl_nil]
      by_cases hi : i < N
      · have hget : (List.ofFn (fun j : Fin N => varPoly j)).getD i 0 = varPoly ⟨i, hi⟩ := by
          simp [List.getD, hi]
        have hdget : (List.replicate N 0).getD i 0 = 0 := by
          simp [List.getD, hi]
        rw [hget, hdget, Nat.pow_zero]
        exact hasDeg_var ⟨i, hi⟩ (le_refl 1)
      · have hget : (List.ofFn (fun j : Fin N => varPoly j)).getD i 0 = 0 := by
          simp [List.getD, hi]
        rw [hget]
        exact hasDeg_zero N _
    · intro x _ i
      simp only [List.foldl_nil]
      by_cases hi : i < N
      · have hget1 : (List.ofFn (fun j : Fin N => varPoly j)).getD i 0 = varPoly ⟨i, hi⟩ := by
          simp [List.getD, hi]
        have hget2 : (List.ofFn x).getD i false = x ⟨i, hi⟩ := by
          simp [List.getD, hi]
        rw [hget1, hget2, polyEval_var]
      · have hget1 : (List.ofFn (fun j : Fin N => varPoly j)).getD i 0 = 0 := by
          simp [List.getD, hi]
        have hget2 : (List.ofFn x).getD i false = false := by
          simp [List.getD, hi]
        rw [hget1, hget2, polyEval_zero]
        rfl
    · simp
  | append_singleton gs g ih =>
    have hgs_prev : ∀ g' ∈ gs, g'.op = GateOp.and ∨ g'.op = GateOp.or :=
      fun g' hg' => hgs g' (List.mem_append_left [g] hg')
    have hg_op : g.op = GateOp.and ∨ g.op = GateOp.or :=
      hgs g (List.mem_append_right gs (List.mem_singleton_self g))
    obtain ⟨ps, E, hps_len, hps_deg, hps_eval, hE_card⟩ := ih hgs_prev
    let ds := gs.foldl (fun d g' => d ++ [(g'.inputs.map fun idx => d.getD idx 0).foldr max 0 + 1])
      (List.replicate N 0)
    have hds_len : ds.length = N + gs.length := by
      have hfold : ∀ (l : List Gate) (init : List ℕ),
          (l.foldl (fun d g' => d ++ [(g'.inputs.map fun idx => d.getD idx 0).foldr max 0 + 1]) init).length =
            init.length + l.length := by
        intro l
        induction l using List.reverseRecOn with
        | nil => intro init; simp
        | append_singleton l' g' ihl =>
          intro init
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
            List.length_singleton, ihl, List.length_append, List.length_singleton]
          omega
      simpa [ds] using hfold gs (List.replicate N 0)
    have hws_len : ∀ x : Fin N → Bool,
        (gs.foldl (fun w g' => w ++ [g'.op.eval (g'.inputs.map fun idx => w.getD idx false)])
          (List.ofFn x)).length = N + gs.length := by
      intro x
      have hfold : ∀ (l : List Gate) (init : List Bool),
          (l.foldl (fun w g' => w ++ [g'.op.eval (g'.inputs.map fun idx => w.getD idx false)]) init).length =
            init.length + l.length := by
        intro l
        induction l using List.reverseRecOn with
        | nil => intro init; simp
        | append_singleton l' g' ihl =>
          intro init
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
            List.length_singleton, ihl, List.length_append, List.length_singleton]
          omega
      simpa using hfold gs (List.ofFn x)
    let D : ℕ := (g.inputs.map fun idx => ds.getD idx 0).foldr max 0
    let m : ℕ := g.inputs.length
    let q : Fin m → Poly N := fun j => ps.getD (g.inputs.get j) 0
    have hq_deg : ∀ j : Fin m, HasDeg (q j) (ℓ ^ D) := by
      intro j
      have hmem : ds.getD (g.inputs.get j) 0 ∈ g.inputs.map (fun idx => ds.getD idx 0) :=
        List.mem_map.mpr ⟨g.inputs.get j, List.get_mem _ _, rfl⟩
      have hle : ds.getD (g.inputs.get j) 0 ≤ D := foldr_max_ge_mem _ _ hmem
      exact hasDeg_mono (hps_deg (g.inputs.get j)) (Nat.pow_le_pow_right hℓ hle)
    have hstep : ∃ (pnew : Poly N) (Enew : Finset (Fin N → Bool)),
        HasDeg pnew (ℓ ^ (D + 1)) ∧
        (∀ x : Fin N → Bool, x ∉ E → x ∉ Enew →
          polyEval pnew x = boolToZ2 (g.op.eval (g.inputs.map fun idx =>
            (gs.foldl (fun w g' => w ++ [g'.op.eval (g'.inputs.map fun idx => w.getD idx false)])
              (List.ofFn x)).getD idx false))) ∧
        Enew.card * 2 ^ ℓ ≤ 2 ^ N := by
      have hpow : ℓ * ℓ ^ D = ℓ ^ (D + 1) := by rw [pow_succ, mul_comm]
      rcases hg_op with hop | hop
      · obtain ⟨pnew, hpnew_deg, hpnew_err⟩ := approx_and_exists (ℓ := ℓ) q hq_deg
        rw [hpow] at hpnew_deg
        refine ⟨pnew, Finset.univ.filter (fun x => polyEval pnew x ≠ andTarget q x),
          hpnew_deg, ?_, hpnew_err⟩
        intro x hxE hxEnew
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hxEnew
        rw [hxEnew, hop]
        let wsx := gs.foldl (fun w g' => w ++ [g'.op.eval (g'.inputs.map fun idx => w.getD idx false)])
          (List.ofFn x)
        let b : Fin m → Bool := fun j => wsx.getD (g.inputs.get j) false
        have hmap : g.inputs.map (fun idx => wsx.getD idx false) = List.ofFn b := by
          apply List.ext_getElem
          · simp [m]
          · intro k hk1 hk2
            simp [b]
        rw [hmap]
        have hb : ∀ j : Fin m, polyEval (q j) x = boolToZ2 (b j) :=
          fun j => hps_eval x hxE (g.inputs.get j)
        exact (list_all_id_eq_andTarget q x b hb).symm
      · obtain ⟨pnew, hpnew_deg, hpnew_err⟩ := approx_or_exists (ℓ := ℓ) q hq_deg
        rw [hpow] at hpnew_deg
        refine ⟨pnew, Finset.univ.filter (fun x => polyEval pnew x ≠ orTarget q x),
          hpnew_deg, ?_, hpnew_err⟩
        intro x hxE hxEnew
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hxEnew
        rw [hxEnew, hop]
        let wsx := gs.foldl (fun w g' => w ++ [g'.op.eval (g'.inputs.map fun idx => w.getD idx false)])
          (List.ofFn x)
        let b : Fin m → Bool := fun j => wsx.getD (g.inputs.get j) false
        have hmap : g.inputs.map (fun idx => wsx.getD idx false) = List.ofFn b := by
          apply List.ext_getElem
          · simp [m]
          · intro k hk1 hk2
            simp [b]
        rw [hmap]
        have hb : ∀ j : Fin m, polyEval (q j) x = boolToZ2 (b j) :=
          fun j => hps_eval x hxE (g.inputs.get j)
        exact (list_any_id_eq_orTarget q x b hb).symm
    obtain ⟨pnew, Enew, hpnew_deg, hpnew_eval, hEnew_card⟩ := hstep
    refine ⟨ps ++ [pnew], E ∪ Enew, ?_, ?_, ?_, ?_⟩
    · simp [hps_len]; omega
    · intro i
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change HasDeg ((ps ++ [pnew]).getD i 0) (ℓ ^ ((ds ++ [D + 1]).getD i 0))
      by_cases hi : i < N + gs.length
      · rw [list_getD_append_left ps [pnew] i 0 (by omega),
            list_getD_append_left ds [D + 1] i 0 (by omega)]
        exact hps_deg i
      · by_cases heq : i = N + gs.length
        · subst heq
          rw [list_getD_append_right ps [pnew] (N + gs.length) 0 (by omega),
              list_getD_append_right ds [D + 1] (N + gs.length) 0 (by omega),
              hps_len, hds_len, Nat.sub_self]
          simpa [List.getD] using hpnew_deg
        · rw [list_getD_append_right ps [pnew] i 0 (by omega)]
          have hnone : ([pnew] : List (Poly N)).getD (i - ps.length) 0 = 0 := by
            rw [List.getD, List.getElem?_eq_none (by simp; omega)]
            rfl
          rw [hnone]
          exact hasDeg_zero N _
    · intro x hx i
      have hxE : x ∉ E := fun h => hx (Finset.mem_union_left Enew h)
      have hxEnew : x ∉ Enew := fun h => hx (Finset.mem_union_right E h)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      let wsx := gs.foldl (fun w g' => w ++ [g'.op.eval (g'.inputs.map fun idx => w.getD idx false)])
        (List.ofFn x)
      let vnew := g.op.eval (g.inputs.map fun idx => wsx.getD idx false)
      change polyEval ((ps ++ [pnew]).getD i 0) x = boolToZ2 ((wsx ++ [vnew]).getD i false)
      have hwsx_len : wsx.length = N + gs.length := hws_len x
      by_cases hi : i < N + gs.length
      · rw [list_getD_append_left ps [pnew] i 0 (by omega),
            list_getD_append_left wsx [vnew] i false (by omega)]
        exact hps_eval x hxE i
      · by_cases heq : i = N + gs.length
        · subst heq
          rw [list_getD_append_right ps [pnew] (N + gs.length) 0 (by omega),
              list_getD_append_right wsx [vnew] (N + gs.length) false (by omega),
              hps_len, hwsx_len, Nat.sub_self]
          simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
          exact hpnew_eval x hxE hxEnew
        · rw [list_getD_append_right ps [pnew] i 0 (by omega),
              list_getD_append_right wsx [vnew] i false (by omega)]
          have hnone1 : ([pnew] : List (Poly N)).getD (i - ps.length) 0 = 0 := by
            rw [List.getD, List.getElem?_eq_none (by simp; omega)]
            rfl
          have hnone2 : ([vnew] : List Bool).getD (i - wsx.length) false = false := by
            rw [List.getD, List.getElem?_eq_none (by simp; omega)]
            rfl
          rw [hnone1, hnone2, polyEval_zero]
          rfl
    · calc
        (E ∪ Enew).card * 2 ^ ℓ ≤ (E.card + Enew.card) * 2 ^ ℓ :=
          Nat.mul_le_mul_right _ (Finset.card_union_le E Enew)
        _ = E.card * 2 ^ ℓ + Enew.card * 2 ^ ℓ := by ring
        _ ≤ gs.length * 2 ^ N + 2 ^ N := Nat.add_le_add hE_card hEnew_card
        _ = (gs ++ [g]).length * 2 ^ N := by simp; ring

lemma circuit_approx {N ℓ : ℕ} (hℓ : 1 ≤ ℓ) (C : Circuit)
    (hC : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∃ (p : Poly N) (E : Finset (Fin N → Bool)),
      HasDeg p (ℓ ^ C.depth N) ∧
      (∀ x : Fin N → Bool, x ∉ E → polyEval p x = boolToZ2 (C.eval (List.ofFn x))) ∧
      E.card * 2 ^ ℓ ≤ C.size * 2 ^ N := by
  obtain ⟨ps, E, _, hdeg, heval, hcard⟩ := gates_approx (N := N) hℓ C.gates hC
  refine ⟨ps.getD C.output 0, E, hdeg C.output, ?_, hcard⟩
  intro x hx
  exact heval x hx C.output

def wt {N : ℕ} (x : Fin N → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => x i = true)).card

def supp {N : ℕ} (x : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter (fun i : Fin N => x i = true)

def indicator {N : ℕ} (S : Finset (Fin N)) : Fin N → Bool :=
  fun i => decide (i ∈ S)

lemma indicator_supp {N : ℕ} (x : Fin N → Bool) : indicator (supp x) = x := by
  ext i
  simp [indicator, supp]

lemma monoEval_eq_one_iff_subset {N : ℕ} (S : Finset (Fin N)) (x : Fin N → Bool) :
    monoEval S x = 1 ↔ S ⊆ supp x := by
  unfold monoEval supp
  constructor
  · intro h i hi
    have hall : ∀ j ∈ S, x j = true := by
      by_contra hno
      rw [if_neg hno] at h
      exact zero_ne_one h
    simp [hall i hi]
  · intro hsub
    have hall : ∀ j ∈ S, x j = true := by
      intro j hj
      have := hsub hj
      simpa using this
    rw [if_pos hall]

lemma interp_le {N : ℕ} (k : ℕ) (f : (Fin N → Bool) → ZMod 2) :
    ∃ q : Poly N, HasDeg q k ∧ ∀ x : Fin N → Bool, wt x ≤ k → polyEval q x = f x := by
  induction k with
  | zero =>
    let q : Poly N := fun S => if S = ∅ then f (fun _ => false) else 0
    refine ⟨q, ?_, ?_⟩
    · intro S hS
      dsimp only [q] at hS
      by_cases h : S = ∅
      · subst h; simp
      · simp [h] at hS
    · intro x hx
      have hx0 : x = fun _ => false := by
        ext i
        by_contra hne
        have htrue : x i = true := by
          cases hxi : x i
          · exact absurd hxi hne
          · rfl
        have hmem : i ∈ Finset.univ.filter (fun j : Fin N => x j = true) := by simp [htrue]
        have hpos : 0 < wt x := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      subst hx0
      unfold polyEval q
      simp [monoEval_empty]
  | succ k ih =>
    obtain ⟨q0, hq0_deg, hq0_eval⟩ := ih
    let δ : Poly N := fun S =>
      if S.card = k + 1 then f (indicator S) + polyEval q0 (indicator S) else 0
    refine ⟨q0 + δ, ?_, ?_⟩
    · apply hasDeg_add (hasDeg_mono hq0_deg (Nat.le_succ k))
      intro S hS
      dsimp only [δ] at hS
      by_cases h : S.card = k + 1
      · omega
      · simp [h] at hS
    · intro x hx
      rw [polyEval_add]
      by_cases hle : wt x ≤ k
      · have hδ0 : polyEval δ x = 0 := by
          unfold polyEval δ
          apply Finset.sum_eq_zero
          intro S _
          by_cases hcard : S.card = k + 1
          · have hnsub : ¬ S ⊆ supp x := by
              intro hsub
              have : S.card ≤ wt x := Finset.card_le_card hsub
              omega
            have hm0 : monoEval S x = 0 := by
              rcases zmod2_eq_zero_or_one (monoEval S x) with h0 | h1
              · exact h0
              · exact absurd ((monoEval_eq_one_iff_subset S x).mp h1) hnsub
            simp [hm0]
          · simp [hcard]
        rw [hδ0, add_zero, hq0_eval x hle]
      · have heq : wt x = k + 1 := by omega
        have hδ : polyEval δ x = f x + polyEval q0 x := by
          unfold polyEval
          rw [Finset.sum_eq_single (supp x)]
          · have hcard : (supp x).card = k + 1 := heq
            have hm1 : monoEval (supp x) x = 1 :=
              (monoEval_eq_one_iff_subset _ _).mpr (Finset.Subset.refl _)
            dsimp only [δ]
            rw [if_pos hcard, hm1, mul_one, indicator_supp]
            rfl
          · intro S _ hSne
            dsimp only [δ]
            by_cases hcard : S.card = k + 1
            · have hnsub : ¬ S ⊆ supp x := by
                intro hsub
                have hcle : (supp x).card ≤ S.card := by
                  have hsc : (supp x).card = k + 1 := heq
                  omega
                exact hSne (Finset.eq_of_subset_of_card_le hsub hcle)
              have hm0 : monoEval S x = 0 := by
                rcases zmod2_eq_zero_or_one (monoEval S x) with h0 | h1
                · exact h0
                · exact absurd ((monoEval_eq_one_iff_subset S x).mp h1) hnsub
              rw [hm0, mul_zero]
            · rw [if_neg hcard, zero_mul]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [hδ]
        have hself := zmod2_add_self (polyEval q0 x)
        calc
          polyEval q0 x + (f x + polyEval q0 x) = (polyEval q0 x + polyEval q0 x) + f x := by ring
          _ = f x := by rw [hself, zero_add]

def flipPoly {N : ℕ} (q : Poly N) : Poly N :=
  fun T => ∑ S : Finset (Fin N), if T ⊆ S then q S else 0

lemma hasDeg_flipPoly {N D : ℕ} {q : Poly N} (hq : HasDeg q D) : HasDeg (flipPoly q) D := by
  intro T hT
  unfold flipPoly at hT
  have hex : ∃ S : Finset (Fin N), (if T ⊆ S then q S else 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hT (Finset.sum_eq_zero (fun S _ => hall S))
  rcases hex with ⟨S, hS⟩
  by_cases hsub : T ⊆ S
  · simp only [hsub, ↓reduceIte] at hS
    exact le_trans (Finset.card_le_card hsub) (hq S hS)
  · simp [hsub] at hS

lemma sum_powerset_monoEval {N : ℕ} (S : Finset (Fin N)) (x : Fin N → Bool) :
    (∑ T ∈ S.powerset, monoEval T x) = monoEval S (fun i => !(x i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [monoEval_empty]
  | insert a S ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h2 : ∑ T ∈ S.powerset, monoEval (insert a T) x =
            boolToZ2 (x a) * ∑ T ∈ S.powerset, monoEval T x := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro T _
          exact monoEval_insert a T x
        calc
          (∑ T ∈ S.powerset, monoEval T x) + ∑ T ∈ S.powerset, monoEval (insert a T) x
              = 1 * (∑ T ∈ S.powerset, monoEval T x) +
                  boolToZ2 (x a) * (∑ T ∈ S.powerset, monoEval T x) := by rw [one_mul, h2]
          _ = (1 + boolToZ2 (x a)) * (∑ T ∈ S.powerset, monoEval T x) := by ring
          _ = boolToZ2 (!(x a)) * monoEval S (fun i => !(x i)) := by rw [← boolToZ2_not, ih]
          _ = monoEval (insert a S) (fun i => !(x i)) :=
                (monoEval_insert a S (fun i => !(x i))).symm
      · intro T1 hT1 T2 hT2 heq
        have ha1 : a ∉ T1 := fun h => ha (Finset.mem_powerset.mp hT1 h)
        have ha2 : a ∉ T2 := fun h => ha (Finset.mem_powerset.mp hT2 h)
        have := congrArg (fun U => U.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro U hU1 hU2
      rw [Finset.mem_image] at hU2
      rcases hU2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self a T))

lemma polyEval_flipPoly {N : ℕ} (q : Poly N) (x : Fin N → Bool) :
    polyEval (flipPoly q) x = polyEval q (fun i => !(x i)) := by
  unfold polyEval flipPoly
  calc
    ∑ T : Finset (Fin N), (∑ S : Finset (Fin N), if T ⊆ S then q S else 0) * monoEval T x
      = ∑ T : Finset (Fin N), ∑ S : Finset (Fin N),
          if T ⊆ S then q S * monoEval T x else 0 := by
            congr 1; ext T
            rw [Finset.sum_mul]
            congr 1; ext S
            split_ifs <;> simp
    _ = ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
          if T ⊆ S then q S * monoEval T x else 0 := Finset.sum_comm
    _ = ∑ S : Finset (Fin N), q S * (∑ T ∈ S.powerset, monoEval T x) := by
          congr 1; ext S
          rw [Finset.mul_sum, ← Finset.sum_filter]
          apply Finset.sum_congr
          · ext T; simp [Finset.mem_powerset]
          · intro T _; rfl
    _ = ∑ S : Finset (Fin N), q S * monoEval S (fun i => !(x i)) := by
          congr 1; ext S; rw [sum_powerset_monoEval]

lemma wt_not {N : ℕ} (x : Fin N → Bool) : wt (fun i => !(x i)) + wt x = N := by
  unfold wt
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin N => (!(x i)) = true))
      (Finset.univ.filter (fun i : Fin N => x i = true)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    simp [h2] at h1
  have hunion : Finset.univ.filter (fun i : Fin N => (!(x i)) = true) ∪
      Finset.univ.filter (fun i : Fin N => x i = true) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases x i <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

lemma interp_gt {N M : ℕ} (f : (Fin N → Bool) → ZMod 2) :
    ∃ q : Poly N, HasDeg q (N - M - 1) ∧ ∀ x : Fin N → Bool, M < wt x → polyEval q x = f x := by
  obtain ⟨q0, hq0_deg, hq0_eval⟩ := interp_le (N - M - 1) (fun y : Fin N → Bool => f (fun i => !(y i)))
  refine ⟨flipPoly q0, hasDeg_flipPoly hq0_deg, ?_⟩
  intro x hx
  rw [polyEval_flipPoly]
  have hwt : wt (fun i => !(x i)) ≤ N - M - 1 := by
    have hsum := wt_not x
    omega
  have hev := hq0_eval (fun i => !(x i)) hwt
  simpa using hev

lemma card_hasDeg_eq {N D : ℕ} :
    Fintype.card {p : Poly N // HasDeg p D} =
      2 ^ (Finset.univ.filter (fun S : Finset (Fin N) => S.card ≤ D)).card := by
  let e : {p : Poly N // HasDeg p D} ≃ ({S : Finset (Fin N) // S.card ≤ D} → ZMod 2) :=
    { toFun := fun p S => p.1 S.1
      invFun := fun f =>
        ⟨fun S => if h : S.card ≤ D then f ⟨S, h⟩ else 0, by
          intro S hS
          by_cases h : S.card ≤ D
          · exact h
          · simp [h] at hS⟩
      left_inv := by
        rintro ⟨p, hp⟩
        apply Subtype.ext
        ext S
        by_cases h : S.card ≤ D
        · simp [h]
        · simp only [h, ↓reduceDIte]
          by_contra hne
          exact h (hp S (Ne.symm hne))
      right_inv := by
        intro f
        ext ⟨S, hS⟩
        simp [hS] }
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_subtype]

lemma two_mul_card_lt_middle {N : ℕ} :
    2 * (Finset.univ.filter (fun S : Finset (Fin N) => S.card < N / 2)).card ≤ 2 ^ N := by
  let A := Finset.univ.filter (fun S : Finset (Fin N) => S.card < N / 2)
  let B := Finset.univ.filter (fun S : Finset (Fin N) => N / 2 ≤ S.card)
  have hle : A.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (fun S : Finset (Fin N) => Sᶜ)
    · intro S hS
      simp only [A, B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    · intro S1 _ S2 _ h
      exact compl_injective h
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro S _ h1 h2
    omega
  have hunion : A ∪ B = Finset.univ := by
    ext S
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have htot : A.card + B.card = 2 ^ N := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  dsimp only [A] at hle htot
  omega

lemma card_filter_le_bound {N K : ℕ} :
    2 * (Finset.univ.filter (fun S : Finset (Fin N) => S.card ≤ N / 2 + K)).card ≤
      2 ^ N + 2 * (K + 1) * Nat.choose N (N / 2) := by
  let M := N / 2
  let A := Finset.univ.filter (fun S : Finset (Fin N) => S.card < M)
  let B := Finset.univ.filter (fun S : Finset (Fin N) => M ≤ S.card ∧ S.card ≤ M + K)
  have hsub : Finset.univ.filter (fun S : Finset (Fin N) => S.card ≤ M + K) ⊆ A ∪ B := by
    intro S hS
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    omega
  have hcard1 : (Finset.univ.filter (fun S : Finset (Fin N) => S.card ≤ M + K)).card ≤
      A.card + B.card := le_trans (Finset.card_le_card hsub) (Finset.card_union_le A B)
  have hB : B.card ≤ (K + 1) * Nat.choose N M := by
    have hB_eq : B = (Finset.Icc M (M + K)).biUnion
        (fun j => Finset.univ.filter (fun S : Finset (Fin N) => S.card = j)) := by
      ext S
      simp [B]
    rw [hB_eq]
    calc
      ((Finset.Icc M (M + K)).biUnion
          (fun j => Finset.univ.filter (fun S : Finset (Fin N) => S.card = j))).card
        ≤ ∑ j ∈ Finset.Icc M (M + K),
            (Finset.univ.filter (fun S : Finset (Fin N) => S.card = j)).card :=
              Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.Icc M (M + K), Nat.choose N M := by
            apply Finset.sum_le_sum
            intro j _
            have hpow : Finset.univ.filter (fun S : Finset (Fin N) => S.card = j) =
                Finset.powersetCard j (Finset.univ : Finset (Fin N)) := by
              ext S
              simp [Finset.mem_powersetCard]
            rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_middle j N
      _ = (K + 1) * Nat.choose N M := by
            simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
            have : M + K + 1 - M = K + 1 := by omega
            rw [this]
  have hA := two_mul_card_lt_middle (N := N)
  dsimp only [A, M] at hA hcard1 hB
  linarith

lemma card_wt_eq {N k : ℕ} :
    (Finset.univ.filter (fun x : Fin N → Bool => wt x = k)).card = Nat.choose N k := by
  have hbij : (Finset.univ.filter (fun x : Fin N → Bool => wt x = k)).card =
      (Finset.powersetCard k (Finset.univ : Finset (Fin N))).card := by
    apply Finset.card_bij (fun x _ => supp x)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp [Finset.mem_powersetCard, supp, wt] at hx ⊢
      exact hx
    · intro x1 _ x2 _ h
      have := congrArg indicator h
      rwa [indicator_supp, indicator_supp] at this
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨indicator S, ?_, ?_⟩
      · have hwt : wt (indicator S) = S.card := by
          unfold wt
          have heq : Finset.univ.filter (fun i : Fin N => indicator S i = true) = S := by
            ext i; simp [indicator]
          rw [heq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hwt]
        exact hS.2
      · ext i; simp [supp, indicator]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma counting_bound {N D : ℕ} {P : Poly N} {E : Finset (Fin N → Bool)}
    (hP : HasDeg P D)
    (hLow : ∀ x : Fin N → Bool, x ∉ E → wt x < N / 2 → polyEval P x = 0)
    (hHigh : ∀ x : Fin N → Bool, x ∉ E → N / 2 < wt x → polyEval P x = 1) :
    2 ^ N ≤ 2 * (D + 2) * Nat.choose N (N / 2) + 2 * E.card := by
  let M := N / 2
  let U : Finset (Fin N → Bool) := Finset.univ.filter (fun x => wt x ≠ M ∧ x ∉ E)
  let φ : {q : Poly N // HasDeg q (M + D)} → ({x : Fin N → Bool // x ∈ U} → ZMod 2) :=
    fun q x => polyEval q.1 x.1
  have hsurj : Function.Surjective φ := by
    intro g
    let g' : (Fin N → Bool) → ZMod 2 := fun x => if hx : x ∈ U then g ⟨x, hx⟩ else 0
    obtain ⟨q1, hq1_deg, hq1_eval⟩ := interp_le M g'
    obtain ⟨q2, hq2_deg, hq2_eval⟩ := interp_gt (N := N) (M := M) g'
    have hq2_degM : HasDeg q2 M := hasDeg_mono hq2_deg (by omega)
    let q : Poly N := mulPoly q1 (onePoly N + P) + mulPoly q2 P
    have hq_deg : HasDeg q (M + D) := by
      apply hasDeg_add
      · exact hasDeg_mul hq1_deg (hasDeg_add (hasDeg_one N D) hP)
      · exact hasDeg_mul hq2_degM hP
    refine ⟨⟨q, hq_deg⟩, ?_⟩
    ext ⟨x, hxU⟩
    have hxU' := hxU
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hxU'
    rcases hxU' with ⟨hneM, hxE⟩
    dsimp only [φ, q]
    rw [polyEval_add, polyEval_mul, polyEval_mul, polyEval_add, polyEval_one]
    rcases lt_or_gt_of_ne hneM with hlt | hgt
    · have hPx : polyEval P x = 0 := hLow x hxE hlt
      rw [hPx, add_zero, mul_one, mul_zero, add_zero, hq1_eval x (le_of_lt hlt)]
      simp [g', hxU]
    · have hPx : polyEval P x = 1 := hHigh x hxE hgt
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [hPx, h11, mul_zero, zero_add, mul_one, hq2_eval x hgt]
      simp [g', hxU]
  have hcard_le : Fintype.card ({x : Fin N → Bool // x ∈ U} → ZMod 2) ≤
      Fintype.card {q : Poly N // HasDeg q (M + D)} :=
    Fintype.card_le_of_surjective φ hsurj
  rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, card_hasDeg_eq] at hcard_le
  have hU_le : U.card ≤ (Finset.univ.filter (fun S : Finset (Fin N) => S.card ≤ M + D)).card :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hcard_le
  have hcover : (Finset.univ : Finset (Fin N → Bool)) ⊆
      U ∪ (Finset.univ.filter (fun x : Fin N → Bool => wt x = M) ∪ E) := by
    intro x _
    simp only [U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : wt x = M
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : x ∈ E
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨h1, h2⟩
  have h2N : 2 ^ N ≤ U.card + Nat.choose N M + E.card := by
    calc
      2 ^ N = (Finset.univ : Finset (Fin N → Bool)).card := by simp
      _ ≤ (U ∪ (Finset.univ.filter (fun x : Fin N → Bool => wt x = M) ∪ E)).card :=
            Finset.card_le_card hcover
      _ ≤ U.card + (Finset.univ.filter (fun x : Fin N → Bool => wt x = M) ∪ E).card :=
            Finset.card_union_le _ _
      _ ≤ U.card + ((Finset.univ.filter (fun x : Fin N → Bool => wt x = M)).card + E.card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = U.card + Nat.choose N M + E.card := by rw [card_wt_eq]; omega
  have hfilt := card_filter_le_bound (N := N) (K := D)
  dsimp only [M] at hU_le h2N ⊢
  linarith

lemma sq_lt_four_pow (r : ℕ) : r ^ 2 < 4 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    cases r with
    | zero => simp
    | succ r =>
      have h1 : (r + 2) ^ 2 ≤ 4 * (r + 1) ^ 2 := by
        have ha : (r + 2) ^ 2 = r ^ 2 + 4 * r + 4 := by ring
        have hb : 4 * (r + 1) ^ 2 = 4 * r ^ 2 + 8 * r + 4 := by ring
        omega
      have h2 : 4 * (r + 1) ^ 2 < 4 * 4 ^ (r + 1) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      have h3 : 4 * 4 ^ (r + 1) = 4 ^ (r + 2) := by rw [pow_succ]; ring
      show (r + 2) ^ 2 < 4 ^ (r + 2)
      omega

lemma linear_lt_two_pow (C : ℕ) : ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → C * (m + 1) < 2 ^ m := by
  let r := 2 * C + 4
  let m0 := 2 * r
  refine ⟨m0, ?_⟩
  have hbase : C * (m0 + 1) < 2 ^ m0 := by
    have h1 : C * (m0 + 1) ≤ r ^ 2 := by dsimp only [m0, r]; nlinarith
    have h2 : r ^ 2 < 4 ^ r := sq_lt_four_pow r
    have h3 : 4 ^ r = 2 ^ m0 := by dsimp only [m0]; rw [pow_mul]; norm_num
    omega
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    have hstep : C * (m0 + (k + 1) + 1) ≤ 2 * (C * (m0 + k + 1)) := by
      have : m0 + (k + 1) + 1 ≤ 2 * (m0 + k + 1) := by omega
      calc
        C * (m0 + (k + 1) + 1) ≤ C * (2 * (m0 + k + 1)) := Nat.mul_le_mul_left C this
        _ = 2 * (C * (m0 + k + 1)) := by ring
    have h2 : 2 * (C * (m0 + k + 1)) < 2 * 2 ^ (m0 + k) :=
      Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by omega)
    have h3 : 2 * 2 ^ (m0 + k) = 2 ^ (m0 + (k + 1)) := by
      rw [← Nat.add_assoc, pow_succ]; ring
    omega

lemma pow_lt_two_pow (n : ℕ) (hn : 1 ≤ n) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → (k + 1) ^ n < 2 ^ k := by
  obtain ⟨m0, hm0⟩ := linear_lt_two_pow n
  refine ⟨n * m0, ?_⟩
  intro k hk
  let m := k / n
  have hm : m0 ≤ m := by
    exact (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr (by rw [mul_comm]; exact hk)
  have hlin : n * (m + 1) < 2 ^ m := hm0 m hm
  have hkle : k + 1 ≤ n * (m + 1) := by
    have hlt := Nat.lt_mul_div_succ k (by omega : 0 < n)
    dsimp only [m]
    omega
  have hbase : k + 1 < 2 ^ m := lt_of_le_of_lt hkle hlin
  have hpow : (k + 1) ^ n < (2 ^ m) ^ n := Nat.pow_lt_pow_left hbase (by omega)
  have hmul : m * n ≤ k := Nat.div_mul_le_self k n
  have hle2 : (2 ^ m) ^ n ≤ 2 ^ k := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) hmul
  exact lt_of_lt_of_le hpow hle2

lemma mul_pow_lt_two_pow (A B : ℕ) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → A * (k + 1) ^ B < 2 ^ k := by
  obtain ⟨k0, hk0⟩ := pow_lt_two_pow (B + 1) (by omega)
  refine ⟨max k0 A, ?_⟩
  intro k hk
  have hk1 : k0 ≤ k := le_trans (le_max_left k0 A) hk
  have hk2 : A ≤ k := le_trans (le_max_right k0 A) hk
  calc
    A * (k + 1) ^ B ≤ (k + 1) * (k + 1) ^ B := Nat.mul_le_mul_right _ (by omega)
    _ = (k + 1) ^ (B + 1) := by rw [pow_succ, mul_comm]
    _ < 2 ^ k := hk0 k hk1

end PEqualNP.Outside.L_meta_171498_aux

theorem PEqualNP.Outside.L_meta_171498 : (
  ∀ d c0 : ℕ, 2 ≤ d → ∃ v0 : ℕ, ∀ (v : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), v0 ≤ v →
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    C.depth (v * (v - 1) / 2) ≤ d →
    (∀ x : Fin (v * (v - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ (if (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card < v * (v - 1) / 2 / 2 then False else if v * (v - 1) / 2 / 2 < (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card then True else (∃ S : Finset (Fin v), S.card = v / 16 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)))) →
    v ^ c0 < C.size
  ) := by
  open PEqualNP.Outside.L_meta_171498_aux in
  intro d c0 hd
  let A : ℕ := 144 * (c0 + 2) ^ (2 * d)
  obtain ⟨k0, hk0⟩ := mul_pow_lt_two_pow A (2 * d)
  refine ⟨max 4 (2 ^ k0), ?_⟩
  intro v C hv hgates hdepth heval
  have hv4 : 4 ≤ v := le_trans (le_max_left 4 (2 ^ k0)) hv
  have hv2k : 2 ^ k0 ≤ v := le_trans (le_max_right 4 (2 ^ k0)) hv
  by_contra hle
  push Not at hle
  let N : ℕ := v * (v - 1) / 2
  let k : ℕ := Nat.log 2 v
  let ℓ : ℕ := (c0 + 2) * (k + 1)
  have hℓ1 : 1 ≤ ℓ := by
    dsimp only [ℓ]
    have : 1 ≤ c0 + 2 := by omega
    have : 1 ≤ k + 1 := by omega
    nlinarith
  obtain ⟨P, E, hPdeg, hPeval, hEcard⟩ := circuit_approx (N := N) hℓ1 C hgates
  have hPdeg_d : HasDeg P (ℓ ^ d) :=
    hasDeg_mono hPdeg (Nat.pow_le_pow_right hℓ1 hdepth)
  have hLow : ∀ x : Fin N → Bool, x ∉ E → wt x < N / 2 → polyEval P x = 0 := by
    intro x hxE hlt
    rw [hPeval x hxE]
    have hfalse : C.eval (List.ofFn x) = false := by
      have hiff := heval x
      have hcond : (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card <
          v * (v - 1) / 2 / 2 := hlt
      rw [if_pos hcond] at hiff
      cases hval : C.eval (List.ofFn x)
      · rfl
      · exact absurd (hiff.mp hval) id
    rw [hfalse]
    rfl
  have hHigh : ∀ x : Fin N → Bool, x ∉ E → N / 2 < wt x → polyEval P x = 1 := by
    intro x hxE hgt
    rw [hPeval x hxE]
    have htrue : C.eval (List.ofFn x) = true := by
      have hiff := heval x
      have hcond : v * (v - 1) / 2 / 2 <
          (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card := hgt
      have hnotlt : ¬ (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card <
          v * (v - 1) / 2 / 2 := by omega
      rw [if_neg hnotlt, if_pos hcond] at hiff
      exact hiff.mpr trivial
    rw [htrue]
    rfl
  have hcnt := counting_bound hPdeg_d hLow hHigh
  have hv_lt_2k1 : v < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) v
  have h4size : 4 * C.size ≤ 2 ^ ℓ := by
    calc
      4 * C.size ≤ 4 * v ^ c0 := Nat.mul_le_mul_left 4 hle
      _ ≤ v ^ 2 * v ^ c0 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = v ^ (c0 + 2) := by rw [pow_add, mul_comm]
      _ ≤ (2 ^ (k + 1)) ^ (c0 + 2) := Nat.pow_le_pow_left (le_of_lt hv_lt_2k1) _
      _ = 2 ^ ℓ := by rw [← pow_mul]; dsimp only [ℓ]; rw [mul_comm]
  have h4E : 4 * E.card ≤ 2 ^ N := by
    have h1 : 4 * E.card * 2 ^ ℓ ≤ 2 ^ N * 2 ^ ℓ := by
      calc
        4 * E.card * 2 ^ ℓ = 4 * (E.card * 2 ^ ℓ) := by ring
        _ ≤ 4 * (C.size * 2 ^ N) := Nat.mul_le_mul_left 4 hEcard
        _ = (4 * C.size) * 2 ^ N := by ring
        _ ≤ 2 ^ ℓ * 2 ^ N := Nat.mul_le_mul_right _ h4size
        _ = 2 ^ N * 2 ^ ℓ := by ring
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  have h2N_le : 2 ^ N ≤ 4 * (ℓ ^ d + 2) * Nat.choose N (N / 2) := by linarith
  have hN_le : N ≤ 16 * (ℓ ^ d + 2) ^ 2 := by
    have hsq : (2 ^ N) ^ 2 ≤ (4 * (ℓ ^ d + 2) * Nat.choose N (N / 2)) ^ 2 :=
      Nat.pow_le_pow_left h2N_le 2
    have hmulN : N * 2 ^ (2 * N) ≤ 16 * (ℓ ^ d + 2) ^ 2 * 2 ^ (2 * N) := by
      have h2N2 : (2 ^ N) ^ 2 = 2 ^ (2 * N) := by rw [← pow_mul, mul_comm]
      calc
        N * 2 ^ (2 * N) = N * (2 ^ N) ^ 2 := by rw [h2N2]
        _ ≤ N * (4 * (ℓ ^ d + 2) * Nat.choose N (N / 2)) ^ 2 := Nat.mul_le_mul_left N hsq
        _ = 16 * (ℓ ^ d + 2) ^ 2 * ((Nat.choose N (N / 2)) ^ 2 * N) := by ring
        _ ≤ 16 * (ℓ ^ d + 2) ^ 2 * 2 ^ (2 * N) :=
              Nat.mul_le_mul_left _ (choose_middle_sq_mul_le N)
    exact Nat.le_of_mul_le_mul_right hmulN (by positivity)
  have hld_pos : 1 ≤ ℓ ^ d := Nat.one_le_pow d ℓ hℓ1
  have h16_le : 16 * (ℓ ^ d + 2) ^ 2 ≤ A * (k + 1) ^ (2 * d) := by
    have h1 : ℓ ^ d + 2 ≤ 3 * ℓ ^ d := by omega
    have h2 : 16 * (ℓ ^ d + 2) ^ 2 ≤ 144 * (ℓ ^ d) ^ 2 := by nlinarith
    have h3 : 144 * (ℓ ^ d) ^ 2 = A * (k + 1) ^ (2 * d) := by
      dsimp only [A, ℓ]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hcomm : d * 2 = 2 * d := mul_comm d 2
      rw [hcomm]
      ring
    omega
  have hk_ge : k0 ≤ k := by
    have := Nat.log_mono_right (b := 2) hv2k
    have hlog2 : Nat.log 2 (2 ^ k0) = k0 := Nat.log_pow (by omega) k0
    omega
  have hlt_2k : A * (k + 1) ^ (2 * d) < 2 ^ k := hk0 k hk_ge
  have h2k_le_v : 2 ^ k ≤ v := Nat.pow_log_le_self 2 (by omega)
  have hv_le_N : v ≤ N := by
    dsimp only [N]
    have : 2 * v ≤ v * (v - 1) := by
      have : 3 ≤ v - 1 := by omega
      nlinarith
    omega
  omega
