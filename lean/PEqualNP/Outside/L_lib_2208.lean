import Mathlib

namespace PEqualNP.Outside.L_lib_2208

def toFin3 (z : ℤ) : Fin 3 := ⟨(z % 3).toNat, by omega⟩

lemma toFin3_val (z : ℤ) : ((toFin3 z).val : ℤ) = z % 3 := by
  dsimp [toFin3]
  omega

lemma toFin3_ne_of_abs_le_one_odd {z1 z2 : ℤ} (h1 : |z2 - z1| ≤ 1) (h2 : (z2 - z1) % 2 = 1) :
    toFin3 z1 ≠ toFin3 z2 := by
  rw [abs_eq_max_neg] at h1
  intro heq
  have hv := congrArg Fin.val heq
  dsimp [toFin3] at hv
  omega

lemma toFin3_ne_of_slit {z1 z2 : ℤ} (h1 : 5 ≤ z2 - z1) (h2 : z2 - z1 ≤ 7)
    (h3 : (z2 - z1) % 2 = 1) : toFin3 z1 ≠ toFin3 z2 := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp [toFin3] at hv
  omega

def cstep (u v : Fin 3) : ℤ :=
  if ((v.val : ℤ) - (u.val : ℤ)) % 3 = 1 then 1 else -1

lemma cstep_abs (u v : Fin 3) : |cstep u v| = 1 := by
  fin_cases u <;> fin_cases v <;> decide

lemma cstep_mod3 (u v : Fin 3) (hne : u ≠ v) :
    ((u.val : ℤ) + cstep u v) % 3 = (v.val : ℤ) := by
  fin_cases u <;> fin_cases v <;> simp_all [cstep]

lemma cstep_symm (u v : Fin 3) (hne : u ≠ v) : cstep u v + cstep v u = 0 := by
  fin_cases u <;> fin_cases v <;> simp_all [cstep]

lemma curl_zero (u0 u1 u2 u3 : Fin 3)
    (h01 : u0 ≠ u1) (h12 : u1 ≠ u2) (h23 : u2 ≠ u3) (h30 : u3 ≠ u0) :
    cstep u0 u1 + cstep u1 u2 + cstep u2 u3 + cstep u3 u0 = 0 := by
  fin_cases u0 <;> fin_cases u1 <;> fin_cases u2 <;> fin_cases u3 <;> simp_all [cstep]

lemma lift_step_eq (z1 z2 : ℤ) (u v : Fin 3) (habs : |z2 - z1| = 1)
    (hu : (u.val : ℤ) = z1 % 3) (hv : (v.val : ℤ) = z2 % 3) :
    z2 - z1 = cstep u v := by
  rw [abs_eq_max_neg] at habs
  fin_cases u <;> fin_cases v <;> simp [cstep] at * <;> omega

lemma steps_parity (a : ℕ → ℤ) (H : ℕ) (ha : ∀ i < H, |a (i + 1) - a i| = 1) :
    ∀ y ≤ H, (a y - a 0 - (y : ℤ)) % 2 = 0 := by
  intro y hy
  induction y with
  | zero => simp
  | succ y ih =>
    have hstep := ha y (by omega)
    have hih := ih (by omega)
    rw [abs_eq_max_neg] at hstep
    push_cast at *
    omega

lemma steps_dist_shift (a : ℕ → ℤ) (H : ℕ) (ha : ∀ i < H, |a (i + 1) - a i| = 1) :
    ∀ y d : ℕ, y + d ≤ H → |a (y + d) - a y| ≤ (d : ℤ) := by
  intro y d hd
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := ha (y + d) (by omega)
    have hih := ih (by omega)
    rw [abs_eq_max_neg] at hstep hih ⊢
    rw [show y + (d + 1) = (y + d) + 1 by omega]
    push_cast
    omega

lemma steps_dist (a : ℕ → ℤ) (H : ℕ) (ha : ∀ i < H, |a (i + 1) - a i| = 1) :
    ∀ y1 ≤ H, ∀ y2 ≤ H, |a y2 - a y1| ≤ |(y2 : ℤ) - (y1 : ℤ)| := by
  intro y1 hy1 y2 hy2
  rcases le_or_gt y1 y2 with hle | hlt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hsd := steps_dist_shift a H ha y1 d hy2
    simp only [abs_eq_max_neg] at hsd ⊢
    push_cast at *
    omega
  · obtain ⟨d, hsum⟩ := Nat.exists_eq_add_of_le (le_of_lt hlt)
    have hsd := steps_dist_shift a H ha y2 d (by omega)
    rw [hsum]
    simp only [abs_eq_max_neg] at hsd ⊢
    push_cast at *
    omega

def hRow (f : ℕ → ℕ → Fin 3) (a : ℕ → ℤ) (y : ℕ) : ℕ → ℤ
  | 0 => a y
  | x + 1 => hRow f a y x + cstep (f x y) (f (x + 1) y)

lemma hRow_mod3 (W H c r : ℕ) (a : ℕ → ℤ) (f : ℕ → ℕ → Fin 3)
    (hfL : ∀ y ≤ H, ((f 0 y).val : ℤ) = a y % 3)
    (hfH : ∀ x < W, ∀ y ≤ H, (x, y) ≠ (c, r) → (x + 1, y) ≠ (c, r) → f x y ≠ f (x + 1) y) :
    ∀ y ≤ H, y ≠ r → ∀ x ≤ W, (hRow f a y x) % 3 = ((f x y).val : ℤ) := by
  intro y hy hyr x hx
  induction x with
  | zero =>
    dsimp [hRow]
    exact (hfL y hy).symm
  | succ x ih =>
    dsimp [hRow]
    have hne : f x y ≠ f (x + 1) y := hfH x (by omega) y hy
      (fun h => hyr (congrArg Prod.snd h))
      (fun h => hyr (congrArg Prod.snd h))
    have hih := ih (by omega)
    have hm := cstep_mod3 (f x y) (f (x + 1) y) hne
    omega

lemma hRow_bound (f : ℕ → ℕ → Fin 3) (a : ℕ → ℤ) (y x : ℕ) :
    |hRow f a y x - a y| ≤ (x : ℤ) := by
  induction x with
  | zero => simp [hRow]
  | succ x ih =>
    dsimp [hRow]
    have habs := cstep_abs (f x y) (f (x + 1) y)
    rw [abs_eq_max_neg] at habs ih ⊢
    omega

lemma hRow_parity (f : ℕ → ℕ → Fin 3) (a : ℕ → ℤ) (y x : ℕ) :
    (hRow f a y x - a y - (x : ℤ)) % 2 = 0 := by
  induction x with
  | zero => simp [hRow]
  | succ x ih =>
    dsimp [hRow]
    have habs := cstep_abs (f x y) (f (x + 1) y)
    rw [abs_eq_max_neg] at habs
    omega

lemma hRow_vert_diff (W H c r : ℕ) (a : ℕ → ℤ) (ha : ∀ i < H, |a (i + 1) - a i| = 1)
    (f : ℕ → ℕ → Fin 3) (hfL : ∀ y ≤ H, ((f 0 y).val : ℤ) = a y % 3)
    (hfH : ∀ x < W, ∀ y ≤ H, (x, y) ≠ (c, r) → (x + 1, y) ≠ (c, r) → f x y ≠ f (x + 1) y)
    (hfV : ∀ x ≤ W, ∀ y < H, (x, y) ≠ (c, r) → (x, y + 1) ≠ (c, r) → f x y ≠ f x (y + 1)) :
    ∀ y < H, y ≠ r → y + 1 ≠ r → ∀ x ≤ W,
      hRow f a (y + 1) x - hRow f a y x = cstep (f x y) (f x (y + 1)) := by
  intro y hy hyr hy1r x hx
  induction x with
  | zero =>
    dsimp [hRow]
    exact lift_step_eq (a y) (a (y + 1)) (f 0 y) (f 0 (y + 1)) (ha y hy)
      (hfL y (by omega)) (hfL (y + 1) (by omega))
  | succ x ih =>
    dsimp [hRow]
    have hih := ih (by omega)
    have h01 : f x y ≠ f (x + 1) y := hfH x (by omega) y (by omega)
      (fun h => hyr (congrArg Prod.snd h)) (fun h => hyr (congrArg Prod.snd h))
    have h12 : f (x + 1) y ≠ f (x + 1) (y + 1) := hfV (x + 1) (by omega) y hy
      (fun h => hyr (congrArg Prod.snd h)) (fun h => hy1r (congrArg Prod.snd h))
    have h32 : f x (y + 1) ≠ f (x + 1) (y + 1) := hfH x (by omega) (y + 1) (by omega)
      (fun h => hy1r (congrArg Prod.snd h)) (fun h => hy1r (congrArg Prod.snd h))
    have h03 : f x y ≠ f x (y + 1) := hfV x (by omega) y hy
      (fun h => hyr (congrArg Prod.snd h)) (fun h => hy1r (congrArg Prod.snd h))
    have hcurl := curl_zero (f x y) (f (x + 1) y) (f (x + 1) (y + 1)) (f x (y + 1)) h01 h12 h32.symm h03.symm
    have hs1 := cstep_symm (f x (y + 1)) (f (x + 1) (y + 1)) h32
    have hs2 := cstep_symm (f x y) (f x (y + 1)) h03
    omega

lemma abs_sum8_le (x1 x2 x3 x4 x5 x6 x7 x8 : ℤ)
    (h1 : |x1| = 1) (h2 : |x2| = 1) (h3 : |x3| = 1) (h4 : |x4| = 1)
    (h5 : |x5| = 1) (h6 : |x6| = 1) (h7 : |x7| = 1) (h8 : |x8| = 1) :
    |x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8| ≤ 8 := by
  have b1 := abs_le.1 (le_of_eq h1)
  have b2 := abs_le.1 (le_of_eq h2)
  have b3 := abs_le.1 (le_of_eq h3)
  have b4 := abs_le.1 (le_of_eq h4)
  have b5 := abs_le.1 (le_of_eq h5)
  have b6 := abs_le.1 (le_of_eq h6)
  have b7 := abs_le.1 (le_of_eq h7)
  have b8 := abs_le.1 (le_of_eq h8)
  rw [abs_le]
  omega

lemma sides_implies_km (W H c r : ℕ) (hc1 : 2 ≤ c) (hc2 : c + 2 ≤ W) (hr1 : 0 < r) (hr2 : r < H)
    (a b : ℕ → ℤ) (ha : ∀ i < H, |a (i + 1) - a i| = 1) (hb : ∀ i < H, |b (i + 1) - b i| = 1)
    (hpar : (b 0 - a 0 - (W : ℤ)) % 2 = 0)
    (hsides : ∃ f : ℕ → ℕ → Fin 3,
      (∀ y ≤ H, ((f 0 y).val : ℤ) = a y % 3 ∧ ((f W y).val : ℤ) = b y % 3) ∧
      ∀ x ≤ W, ∀ y ≤ H, (x, y) ≠ (c, r) →
        (x < W → (x + 1, y) ≠ (c, r) → f x y ≠ f (x + 1) y) ∧
        (y < H → (x, y + 1) ≠ (c, r) → f x y ≠ f x (y + 1))) :
    ∃ k m : ℤ, |k - m| ≤ 1 ∧
      (∀ y < r, |b y + 6 * k - a y| ≤ (W : ℤ)) ∧
      (∀ y ≤ H, r < y → |b y + 6 * m - a y| ≤ (W : ℤ)) := by
  obtain ⟨f, hfB, hfE⟩ := hsides
  have hfL : ∀ y ≤ H, ((f 0 y).val : ℤ) = a y % 3 := fun y hy => (hfB y hy).1
  have hfR : ∀ y ≤ H, ((f W y).val : ℤ) = b y % 3 := fun y hy => (hfB y hy).2
  have hfH : ∀ x < W, ∀ y ≤ H, (x, y) ≠ (c, r) → (x + 1, y) ≠ (c, r) → f x y ≠ f (x + 1) y :=
    fun x hx y hy h1 h2 => ((hfE x (by omega) y hy h1).1 hx h2)
  have hfV : ∀ x ≤ W, ∀ y < H, (x, y) ≠ (c, r) → (x, y + 1) ≠ (c, r) → f x y ≠ f x (y + 1) :=
    fun x hx y hy h1 h2 => ((hfE x hx y (by omega) h1).2 hy h2)
  have hshift : ∀ y < H, y ≠ r → y + 1 ≠ r →
      hRow f a (y + 1) W - b (y + 1) = hRow f a y W - b y := by
    intro y hy hyr hy1r
    have hv := hRow_vert_diff W H c r a ha f hfL hfH hfV y hy hyr hy1r W le_rfl
    have hbv := lift_step_eq (b y) (b (y + 1)) (f W y) (f W (y + 1)) (hb y hy)
      (hfR y (by omega)) (hfR (y + 1) (by omega))
    omega
  have hconst_bot : ∀ y < r, hRow f a y W - b y = hRow f a 0 W - b 0 := by
    intro y hy
    induction y with
    | zero => rfl
    | succ y ih =>
      rw [hshift y (by omega) (by omega) (by omega), ih (by omega)]
  have hconst_top : ∀ d : ℕ, r + 1 + d ≤ H → hRow f a (r + 1 + d) W - b (r + 1 + d) = hRow f a H W - b H := by
    intro d hd
    have hchain : ∀ e ≤ H, r + 1 ≤ e → hRow f a e W - b e = hRow f a H W - b H := by
      intro e he hre
      have : ∀ t, e + t = H → hRow f a e W - b e = hRow f a H W - b H := by
        intro t ht
        induction t generalizing e with
        | zero =>
          have : e = H := by omega
          subst this; rfl
        | succ t ih =>
          have h1 := hshift e (by omega) (by omega) (by omega)
          have h2 := ih (e + 1) (by omega) (by omega) (by omega)
          omega
      exact this (H - e) (by omega)
    exact hchain (r + 1 + d) hd (by omega)
  let Dbot := hRow f a 0 W - b 0
  let Dtop := hRow f a H W - b H
  have hDbot3 : Dbot % 3 = 0 := by
    have hm := hRow_mod3 W H c r a f hfL hfH 0 (by omega) (by omega) W le_rfl
    have hbr := hfR 0 (by omega)
    dsimp [Dbot]; omega
  have hDbot2 : Dbot % 2 = 0 := by
    have hp := hRow_parity f a 0 W
    dsimp [Dbot]; omega
  have hDtop3 : Dtop % 3 = 0 := by
    have hm := hRow_mod3 W H c r a f hfL hfH H le_rfl (by omega) W le_rfl
    have hbr := hfR H le_rfl
    dsimp [Dtop]; omega
  have hDtop2 : Dtop % 2 = 0 := by
    have hp := hRow_parity f a H W
    have haH := steps_parity a H ha H le_rfl
    have hbH := steps_parity b H hb H le_rfl
    dsimp [Dtop]; omega
  let k : ℤ := Dbot / 6
  let m : ℤ := Dtop / 6
  have hk6 : 6 * k = Dbot := by dsimp [k]; omega
  have hm6 : 6 * m = Dtop := by dsimp [m]; omega
  let diag : ℕ → ℤ := fun x =>
    hRow f a (r + 1) x - hRow f a (r - 1) x -
      (cstep (f x (r - 1)) (f x r) + cstep (f x r) (f x (r + 1)))
  have hr_pred : r - 1 + 1 = r := by omega
  have hdiag_step : ∀ x < W, x ≠ c → x + 1 ≠ c → diag (x + 1) = diag x := by
    intro x hx hx0 hx1
    have hsq1_e0 : f x (r - 1) ≠ f (x + 1) (r - 1) :=
      hfH x hx (r - 1) (by omega) (fun h => by have := congrArg Prod.snd h; omega)
        (fun h => by have := congrArg Prod.snd h; omega)
    have hsq1_e1 : f (x + 1) (r - 1) ≠ f (x + 1) r := by
      have h := hfV (x + 1) (by omega) (r - 1) (by omega)
        (fun h => by have := congrArg Prod.snd h; omega)
        (fun h => by have := congrArg Prod.fst h; omega)
      rwa [hr_pred] at h
    have hsq1_e2 : f (x + 1) r ≠ f x r :=
      (hfH x hx r (by omega) (fun h => hx0 (congrArg Prod.fst h))
        (fun h => hx1 (congrArg Prod.fst h))).symm
    have hsq1_e3 : f x r ≠ f x (r - 1) := by
      have h := hfV x (by omega) (r - 1) (by omega)
        (fun h => by have := congrArg Prod.snd h; omega)
        (fun h => by have := congrArg Prod.fst h; omega)
      rw [hr_pred] at h
      exact h.symm
    have hsq1 := curl_zero (f x (r - 1)) (f (x + 1) (r - 1)) (f (x + 1) r) (f x r)
      hsq1_e0 hsq1_e1 hsq1_e2 hsq1_e3
    have hsq2 := curl_zero (f x r) (f (x + 1) r) (f (x + 1) (r + 1)) (f x (r + 1))
      hsq1_e2.symm
      (hfV (x + 1) (by omega) r hr2 (fun h => hx1 (congrArg Prod.fst h))
        (fun h => by have := congrArg Prod.snd h; omega))
      (hfH x hx (r + 1) (by omega) (fun h => by have := congrArg Prod.snd h; omega)
        (fun h => by have := congrArg Prod.snd h; omega)).symm
      (hfV x (by omega) r hr2 (fun h => hx0 (congrArg Prod.fst h))
        (fun h => by have := congrArg Prod.snd h; omega)).symm
    have hs1 := cstep_symm (f x r) (f (x + 1) r) hsq1_e2.symm
    have hs2 := cstep_symm (f x (r + 1)) (f (x + 1) (r + 1))
      (hfH x hx (r + 1) (by omega) (fun h => by have := congrArg Prod.snd h; omega)
        (fun h => by have := congrArg Prod.snd h; omega))
    have hs3 := cstep_symm (f x r) (f x (r + 1))
      (hfV x (by omega) r hr2 (fun h => hx0 (congrArg Prod.fst h))
        (fun h => by have := congrArg Prod.snd h; omega))
    have hs4 := cstep_symm (f x (r - 1)) (f x r) hsq1_e3.symm
    dsimp [diag, hRow]
    omega
  have hdiag_L : diag (c - 1) = diag 0 := by
    have : ∀ t ≤ c - 1, diag t = diag 0 := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [hdiag_step t (by omega) (by omega) (by omega), ih (by omega)]
    exact this (c - 1) le_rfl
  have hdiag0 : diag 0 = 0 := by
    have ha1 := ha (r - 1) (by omega)
    rw [hr_pred] at ha1
    have h1 := lift_step_eq (a (r - 1)) (a r) (f 0 (r - 1)) (f 0 r) ha1
      (hfL (r - 1) (by omega)) (hfL r (by omega))
    have h2 := lift_step_eq (a r) (a (r + 1)) (f 0 r) (f 0 (r + 1)) (ha r hr2)
      (hfL r (by omega)) (hfL (r + 1) (by omega))
    dsimp [diag, hRow]
    omega
  have hdiag_R : diag W = diag (c + 1) := by
    have : ∀ d, c + 1 + d ≤ W → diag (c + 1 + d) = diag (c + 1) := by
      intro d hd
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [show c + 1 + (d + 1) = (c + 1 + d) + 1 by omega]
        rw [hdiag_step (c + 1 + d) (by omega) (by omega) (by omega), ih (by omega)]
    have hW := this (W - (c + 1)) (by omega)
    rw [show c + 1 + (W - (c + 1)) = W by omega] at hW
    exact hW
  have hdiagW : diag W = 6 * m - 6 * k := by
    have hb1 := hb (r - 1) (by omega)
    rw [hr_pred] at hb1
    have h1 := lift_step_eq (b (r - 1)) (b r) (f W (r - 1)) (f W r) hb1
      (hfR (r - 1) (by omega)) (hfR r (by omega))
    have h2 := lift_step_eq (b r) (b (r + 1)) (f W r) (f W (r + 1)) (hb r hr2)
      (hfR r (by omega)) (hfR (r + 1) (by omega))
    have hbot := hconst_bot (r - 1) (by omega)
    have htop := hconst_top 0 (by omega)
    simp only [Nat.add_zero] at htop
    dsimp [diag]
    omega
  have hdiff_bound : |diag (c + 1) - diag (c - 1)| ≤ 8 := by
    have hc2r : c + 1 = ((c - 1) + 1) + 1 := by omega
    have ha1 := cstep_abs (f (c - 1) (r + 1)) (f ((c - 1) + 1) (r + 1))
    have ha2 := cstep_abs (f ((c - 1) + 1) (r + 1)) (f (((c - 1) + 1) + 1) (r + 1))
    have ha3 := cstep_abs (f (c - 1) (r - 1)) (f ((c - 1) + 1) (r - 1))
    have ha4 := cstep_abs (f ((c - 1) + 1) (r - 1)) (f (((c - 1) + 1) + 1) (r - 1))
    have ha5 := cstep_abs (f (c + 1) (r - 1)) (f (c + 1) r)
    have ha6 := cstep_abs (f (c + 1) r) (f (c + 1) (r + 1))
    have ha7 := cstep_abs (f (c - 1) (r - 1)) (f (c - 1) r)
    have ha8 := cstep_abs (f (c - 1) r) (f (c - 1) (r + 1))
    have hup : hRow f a (r + 1) (c + 1) - hRow f a (r + 1) (c - 1) =
        cstep (f (c - 1) (r + 1)) (f ((c - 1) + 1) (r + 1)) +
        cstep (f ((c - 1) + 1) (r + 1)) (f (((c - 1) + 1) + 1) (r + 1)) := by
      rw [hc2r]; dsimp [hRow]; omega
    have hdn : hRow f a (r - 1) (c + 1) - hRow f a (r - 1) (c - 1) =
        cstep (f (c - 1) (r - 1)) (f ((c - 1) + 1) (r - 1)) +
        cstep (f ((c - 1) + 1) (r - 1)) (f (((c - 1) + 1) + 1) (r - 1)) := by
      rw [hc2r]; dsimp [hRow]; omega
    have heq : diag (c + 1) - diag (c - 1) =
        cstep (f (c - 1) (r + 1)) (f ((c - 1) + 1) (r + 1)) +
        cstep (f ((c - 1) + 1) (r + 1)) (f (((c - 1) + 1) + 1) (r + 1)) +
        (-cstep (f (c - 1) (r - 1)) (f ((c - 1) + 1) (r - 1))) +
        (-cstep (f ((c - 1) + 1) (r - 1)) (f (((c - 1) + 1) + 1) (r - 1))) +
        (-cstep (f (c + 1) (r - 1)) (f (c + 1) r)) +
        (-cstep (f (c + 1) r) (f (c + 1) (r + 1))) +
        cstep (f (c - 1) (r - 1)) (f (c - 1) r) +
        cstep (f (c - 1) r) (f (c - 1) (r + 1)) := by
      dsimp [diag]; omega
    rw [heq]
    exact abs_sum8_le _ _ _ _ _ _ _ _ ha1 ha2 (by rwa [abs_neg]) (by rwa [abs_neg])
      (by rwa [abs_neg]) (by rwa [abs_neg]) ha7 ha8
  have h6km : |6 * m - 6 * k| ≤ 8 := by
    rw [hdiag_L, hdiag0, sub_zero, ← hdiag_R, hdiagW] at hdiff_bound
    exact hdiff_bound
  have hkm : |k - m| ≤ 1 := by
    rw [abs_eq_max_neg] at h6km ⊢
    omega
  refine ⟨k, m, hkm, ?_, ?_⟩
  · intro y hy
    have hc := hconst_bot y hy
    have hbnd := hRow_bound f a y W
    rw [abs_eq_max_neg] at hbnd ⊢
    omega
  · intro y hy hry
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show r + 1 ≤ y by omega)
    have hc := hconst_top d (by omega)
    rw [← hd] at hc
    have hbnd := hRow_bound f a y W
    rw [abs_eq_max_neg] at hbnd ⊢
    omega

def minUpTo : ℕ → (ℕ → ℤ) → ℤ
  | 0, g => g 0
  | n + 1, g => min (minUpTo n g) (g (n + 1))

lemma minUpTo_le (n : ℕ) (g : ℕ → ℤ) : ∀ i ≤ n, minUpTo n g ≤ g i := by
  intro i hi
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ n ih =>
    dsimp [minUpTo]
    rcases le_or_gt i n with hle | hgt
    · exact le_trans (min_le_left _ _) (ih hle)
    · have : i = n + 1 := by omega
      subst this; exact min_le_right _ _

lemma le_minUpTo (n : ℕ) (g : ℕ → ℤ) (z : ℤ) (hz : ∀ i ≤ n, z ≤ g i) : z ≤ minUpTo n g := by
  induction n with
  | zero => exact hz 0 le_rfl
  | succ n ih =>
    dsimp [minUpTo]
    exact le_min (ih fun i hi => hz i (by omega)) (hz (n + 1) le_rfl)

lemma minUpTo_sub_le (n : ℕ) (g1 g2 : ℕ → ℤ) (d : ℤ)
    (hd : ∀ i ≤ n, g1 i - g2 i ≤ d) : minUpTo n g1 - minUpTo n g2 ≤ d := by
  have h : minUpTo n g1 - d ≤ minUpTo n g2 := by
    apply le_minUpTo
    intro i hi
    have h1 := minUpTo_le n g1 i hi
    have h2 := hd i hi
    omega
  omega

lemma minUpTo_mod2 (n : ℕ) (g : ℕ → ℤ) (p : ℤ) (hp : ∀ i ≤ n, (g i - p) % 2 = 0) :
    (minUpTo n g - p) % 2 = 0 := by
  induction n with
  | zero => exact hp 0 le_rfl
  | succ n ih =>
    dsimp [minUpTo]
    have h1 := ih fun i hi => hp i (by omega)
    have h2 := hp (n + 1) le_rfl
    rcases le_total (minUpTo n g) (g (n + 1)) with hle | hge
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hge]

def hExt (H : ℕ) (valL valR : ℕ → ℤ) (φ : ℤ → ℤ → ℤ → ℤ → ℤ) (W x y : ℕ) : ℤ :=
  min (minUpTo H (fun y1 => valL y1 + φ 0 y1 x y)) (minUpTo H (fun y1 => valR y1 + φ W y1 x y))

lemma hExt_boundary (W H : ℕ) (valL valR : ℕ → ℤ) (φ : ℤ → ℤ → ℤ → ℤ → ℤ)
    (hSelfL : ∀ y ≤ H, φ 0 y 0 y = 0) (hSelfR : ∀ y ≤ H, φ W y W y = 0)
    (hLL : ∀ y1 ≤ H, ∀ y2 ≤ H, valL y2 - valL y1 ≤ φ 0 y1 0 y2)
    (hLR : ∀ y1 ≤ H, ∀ y2 ≤ H, valR y2 - valL y1 ≤ φ 0 y1 W y2)
    (hRL : ∀ y1 ≤ H, ∀ y2 ≤ H, valL y2 - valR y1 ≤ φ W y1 0 y2)
    (hRR : ∀ y1 ≤ H, ∀ y2 ≤ H, valR y2 - valR y1 ≤ φ W y1 W y2) :
    (∀ y ≤ H, hExt H valL valR φ W 0 y = valL y) ∧
    (∀ y ≤ H, hExt H valL valR φ W W y = valR y) := by
  constructor
  · intro y hy
    apply le_antisymm
    · refine le_trans (min_le_left _ _) ?_
      have := minUpTo_le H (fun y1 => valL y1 + φ 0 y1 0 y) y hy
      rw [hSelfL y hy, add_zero] at this
      exact this
    · refine le_min (le_minUpTo H _ _ fun y1 hy1 => ?_) (le_minUpTo H _ _ fun y1 hy1 => ?_)
      · have h := hLL y1 hy1 y hy; simp only [Nat.cast_zero] at *; omega
      · have h := hRL y1 hy1 y hy; simp only [Nat.cast_zero] at *; omega
  · intro y hy
    apply le_antisymm
    · refine le_trans (min_le_right _ _) ?_
      have := minUpTo_le H (fun y1 => valR y1 + φ W y1 W y) y hy
      rw [hSelfR y hy, add_zero] at this
      exact this
    · refine le_min (le_minUpTo H _ _ fun y1 hy1 => ?_) (le_minUpTo H _ _ fun y1 hy1 => ?_)
      · have h := hLR y1 hy1 y hy; omega
      · have h := hRR y1 hy1 y hy; omega

lemma hExt_sub_bounds (H : ℕ) (valL valR : ℕ → ℤ) (φ : ℤ → ℤ → ℤ → ℤ → ℤ)
    (W x1 y1 x2 y2 : ℕ) (lo hi : ℤ)
    (hL : ∀ by1 ≤ H, lo ≤ φ 0 by1 x2 y2 - φ 0 by1 x1 y1 ∧ φ 0 by1 x2 y2 - φ 0 by1 x1 y1 ≤ hi)
    (hR : ∀ by1 ≤ H, lo ≤ φ W by1 x2 y2 - φ W by1 x1 y1 ∧ φ W by1 x2 y2 - φ W by1 x1 y1 ≤ hi) :
    lo ≤ hExt H valL valR φ W x2 y2 - hExt H valL valR φ W x1 y1 ∧
      hExt H valL valR φ W x2 y2 - hExt H valL valR φ W x1 y1 ≤ hi := by
  have h1 := minUpTo_sub_le H (fun i => valL i + φ 0 i x2 y2) (fun i => valL i + φ 0 i x1 y1) hi
    (fun i hi_le => by have := (hL i hi_le).2; omega)
  have h2 := minUpTo_sub_le H (fun i => valR i + φ W i x2 y2) (fun i => valR i + φ W i x1 y1) hi
    (fun i hi_le => by have := (hR i hi_le).2; omega)
  have h3 := minUpTo_sub_le H (fun i => valL i + φ 0 i x1 y1) (fun i => valL i + φ 0 i x2 y2) (-lo)
    (fun i hi_le => by have := (hL i hi_le).1; omega)
  have h4 := minUpTo_sub_le H (fun i => valR i + φ W i x1 y1) (fun i => valR i + φ W i x2 y2) (-lo)
    (fun i hi_le => by have := (hR i hi_le).1; omega)
  dsimp [hExt]
  omega

lemma hExt_mod2 (H : ℕ) (valL valR : ℕ → ℤ) (φ : ℤ → ℤ → ℤ → ℤ → ℤ)
    (W x y : ℕ) (p : ℤ)
    (hL : ∀ by1 ≤ H, (valL by1 + φ 0 by1 x y - p) % 2 = 0)
    (hR : ∀ by1 ≤ H, (valR by1 + φ W by1 x y - p) % 2 = 0) :
    (hExt H valL valR φ W x y - p) % 2 = 0 := by
  have hmL := minUpTo_mod2 H (fun by1 => valL by1 + φ 0 by1 x y) p hL
  have hmR := minUpTo_mod2 H (fun by1 => valR by1 + φ W by1 x y) p hR
  dsimp [hExt]
  rcases le_total (minUpTo H (fun by1 => valL by1 + φ 0 by1 x y))
      (minUpTo H (fun by1 => valR by1 + φ W by1 x y)) with hle | hge
  · rwa [min_eq_left hle]
  · rwa [min_eq_right hge]

def iabs (z : ℤ) : ℤ := max z (-z)

lemma iabs_eq (z : ℤ) : iabs z = |z| := abs_eq_max_neg.symm

def dUnslit (c r x1 y1 x2 y2 : ℤ) : ℤ :=
  iabs (x1 - x2) + iabs (y1 - y2) +
    if y1 = r ∧ y2 = r ∧ ((x1 < c ∧ c < x2) ∨ (x2 < c ∧ c < x1)) then 2 else 0

lemma dUnslit_self (c r x y : ℤ) : dUnslit c r x y x y = 0 := by
  dsimp [dUnslit, iabs]
  split_ifs <;> omega

lemma dUnslit_parity (c r x1 y1 x2 y2 : ℤ) :
    (dUnslit c r x1 y1 x2 y2 - (x2 - x1) - (y2 - y1)) % 2 = 0 := by
  dsimp [dUnslit, iabs]
  split_ifs <;> omega

lemma dUnslit_horiz (c r bx by1 x y : ℤ)
    (_h1 : bx ≠ c ∨ by1 ≠ r) (h2 : (x, y) ≠ (c, r)) (h3 : (x + 1, y) ≠ (c, r)) :
    -1 ≤ dUnslit c r bx by1 (x + 1) y - dUnslit c r bx by1 x y ∧
      dUnslit c r bx by1 (x + 1) y - dUnslit c r bx by1 x y ≤ 1 := by
  have hne1 : x ≠ c ∨ y ≠ r := by
    by_contra hc; push Not at hc; exact h2 (Prod.ext hc.1 hc.2)
  have hne2 : x + 1 ≠ c ∨ y ≠ r := by
    by_contra hc; push Not at hc; exact h3 (Prod.ext hc.1 hc.2)
  by_cases hby : by1 = r <;> by_cases hy : y = r <;>
    simp only [dUnslit, iabs, hby, hy, true_and, false_and, ite_false] <;>
    ((try split_ifs) <;> omega)

lemma dUnslit_vert (c r bx by1 x y : ℤ)
    (_h1 : bx ≠ c ∨ by1 ≠ r) (h2 : (x, y) ≠ (c, r)) (h3 : (x, y + 1) ≠ (c, r)) :
    -1 ≤ dUnslit c r bx by1 x (y + 1) - dUnslit c r bx by1 x y ∧
      dUnslit c r bx by1 x (y + 1) - dUnslit c r bx by1 x y ≤ 1 := by
  have hne1 : x ≠ c ∨ y ≠ r := by
    by_contra hc; push Not at hc; exact h2 (Prod.ext hc.1 hc.2)
  have hne2 : x ≠ c ∨ y + 1 ≠ r := by
    by_contra hc; push Not at hc; exact h3 (Prod.ext hc.1 hc.2)
  by_cases hby : by1 = r <;> by_cases hy : y = r <;>
    simp only [dUnslit, iabs, hby, hy, true_and, false_and, ite_false] <;>
    ((try split_ifs) <;> omega)

lemma km_eq_implies_sides (W H c r : ℕ) (hc1 : 2 ≤ c) (hc2 : c + 2 ≤ W) (hr1 : 0 < r) (hr2 : r < H)
    (a b : ℕ → ℤ) (ha : ∀ i < H, |a (i + 1) - a i| = 1) (hb : ∀ i < H, |b (i + 1) - b i| = 1)
    (hpar : (b 0 - a 0 - (W : ℤ)) % 2 = 0)
    (k : ℤ) (hbot : ∀ y < r, |b y + 6 * k - a y| ≤ (W : ℤ))
    (htop : ∀ y ≤ H, r < y → |b y + 6 * k - a y| ≤ (W : ℤ)) :
    ∃ f : ℕ → ℕ → Fin 3,
      (∀ y ≤ H, ((f 0 y).val : ℤ) = a y % 3 ∧ ((f W y).val : ℤ) = b y % 3) ∧
      ∀ x ≤ W, ∀ y ≤ H, (x, y) ≠ (c, r) →
        (x < W → (x + 1, y) ≠ (c, r) → f x y ≠ f (x + 1) y) ∧
        (y < H → (x, y + 1) ≠ (c, r) → f x y ≠ f x (y + 1)) := by
  let valL := a
  let valR := fun y => b y + 6 * k
  have hr_bnd : |b r + 6 * k - a r| ≤ (W : ℤ) + 2 := by
    have h1 := hbot (r - 1) (by omega)
    have ha_s := ha (r - 1) (by omega)
    have hb_s := hb (r - 1) (by omega)
    have hre : r - 1 + 1 = r := by omega
    rw [hre] at ha_s hb_s
    simp only [abs_eq_max_neg] at h1 ha_s hb_s ⊢
    omega
  have hAll : ∀ y ≤ H, ∀ y2 ≤ H, |valR y2 - valL y| ≤ (W : ℤ) + iabs ((y2 : ℤ) - (y : ℤ)) +
      (if y = r ∧ y2 = r then 2 else 0) := by
    intro y hy y2 hy2
    have hda := steps_dist a H ha
    rcases lt_trichotomy y2 r with h2lt | h2eq | h2gt
    · have h2 := hbot y2 h2lt
      have hd := hda y2 (by omega) y hy
      simp only [abs_eq_max_neg] at h2 hd ⊢
      dsimp [valL, valR, iabs]; split_ifs <;> omega
    · subst y2
      rcases lt_trichotomy y r with hlt | heq | hgt
      · have h1 := hbot (r - 1) (by omega)
        have ha1 := hda y hy (r - 1) (by omega)
        have ha2 := ha (r - 1) (by omega)
        have hb2 := hb (r - 1) (by omega)
        have hre : r - 1 + 1 = r := by omega
        rw [hre] at ha2 hb2
        simp only [abs_eq_max_neg] at h1 ha1 ha2 hb2 ⊢
        dsimp [valL, valR, iabs]; split_ifs <;> omega
      · subst y
        simp only [abs_eq_max_neg] at hr_bnd ⊢
        dsimp [valL, valR, iabs]; omega
      · have h1 := htop (r + 1) (by omega) (by omega)
        have ha1 := hda (r + 1) (by omega) y hy
        have ha2 := ha r hr2
        have hb2 := hb r hr2
        simp only [abs_eq_max_neg] at h1 ha1 ha2 hb2 ⊢
        dsimp [valL, valR, iabs]; split_ifs <;> omega
    · have h2 := htop y2 hy2 h2gt
      have hd := hda y2 hy2 y hy
      simp only [abs_eq_max_neg] at h2 hd ⊢
      dsimp [valL, valR, iabs]; split_ifs <;> omega
  let h : ℕ → ℕ → ℤ := fun x y => hExt H valL valR (dUnslit c r) W x y
  have hB : (∀ y ≤ H, h 0 y = valL y) ∧ (∀ y ≤ H, h W y = valR y) := by
    refine hExt_boundary W H valL valR (dUnslit c r)
      (fun y _ => dUnslit_self c r 0 y) (fun y _ => dUnslit_self c r W y)
      ?_ ?_ ?_ ?_
    · intro y1 hy1 y2 hy2
      have hd := steps_dist a H ha y1 hy1 y2 hy2
      simp only [abs_eq_max_neg] at hd
      dsimp [valL, dUnslit, iabs]; split_ifs <;> omega
    · intro y1 hy1 y2 hy2
      have hA := hAll y1 hy1 y2 hy2
      simp only [abs_eq_max_neg] at hA
      dsimp [valL, valR, dUnslit, iabs] at hA ⊢; split_ifs at hA ⊢ <;> omega
    · intro y1 hy1 y2 hy2
      have hA := hAll y2 hy2 y1 hy1
      simp only [abs_eq_max_neg] at hA
      dsimp [valL, valR, dUnslit, iabs] at hA ⊢; split_ifs at hA ⊢ <;> omega
    · intro y1 hy1 y2 hy2
      have hd := steps_dist b H hb y1 hy1 y2 hy2
      simp only [abs_eq_max_neg] at hd
      dsimp [valR, dUnslit, iabs]; split_ifs <;> omega
  have hPar : ∀ x y, x ≤ W → y ≤ H → (h x y - (a 0 + (x : ℤ) + (y : ℤ))) % 2 = 0 := by
    intro x y hx hy
    apply hExt_mod2
    · intro y1 hy1
      have ha_p := steps_parity a H ha y1 hy1
      have hd_p := dUnslit_parity c r 0 y1 x y
      dsimp [valL]; omega
    · intro y1 hy1
      have hb_p := steps_parity b H hb y1 hy1
      have hd_p := dUnslit_parity c r W y1 x y
      dsimp [valR]; omega
  refine ⟨fun x y => toFin3 (h x y), ?_, ?_⟩
  · intro y hy
    dsimp only
    rw [hB.1 y hy, hB.2 y hy]
    refine ⟨toFin3_val (a y), ?_⟩
    rw [toFin3_val]
    dsimp [valR]; omega
  · intro x hx y hy hcr
    constructor
    · intro hxw hcr1
      have hsub := hExt_sub_bounds H valL valR (dUnslit c r) W x y (x + 1) y (-1) 1
        (fun by1 _ => dUnslit_horiz c r 0 by1 x y (Or.inl (by omega))
          (fun hp => hcr (Prod.ext (by have := congrArg Prod.fst hp; omega) (by have := congrArg Prod.snd hp; omega)))
          (fun hp => hcr1 (Prod.ext (by have := congrArg Prod.fst hp; omega) (by have := congrArg Prod.snd hp; omega))))
        (fun by1 _ => dUnslit_horiz c r W by1 x y (Or.inl (by omega))
          (fun hp => hcr (Prod.ext (by have := congrArg Prod.fst hp; omega) (by have := congrArg Prod.snd hp; omega)))
          (fun hp => hcr1 (Prod.ext (by have := congrArg Prod.fst hp; omega) (by have := congrArg Prod.snd hp; omega))))
      have hp1 := hPar x y hx hy
      have hp2 := hPar (x + 1) y (by omega) hy
      have hb1 : |h (x + 1) y - h x y| ≤ 1 := by
        rw [abs_eq_max_neg]
        change max (hExt H valL valR (dUnslit c r) W (x + 1) y - hExt H valL valR (dUnslit c r) W x y)
          (-(hExt H valL valR (dUnslit c r) W (x + 1) y - hExt H valL valR (dUnslit c r) W x y)) ≤ 1
        omega
      push_cast at hp2
      exact toFin3_ne_of_abs_le_one_odd hb1 (by dsimp only [h] at hp1 hp2 ⊢; omega)
    · intro hyh hcr1
      have hsub := hExt_sub_bounds H valL valR (dUnslit c r) W x y x (y + 1) (-1) 1
        (fun by1 _ => dUnslit_vert c r 0 by1 x y (Or.inl (by omega))
          (fun hp => hcr (Prod.ext (by have := congrArg Prod.fst hp; omega) (by have := congrArg Prod.snd hp; omega)))
          (fun hp => hcr1 (Prod.ext (by have := congrArg Prod.fst hp; omega) (by have := congrArg Prod.snd hp; omega))))
        (fun by1 _ => dUnslit_vert c r W by1 x y (Or.inl (by omega))
          (fun hp => hcr (Prod.ext (by have := congrArg Prod.fst hp; omega) (by have := congrArg Prod.snd hp; omega)))
          (fun hp => hcr1 (Prod.ext (by have := congrArg Prod.fst hp; omega) (by have := congrArg Prod.snd hp; omega))))
      have hp1 := hPar x y hx hy
      have hp2 := hPar x (y + 1) hx (by omega)
      have hb1 : |h x (y + 1) - h x y| ≤ 1 := by
        rw [abs_eq_max_neg]
        change max (hExt H valL valR (dUnslit c r) W x (y + 1) - hExt H valL valR (dUnslit c r) W x y)
          (-(hExt H valL valR (dUnslit c r) W x (y + 1) - hExt H valL valR (dUnslit c r) W x y)) ≤ 1
        omega
      push_cast at hp2
      exact toFin3_ne_of_abs_le_one_odd hb1 (by dsimp only [h] at hp1 hp2 ⊢; omega)

def d0H (c r x1 y1 x2 y2 : ℤ) : ℤ :=
  if (y1 = r ∧ c < x1) ∧ (y2 = r ∧ c < x2) then iabs (x1 - x2)
  else if (y1 ≤ r ∧ r < y2) ∨ (y2 ≤ r ∧ r < y1) then
    (if c ≤ x1 ∧ c ≤ x2 then (x1 - (c - 1)) + (x2 - (c - 1)) else iabs (x1 - x2))
  else iabs (x1 - x2)

def d0V (c r x1 y1 x2 y2 : ℤ) : ℤ :=
  iabs (y1 - y2) +
    if ¬ ((y1 = r ∧ c < x1) ∧ (y2 = r ∧ c < x2)) ∧
      (((y1 = r ∧ c < x1) ∧ r ≤ y2) ∨ ((y2 = r ∧ c < x2) ∧ r ≤ y1)) then 2 else 0

def d0 (c r x1 y1 x2 y2 : ℤ) : ℤ := d0H c r x1 y1 x2 y2 + d0V c r x1 y1 x2 y2

def phi3 (c r x1 y1 x2 y2 : ℤ) : ℤ :=
  let xs := max (c + 1) (min x1 x2)
  min (d0 c r x1 y1 x2 y2)
    (min (d0 c r x1 y1 xs (r + 1) - 5 + d0 c r xs r x2 y2)
         (d0 c r x1 y1 xs r + 7 + d0 c r xs (r + 1) x2 y2))

lemma d0_self (c r x y : ℤ) : d0 c r x y x y = 0 := by
  dsimp [d0, d0H, d0V, iabs]
  split_ifs <;> omega

lemma d0_parity (c r x1 y1 x2 y2 : ℤ) :
    (d0 c r x1 y1 x2 y2 - (x2 - x1) - (y2 - y1)) % 2 = 0 := by
  dsimp [d0, d0H, d0V, iabs]
  split_ifs <;> omega

lemma d0H_horiz (c r x1 y1 x y : ℤ) :
    -1 ≤ d0H c r x1 y1 (x + 1) y - d0H c r x1 y1 x y ∧
      d0H c r x1 y1 (x + 1) y - d0H c r x1 y1 x y ≤ 1 := by
  dsimp [d0H, iabs]
  split_ifs <;> omega

lemma d0V_horiz (c r x1 y1 x y : ℤ)
    (h2 : (x, y) ≠ (c, r)) (h3 : (x + 1, y) ≠ (c, r)) :
    d0V c r x1 y1 (x + 1) y = d0V c r x1 y1 x y := by
  have hne1 : x ≠ c ∨ y ≠ r := by
    by_contra hc; push Not at hc; exact h2 (Prod.ext hc.1 hc.2)
  have hne2 : x + 1 ≠ c ∨ y ≠ r := by
    by_contra hc; push Not at hc; exact h3 (Prod.ext hc.1 hc.2)
  rcases eq_or_ne y r with rfl | hy <;> dsimp [d0V, iabs] <;> split_ifs <;> omega

lemma d0_horiz (c r x1 y1 x y : ℤ)
    (h2 : (x, y) ≠ (c, r)) (h3 : (x + 1, y) ≠ (c, r)) :
    -1 ≤ d0 c r x1 y1 (x + 1) y - d0 c r x1 y1 x y ∧
      d0 c r x1 y1 (x + 1) y - d0 c r x1 y1 x y ≤ 1 := by
  have hH := d0H_horiz c r x1 y1 x y
  have hV := d0V_horiz c r x1 y1 x y h2 h3
  dsimp [d0]
  omega

lemma d0H_vert_nonslit (c r x1 y1 x y : ℤ)
    (h2 : (x, y) ≠ (c, r)) (h3 : (x, y + 1) ≠ (c, r))
    (hnotslit : ¬ (c < x ∧ y = r)) :
    d0H c r x1 y1 x (y + 1) = d0H c r x1 y1 x y := by
  have hne1 : x ≠ c ∨ y ≠ r := by
    by_contra hc; push Not at hc; exact h2 (Prod.ext hc.1 hc.2)
  rcases eq_or_ne y r with rfl | hy
  · have hxc : x < c := by omega
    dsimp [d0H, iabs]
    split_ifs <;> omega
  · dsimp [d0H, iabs]
    split_ifs <;> omega

lemma d0V_vert_nonslit (c r x1 y1 x y : ℤ)
    (hnotslit : ¬ (c < x ∧ y = r)) :
    -1 ≤ d0V c r x1 y1 x (y + 1) - d0V c r x1 y1 x y ∧
      d0V c r x1 y1 x (y + 1) - d0V c r x1 y1 x y ≤ 1 := by
  dsimp [d0V, iabs]
  split_ifs <;> omega

lemma d0_vert_nonslit (c r x1 y1 x y : ℤ)
    (h2 : (x, y) ≠ (c, r)) (h3 : (x, y + 1) ≠ (c, r))
    (hnotslit : ¬ (c < x ∧ y = r)) :
    -1 ≤ d0 c r x1 y1 x (y + 1) - d0 c r x1 y1 x y ∧
      d0 c r x1 y1 x (y + 1) - d0 c r x1 y1 x y ≤ 1 := by
  have hH := d0H_vert_nonslit c r x1 y1 x y h2 h3 hnotslit
  have hV := d0V_vert_nonslit c r x1 y1 x y hnotslit
  dsimp [d0]
  omega

lemma d0_of_x1_lt (c r x1 y1 x2 y2 : ℤ) (hx1 : x1 < c) :
    d0 c r x1 y1 x2 y2 = iabs (x1 - x2) + iabs (y1 - y2) +
      if y2 = r ∧ c < x2 ∧ r ≤ y1 then 2 else 0 := by
  dsimp [d0, d0H, d0V, iabs]
  split_ifs <;> omega

lemma d0_of_x2_lt (c r x1 y1 x2 y2 : ℤ) (hx2 : x2 < c) :
    d0 c r x1 y1 x2 y2 = iabs (x1 - x2) + iabs (y1 - y2) +
      if y1 = r ∧ c < x1 ∧ r ≤ y2 then 2 else 0 := by
  dsimp [d0, d0H, d0V, iabs]
  split_ifs <;> omega

lemma d0_of_both_gt (c r x1 y1 x2 y2 : ℤ) (hx1 : c < x1) (hx2 : c < x2) :
    d0 c r x1 y1 x2 y2 =
      (if (y1 ≤ r ∧ r < y2) ∨ (y2 ≤ r ∧ r < y1) then (x1 - (c - 1)) + (x2 - (c - 1)) else iabs (x1 - x2)) +
      iabs (y1 - y2) +
      if (y1 = r ∧ r < y2) ∨ (y2 = r ∧ r < y1) then 2 else 0 := by
  dsimp [d0, d0H, d0V, iabs]
  split_ifs <;> omega

lemma d0_gt_to_r1 (c r x1 y1 x2 : ℤ) (hx1 : c < x1) (hx2 : c < x2) :
    d0 c r x1 y1 x2 (r + 1) =
      (if y1 ≤ r then (x1 - (c - 1)) + (x2 - (c - 1)) else iabs (x1 - x2)) +
      iabs (y1 - (r + 1)) + if y1 = r then 2 else 0 := by
  rw [d0_of_both_gt c r x1 y1 x2 (r + 1) hx1 hx2]
  split_ifs <;> omega

lemma d0_gt_to_r (c r x1 y1 x2 : ℤ) (hx1 : c < x1) (hx2 : c < x2) :
    d0 c r x1 y1 x2 r =
      (if r < y1 then (x1 - (c - 1)) + (x2 - (c - 1)) else iabs (x1 - x2)) +
      iabs (y1 - r) + if r < y1 then 2 else 0 := by
  rw [d0_of_both_gt c r x1 y1 x2 r hx1 hx2]
  split_ifs <;> omega

lemma d0_gt_from_r (c r x1 x2 y2 : ℤ) (hx1 : c < x1) (hx2 : c < x2) :
    d0 c r x1 r x2 y2 =
      (if r < y2 then (x1 - (c - 1)) + (x2 - (c - 1)) else iabs (x1 - x2)) +
      iabs (r - y2) + if r < y2 then 2 else 0 := by
  rw [d0_of_both_gt c r x1 r x2 y2 hx1 hx2]
  split_ifs <;> omega

lemma d0_gt_from_r1 (c r x1 x2 y2 : ℤ) (hx1 : c < x1) (hx2 : c < x2) :
    d0 c r x1 (r + 1) x2 y2 =
      (if y2 ≤ r then (x1 - (c - 1)) + (x2 - (c - 1)) else iabs (x1 - x2)) +
      iabs (r + 1 - y2) + if y2 = r then 2 else 0 := by
  rw [d0_of_both_gt c r x1 (r + 1) x2 y2 hx1 hx2]
  split_ifs <;> omega

lemma phi3_self (c r W x y : ℤ) (hc1 : 2 ≤ c) (hc2 : c + 2 ≤ W)
    (hx : x = 0 ∨ x = W) : phi3 c r x y x y = 0 := by
  have hself : d0 c r x y x y = 0 := d0_self c r x y
  dsimp [phi3]
  rw [hself]
  apply le_antisymm (min_le_left _ _)
  refine le_min le_rfl (le_min ?_ ?_)
  · rcases hx with rfl | hxW
    · have hs : max (c + 1) (min 0 0) = c + 1 := by omega
      rw [hs, d0_of_x1_lt c r 0 y (c + 1) (r + 1) (by omega),
          d0_of_x2_lt c r (c + 1) r 0 y (by omega)]
      dsimp [iabs]; split_ifs <;> omega
    · rw [hxW]
      have hs : max (c + 1) (min W W) = W := by omega
      have hW : c < W := by omega
      rw [hs, d0_gt_to_r1 c r W y W hW hW, d0_gt_from_r c r W W y hW hW]
      dsimp [iabs]; split_ifs <;> omega
  · rcases hx with rfl | hxW
    · have hs : max (c + 1) (min 0 0) = c + 1 := by omega
      rw [hs, d0_of_x1_lt c r 0 y (c + 1) r (by omega),
          d0_of_x2_lt c r (c + 1) (r + 1) 0 y (by omega)]
      dsimp [iabs]; split_ifs <;> omega
    · rw [hxW]
      have hs : max (c + 1) (min W W) = W := by omega
      have hW : c < W := by omega
      rw [hs, d0_gt_to_r c r W y W hW hW, d0_gt_from_r1 c r W W y hW hW]
      dsimp [iabs]; split_ifs <;> omega

lemma phi3_parity (c r x1 y1 x2 y2 : ℤ) :
    (phi3 c r x1 y1 x2 y2 - (x2 - x1) - (y2 - y1)) % 2 = 0 := by
  dsimp [phi3]
  have hp0 := d0_parity c r x1 y1 x2 y2
  have hp1a := d0_parity c r x1 y1 (max (c + 1) (min x1 x2)) (r + 1)
  have hp1b := d0_parity c r (max (c + 1) (min x1 x2)) r x2 y2
  have hp2a := d0_parity c r x1 y1 (max (c + 1) (min x1 x2)) r
  have hp2b := d0_parity c r (max (c + 1) (min x1 x2)) (r + 1) x2 y2
  omega

lemma phi3_horiz_left (c r y1 x y : ℤ) (hc1 : 2 ≤ c) (hx : 0 ≤ x)
    (h2 : (x, y) ≠ (c, r)) (h3 : (x + 1, y) ≠ (c, r)) :
    -1 ≤ phi3 c r 0 y1 (x + 1) y - phi3 c r 0 y1 x y ∧
      phi3 c r 0 y1 (x + 1) y - phi3 c r 0 y1 x y ≤ 1 := by
  have hs0 : max (c + 1) (min 0 x) = c + 1 := by omega
  have hs1 : max (c + 1) (min 0 (x + 1)) = c + 1 := by omega
  dsimp [phi3]
  rw [hs0, hs1]
  have e0 := d0_horiz c r 0 y1 x y h2 h3
  have e1 := d0_horiz c r (c + 1) r x y h2 h3
  have e2 := d0_horiz c r (c + 1) (r + 1) x y h2 h3
  omega

lemma phi3_horiz_right (c r W y1 x y : ℤ) (_hc1 : 2 ≤ c) (hc2 : c + 2 ≤ W)
    (_hx0 : 0 ≤ x) (hxW : x < W)
    (h2 : (x, y) ≠ (c, r)) (h3 : (x + 1, y) ≠ (c, r)) :
    -1 ≤ phi3 c r W y1 (x + 1) y - phi3 c r W y1 x y ∧
      phi3 c r W y1 (x + 1) y - phi3 c r W y1 x y ≤ 1 := by
  rcases le_or_gt x c with hle | hgt
  · have hs0 : max (c + 1) (min W x) = c + 1 := by omega
    have hs1 : max (c + 1) (min W (x + 1)) = c + 1 := by omega
    dsimp [phi3]
    rw [hs0, hs1]
    have e0 := d0_horiz c r W y1 x y h2 h3
    have e1 := d0_horiz c r (c + 1) r x y h2 h3
    have e2 := d0_horiz c r (c + 1) (r + 1) x y h2 h3
    omega
  · have hs0 : max (c + 1) (min W x) = x := by omega
    have hs1 : max (c + 1) (min W (x + 1)) = x + 1 := by omega
    have hW : c < W := by omega
    have hx1 : c < x + 1 := by omega
    let f0 := fun z => d0 c r W y1 z y
    let f1 := fun z => d0 c r W y1 z (r + 1) - 5 + d0 c r z r z y
    let f2 := fun z => d0 c r W y1 z r + 7 + d0 c r z (r + 1) z y
    have e0 : -1 ≤ f0 (x + 1) - f0 x ∧ f0 (x + 1) - f0 x ≤ 1 :=
      d0_horiz c r W y1 x y h2 h3
    dsimp only [phi3]
    rw [hs0, hs1]
    change -1 ≤ min (f0 (x + 1)) (min (f1 (x + 1)) (f2 (x + 1))) -
        min (f0 x) (min (f1 x) (f2 x)) ∧
      min (f0 (x + 1)) (min (f1 (x + 1)) (f2 (x + 1))) -
        min (f0 x) (min (f1 x) (f2 x)) ≤ 1
    rcases le_or_gt y1 r with hy1 | hy1 <;> rcases le_or_gt y r with hy | hy
    · have hf1 : -1 ≤ f1 (x + 1) - f1 x ∧ f1 (x + 1) - f1 x ≤ 1 := by
        dsimp only [f1]
        rw [d0_gt_to_r1 c r W y1 (x + 1) hW hx1, d0_gt_from_r c r (x + 1) (x + 1) y hx1 hx1,
            d0_gt_to_r1 c r W y1 x hW hgt, d0_gt_from_r c r x x y hgt hgt]
        dsimp [iabs]; split_ifs <;> omega
      have hf2 : -1 ≤ f2 (x + 1) - f2 x ∧ f2 (x + 1) - f2 x ≤ 1 := by
        dsimp only [f2]
        rw [d0_gt_to_r c r W y1 (x + 1) hW hx1, d0_gt_from_r1 c r (x + 1) (x + 1) y hx1 hx1,
            d0_gt_to_r c r W y1 x hW hgt, d0_gt_from_r1 c r x x y hgt hgt]
        dsimp [iabs]; split_ifs <;> omega
      omega
    · have hdom : ∀ z, c < z → f0 z ≤ f1 z := by
        intro z hz
        dsimp only [f0, f1]
        rw [d0_of_both_gt c r W y1 z y hW hz, d0_gt_to_r1 c r W y1 z hW hz,
            d0_gt_from_r c r z z y hz hz]
        dsimp [iabs]; split_ifs <;> omega
      have hf2 : -1 ≤ f2 (x + 1) - f2 x ∧ f2 (x + 1) - f2 x ≤ 1 := by
        dsimp only [f2]
        rw [d0_gt_to_r c r W y1 (x + 1) hW hx1, d0_gt_from_r1 c r (x + 1) (x + 1) y hx1 hx1,
            d0_gt_to_r c r W y1 x hW hgt, d0_gt_from_r1 c r x x y hgt hgt]
        dsimp [iabs]; split_ifs <;> omega
      have hd0 := hdom x hgt
      have hd1 := hdom (x + 1) hx1
      omega
    · have hdom : ∀ z, c < z → f0 z ≤ f2 z := by
        intro z hz
        dsimp only [f0, f2]
        rw [d0_of_both_gt c r W y1 z y hW hz, d0_gt_to_r c r W y1 z hW hz,
            d0_gt_from_r1 c r z z y hz hz]
        dsimp [iabs]; split_ifs <;> omega
      have hf1 : -1 ≤ f1 (x + 1) - f1 x ∧ f1 (x + 1) - f1 x ≤ 1 := by
        dsimp only [f1]
        rw [d0_gt_to_r1 c r W y1 (x + 1) hW hx1, d0_gt_from_r c r (x + 1) (x + 1) y hx1 hx1,
            d0_gt_to_r1 c r W y1 x hW hgt, d0_gt_from_r c r x x y hgt hgt]
        dsimp [iabs]; split_ifs <;> omega
      have hd0 := hdom x hgt
      have hd1 := hdom (x + 1) hx1
      omega
    · have hf1 : -1 ≤ f1 (x + 1) - f1 x ∧ f1 (x + 1) - f1 x ≤ 1 := by
        dsimp only [f1]
        rw [d0_gt_to_r1 c r W y1 (x + 1) hW hx1, d0_gt_from_r c r (x + 1) (x + 1) y hx1 hx1,
            d0_gt_to_r1 c r W y1 x hW hgt, d0_gt_from_r c r x x y hgt hgt]
        dsimp [iabs]; split_ifs <;> omega
      have hf2 : -1 ≤ f2 (x + 1) - f2 x ∧ f2 (x + 1) - f2 x ≤ 1 := by
        dsimp only [f2]
        rw [d0_gt_to_r c r W y1 (x + 1) hW hx1, d0_gt_from_r1 c r (x + 1) (x + 1) y hx1 hx1,
            d0_gt_to_r c r W y1 x hW hgt, d0_gt_from_r1 c r x x y hgt hgt]
        dsimp [iabs]; split_ifs <;> omega
      omega

lemma phi3_vert_nonslit (c r bx by1 x y : ℤ)
    (h2 : (x, y) ≠ (c, r)) (h3 : (x, y + 1) ≠ (c, r))
    (hnotslit : ¬ (c < x ∧ y = r)) :
    -1 ≤ phi3 c r bx by1 x (y + 1) - phi3 c r bx by1 x y ∧
      phi3 c r bx by1 x (y + 1) - phi3 c r bx by1 x y ≤ 1 := by
  dsimp [phi3]
  have e0 := d0_vert_nonslit c r bx by1 x y h2 h3 hnotslit
  have e1 := d0_vert_nonslit c r (max (c + 1) (min bx x)) r x y h2 h3 hnotslit
  have e2 := d0_vert_nonslit c r (max (c + 1) (min bx x)) (r + 1) x y h2 h3 hnotslit
  omega

lemma phi3_vert_slit (c r W bx by1 x : ℤ) (hc1 : 2 ≤ c) (hc2 : c + 2 ≤ W)
    (hbx : bx = 0 ∨ bx = W) (hx : c < x) (hxW : x ≤ W) :
    5 ≤ phi3 c r bx by1 x (r + 1) - phi3 c r bx by1 x r ∧
      phi3 c r bx by1 x (r + 1) - phi3 c r bx by1 x r ≤ 7 := by
  rcases hbx with rfl | hxW'
  · have hs : max (c + 1) (min 0 x) = c + 1 := by omega
    have h0c : (0 : ℤ) < c := by omega
    have hc1g : c < c + 1 := by omega
    dsimp [phi3]
    simp_rw [hs]
    rw [d0_of_x1_lt c r 0 by1 x (r + 1) h0c,
        d0_of_x1_lt c r 0 by1 (c + 1) (r + 1) h0c,
        d0_gt_from_r c r (c + 1) x (r + 1) hc1g hx,
        d0_of_x1_lt c r 0 by1 (c + 1) r h0c,
        d0_gt_from_r1 c r (c + 1) x (r + 1) hc1g hx,
        d0_of_x1_lt c r 0 by1 x r h0c,
        d0_gt_from_r c r (c + 1) x r hc1g hx,
        d0_gt_from_r1 c r (c + 1) x r hc1g hx]
    by_cases h2 : r ≤ by1 <;>
      simp only [h2,
        iff_false_intro (show ¬ (r + 1 ≤ r) by omega),
        iff_true_intro (show r < r + 1 by omega),
        iff_true_intro (le_refl r), iff_false_intro (lt_irrefl r),
        ite_true, ite_false, iabs] <;>
      omega
  · rw [hxW']
    have hs : max (c + 1) (min W x) = x := by omega
    dsimp only [phi3]
    simp_rw [hs]
    have hself0 : d0 c r x r x r = 0 := d0_self c r x r
    have hself1 : d0 c r x (r + 1) x (r + 1) = 0 := d0_self c r x (r + 1)
    have hc1g : d0 c r x r x (r + 1) ≥ 5 := by
      rw [d0_gt_from_r c r x x (r + 1) hx hx]
      dsimp [iabs]; split_ifs <;> omega
    have hc2g : d0 c r x (r + 1) x r ≥ 0 := by
      rw [d0_gt_from_r1 c r x x r hx hx]
      dsimp [iabs]; split_ifs <;> omega
    rw [hself0, hself1]
    omega

lemma km_succ_implies_sides (W H c r : ℕ) (hc1 : 2 ≤ c) (hc2 : c + 2 ≤ W) (hr1 : 0 < r) (hr2 : r < H)
    (a b : ℕ → ℤ) (ha : ∀ i < H, |a (i + 1) - a i| = 1) (hb : ∀ i < H, |b (i + 1) - b i| = 1)
    (hpar : (b 0 - a 0 - (W : ℤ)) % 2 = 0)
    (k : ℤ) (hbot : ∀ y < r, |b y + 6 * k - a y| ≤ (W : ℤ))
    (htop : ∀ y ≤ H, r < y → |b y + 6 * (k + 1) - a y| ≤ (W : ℤ)) :
    ∃ f : ℕ → ℕ → Fin 3,
      (∀ y ≤ H, ((f 0 y).val : ℤ) = a y % 3 ∧ ((f W y).val : ℤ) = b y % 3) ∧
      ∀ x ≤ W, ∀ y ≤ H, (x, y) ≠ (c, r) →
        (x < W → (x + 1, y) ≠ (c, r) → f x y ≠ f (x + 1) y) ∧
        (y < H → (x, y + 1) ≠ (c, r) → f x y ≠ f x (y + 1)) := by
  let valL := a
  let valR := fun y => if y ≤ r then b y + 6 * k else b y + 6 * (k + 1)
  have hda := steps_dist a H ha
  have hbr_plus : b r + 6 * k - a r ≤ (W : ℤ) - 4 := by
    have h1 := htop (r + 1) (by omega) (by omega)
    have ha1 := ha r hr2
    have hb1 := hb r hr2
    rw [abs_eq_max_neg] at h1 ha1 hb1
    omega
  have hbr_minus : a r - (b r + 6 * k) ≤ (W : ℤ) + 2 := by
    have h1 := hbot (r - 1) (by omega)
    have ha1 := ha (r - 1) (by omega)
    have hb1 := hb (r - 1) (by omega)
    have hre : r - 1 + 1 = r := by omega
    rw [hre] at ha1 hb1
    rw [abs_eq_max_neg] at h1 ha1 hb1
    omega
  let h : ℕ → ℕ → ℤ := fun x y => hExt H valL valR (phi3 c r) W x y
  have hB : (∀ y ≤ H, h 0 y = valL y) ∧ (∀ y ≤ H, h W y = valR y) := by
    refine hExt_boundary W H valL valR (phi3 c r)
      (fun y _ => phi3_self c r W 0 y (by omega) (by omega) (Or.inl rfl))
      (fun y _ => phi3_self c r W W y (by omega) (by omega) (Or.inr rfl))
      ?_ ?_ ?_ ?_
    · intro y1 hy1 y2 hy2
      have hd := hda y1 hy1 y2 hy2
      simp only [abs_eq_max_neg] at hd
      have h0c : (0 : ℤ) < c := by omega
      have hc1g : (c : ℤ) < c + 1 := by omega
      have hs : max ((c : ℤ) + 1) (min 0 0) = (c : ℤ) + 1 := by omega
      dsimp [valL, phi3]
      simp_rw [hs]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [d0_of_x1_lt c r 0 y1 0 y2 h0c]
        dsimp [iabs]; split_ifs <;> omega
      · rw [d0_of_x1_lt c r 0 y1 (c + 1) (r + 1) h0c, d0_of_x2_lt c r (c + 1) r 0 y2 h0c]
        by_cases h2 : (r : ℤ) ≤ y2 <;>
          simp only [h2, iff_true_intro hc1g, iff_false_intro (show ¬ ((r : ℤ) + 1 = r) by omega),
            true_and, false_and, and_true, and_false, ite_true, ite_false, iabs] <;>
          omega
      · rw [d0_of_x1_lt c r 0 y1 (c + 1) r h0c, d0_of_x2_lt c r (c + 1) (r + 1) 0 y2 h0c]
        by_cases h1 : (r : ℤ) ≤ y1 <;>
          simp only [h1, iff_true_intro hc1g, iff_false_intro (show ¬ ((r : ℤ) + 1 = r) by omega),
            true_and, false_and, and_true, and_false, ite_true, ite_false, iabs] <;>
          omega
    · intro y1 hy1 y2 hy2
      have h0c : (0 : ℤ) < c := by omega
      have hW : (c : ℤ) < W := by omega
      have hc1g : (c : ℤ) < c + 1 := by omega
      have hs : max ((c : ℤ) + 1) (min 0 (W : ℤ)) = (c : ℤ) + 1 := by omega
      have hmid : ∀ (y1 y2 : ℕ), y1 ≤ H → y2 ≤ H →
          valR y2 - valL y1 ≤ (W : ℤ) + iabs ((y2 : ℤ) - (y1 : ℤ)) +
            (if y2 = r then (if r < y1 then -6 else -4) else 0) := by
        intro u v hu hv
        rcases lt_trichotomy v r with hv_lt | hv_eq | hv_gt
        · have h2 := hbot v hv_lt
          have hd := hda v (by omega) u hu
          simp only [abs_eq_max_neg] at h2 hd
          dsimp [valL, valR, iabs]; split_ifs <;> omega
        · subst v
          rcases lt_trichotomy u r with hu_lt | hu_eq | hu_gt
          · have hd := hda r (by omega) u hu
            simp only [abs_eq_max_neg] at hd
            dsimp [valL, valR, iabs]; split_ifs <;> omega
          · subst u
            dsimp [valL, valR, iabs]; split_ifs <;> omega
          · have hd := hda (r + 1) (by omega) u hu
            have ha1 := ha r hr2
            have hb1 := hb r hr2
            have h2 := htop (r + 1) (by omega) (by omega)
            simp only [abs_eq_max_neg] at h2 hd ha1 hb1
            push_cast at hd
            dsimp [valL, valR, iabs]; split_ifs <;> omega
        · have h2 := htop v hv hv_gt
          have hd := hda v hv u hu
          simp only [abs_eq_max_neg] at h2 hd
          dsimp [valL, valR, iabs]; split_ifs <;> omega
      have hm := hmid y1 y2 hy1 hy2
      dsimp [phi3]
      simp_rw [hs]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [d0_of_x1_lt c r 0 y1 W y2 h0c]
        by_cases h2e : y2 = r <;> by_cases h1r : (r : ℤ) ≤ y1 <;> by_cases h1lt : r < y1 <;>
          simp only [h2e, h1r, h1lt, iff_true_intro hW,
            show ((y2 : ℤ) = r) ↔ (y2 = r) from Int.ofNat_inj,
            and_true, and_false, ite_true, ite_false, iabs] at hm ⊢ <;>
          omega
      · rw [d0_of_x1_lt c r 0 y1 (c + 1) (r + 1) h0c, d0_gt_from_r c r (c + 1) W y2 hc1g hW]
        rcases le_or_gt y2 r with h2le | h2gt
        · have htop1 := htop (r + 1) (by omega) (by omega)
          have hdb1 := steps_dist b H hb y2 hy2 (r + 1) (by omega)
          have hda1 := hda (r + 1) (by omega) y1 hy1
          simp only [abs_eq_max_neg] at htop1 hdb1 hda1
          push_cast at hdb1 hda1
          dsimp [valL, valR, iabs]
          split_ifs <;> omega
        · dsimp [iabs] at hm ⊢
          split_ifs at hm ⊢ <;> omega
      · rw [d0_of_x1_lt c r 0 y1 (c + 1) r h0c, d0_gt_from_r1 c r (c + 1) W y2 hc1g hW]
        by_cases h1 : (r : ℤ) ≤ y1 <;> by_cases h1lt : r < y1 <;>
          by_cases h2le : (y2 : ℤ) ≤ r <;> by_cases h2e : y2 = r <;>
          simp only [h1, h1lt, h2le, h2e, iff_true_intro hc1g,
            show ((y2 : ℤ) = r) ↔ (y2 = r) from Int.ofNat_inj,
            and_true, and_false, ite_true, ite_false, iabs] at hm ⊢ <;>
          omega
    · intro y1 hy1 y2 hy2
      have h0c : (0 : ℤ) < c := by omega
      have hW : (c : ℤ) < W := by omega
      have hc1g : (c : ℤ) < c + 1 := by omega
      have hs : max ((c : ℤ) + 1) (min (W : ℤ) 0) = (c : ℤ) + 1 := by omega
      have hmid : ∀ (y1 y2 : ℕ), y1 ≤ H → y2 ≤ H →
          valL y2 - valR y1 ≤ (W : ℤ) + iabs ((y1 : ℤ) - (y2 : ℤ)) +
            (if y1 = r ∧ r ≤ y2 then 2 else 0) := by
        intro u v hu hv
        rcases lt_trichotomy u r with hu_lt | hu_eq | hu_gt
        · have h1 := hbot u hu_lt
          have hd := hda u (by omega) v hv
          simp only [abs_eq_max_neg] at h1 hd
          dsimp [valL, valR, iabs]; split_ifs <;> omega
        · subst u
          rcases lt_trichotomy v r with hv_lt | hv_eq | hv_gt
          · have h1 := hbot (r - 1) (by omega)
            have hd := hda (r - 1) (by omega) v hv
            have hb1 := hb (r - 1) (by omega)
            have hr_pred : r - 1 + 1 = r := by omega
            rw [hr_pred] at hb1
            simp only [abs_eq_max_neg] at h1 hd hb1
            dsimp [valL, valR, iabs]; split_ifs <;> omega
          · subst v
            dsimp [valL, valR, iabs]; split_ifs <;> omega
          · have hd := hda r (by omega) v hv
            simp only [abs_eq_max_neg] at hd
            dsimp [valL, valR, iabs]; split_ifs <;> omega
        · have h1 := htop u hu hu_gt
          have hd := hda u hu v hv
          simp only [abs_eq_max_neg] at h1 hd
          dsimp [valL, valR, iabs]; split_ifs <;> omega
      have hm := hmid y1 y2 hy1 hy2
      dsimp [phi3]
      simp_rw [hs]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [d0_of_x2_lt c r W y1 0 y2 h0c]
        by_cases h1e : y1 = r <;> by_cases h2r : (r : ℤ) ≤ y2 <;>
          simp only [h1e, h2r, iff_true_intro hW,
            show ((y1 : ℤ) = r) ↔ (y1 = r) from Int.ofNat_inj,
            show r ≤ y2 ↔ (r : ℤ) ≤ y2 from Int.ofNat_le.symm,
            and_true, and_false, ite_true, ite_false, iabs] at hm ⊢ <;>
          omega
      · rw [d0_gt_to_r1 c r W y1 (c + 1) hW hc1g, d0_of_x2_lt c r (c + 1) r 0 y2 h0c]
        rcases le_or_gt y1 r with h1le | h1gt
        · dsimp [iabs] at hm ⊢
          split_ifs at hm ⊢ <;> omega
        · have hbot1 := hbot (r - 1) (by omega)
          have hdb1 := steps_dist b H hb (r - 1) (by omega) y1 hy1
          have hda1 := hda (r - 1) (by omega) y2 hy2
          have hr1z : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
          simp only [abs_eq_max_neg] at hbot1 hdb1 hda1
          rw [hr1z] at hdb1 hda1
          dsimp [valL, valR, iabs]
          split_ifs <;> omega
      · rw [d0_gt_to_r c r W y1 (c + 1) hW hc1g, d0_of_x2_lt c r (c + 1) (r + 1) 0 y2 h0c]
        by_cases h1le : (y1 : ℤ) ≤ r <;> by_cases h1e : y1 = r <;> by_cases h2r : r ≤ y2 <;>
          simp only [h1le, h1e, h2r, show ((r : ℤ) < y1) ↔ ¬ ((y1 : ℤ) ≤ r) by omega,
            iff_false_intro (show ¬ ((r : ℤ) + 1 = r) by omega),
            and_true, and_false, ite_true, ite_false, iabs] at hm ⊢ <;>
          omega
    · intro y1 hy1 y2 hy2
      have hd := steps_dist b H hb y1 hy1 y2 hy2
      simp only [abs_eq_max_neg] at hd
      have hW : (c : ℤ) < W := by omega
      have hxs : max ((c : ℤ) + 1) (min (W : ℤ) (W : ℤ)) = (W : ℤ) := by omega
      dsimp [phi3]
      simp_rw [hxs]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [d0_of_both_gt c r W y1 W y2 hW hW]
        by_cases h1 : (y1 : ℤ) ≤ r <;> by_cases h1e : (y1 : ℤ) = r <;>
          by_cases h2 : (y2 : ℤ) ≤ r <;> by_cases h2e : (y2 : ℤ) = r <;>
          simp only [valR, iabs, h1, h1e, h2, h2e,
            show y1 ≤ r ↔ (y1 : ℤ) ≤ r from Int.ofNat_le.symm,
            show y2 ≤ r ↔ (y2 : ℤ) ≤ r from Int.ofNat_le.symm,
            show ((r : ℤ) < y1) ↔ ¬ ((y1 : ℤ) ≤ r) by omega,
            show ((r : ℤ) < y2) ↔ ¬ ((y2 : ℤ) ≤ r) by omega,
            true_and, false_and, and_true, and_false, or_true, or_false,
            ite_true, ite_false, not_true_eq_false, not_false_eq_true] <;>
          omega
      · rw [d0_gt_to_r1 c r W y1 W hW hW, d0_gt_from_r c r W W y2 hW hW]
        by_cases h1 : (y1 : ℤ) ≤ r <;> by_cases h1e : (y1 : ℤ) = r <;>
          by_cases h2 : (y2 : ℤ) ≤ r <;>
          simp only [valR, iabs, h1, h1e, h2,
            show y1 ≤ r ↔ (y1 : ℤ) ≤ r from Int.ofNat_le.symm,
            show y2 ≤ r ↔ (y2 : ℤ) ≤ r from Int.ofNat_le.symm,
            show ((r : ℤ) < y2) ↔ ¬ ((y2 : ℤ) ≤ r) by omega,
            ite_true, ite_false, not_true_eq_false, not_false_eq_true] <;>
          omega
      · rw [d0_gt_to_r c r W y1 W hW hW, d0_gt_from_r1 c r W W y2 hW hW]
        by_cases h1 : (y1 : ℤ) ≤ r <;>
          by_cases h2 : (y2 : ℤ) ≤ r <;> by_cases h2e : (y2 : ℤ) = r <;>
          simp only [valR, iabs, h1, h2, h2e,
            show y1 ≤ r ↔ (y1 : ℤ) ≤ r from Int.ofNat_le.symm,
            show y2 ≤ r ↔ (y2 : ℤ) ≤ r from Int.ofNat_le.symm,
            show ((r : ℤ) < y1) ↔ ¬ ((y1 : ℤ) ≤ r) by omega,
            ite_true, ite_false, not_true_eq_false, not_false_eq_true] <;>
          omega
  have hPar : ∀ x y, x ≤ W → y ≤ H → (h x y - (a 0 + (x : ℤ) + (y : ℤ))) % 2 = 0 := by
    intro x y hx hy
    apply hExt_mod2
    · intro y1 hy1
      have ha_p := steps_parity a H ha y1 hy1
      have hd_p := phi3_parity c r 0 y1 x y
      dsimp [valL]; omega
    · intro y1 hy1
      have hb_p := steps_parity b H hb y1 hy1
      have hd_p := phi3_parity c r W y1 x y
      dsimp [valR]; split_ifs <;> omega
  refine ⟨fun x y => toFin3 (h x y), ?_, ?_⟩
  · intro y hy
    dsimp only
    rw [hB.1 y hy, hB.2 y hy]
    refine ⟨toFin3_val (a y), ?_⟩
    rw [toFin3_val]
    dsimp [valR]; split_ifs <;> omega
  · intro x hx y hy hcr
    constructor
    · intro hxw hcr1
      have hsub := hExt_sub_bounds H valL valR (phi3 c r) W x y (x + 1) y (-1) 1
        (fun by1 _ => phi3_horiz_left c r by1 x y (by omega) (by omega)
          (fun hp => hcr (Prod.ext (by have := congrArg Prod.fst hp; omega) (by have := congrArg Prod.snd hp; omega)))
          (fun hp => hcr1 (Prod.ext (by have := congrArg Prod.fst hp; omega) (by have := congrArg Prod.snd hp; omega))))
        (fun by1 _ => phi3_horiz_right c r W by1 x y (by omega) (by omega) (by omega) (by omega)
          (fun hp => hcr (Prod.ext (by have := congrArg Prod.fst hp; omega) (by have := congrArg Prod.snd hp; omega)))
          (fun hp => hcr1 (Prod.ext (by have := congrArg Prod.fst hp; omega) (by have := congrArg Prod.snd hp; omega))))
      have hp1 := hPar x y hx hy
      have hp2 := hPar (x + 1) y (by omega) hy
      have hb1 : |h (x + 1) y - h x y| ≤ 1 := by
        rw [abs_eq_max_neg]
        change max (hExt H valL valR (phi3 c r) W (x + 1) y - hExt H valL valR (phi3 c r) W x y)
          (-(hExt H valL valR (phi3 c r) W (x + 1) y - hExt H valL valR (phi3 c r) W x y)) ≤ 1
        omega
      push_cast at hp2
      exact toFin3_ne_of_abs_le_one_odd hb1 (by dsimp only [h] at hp1 hp2 ⊢; omega)
    · intro hyh hcr1
      by_cases hslit : c < x ∧ y = r
      · have hsub := hExt_sub_bounds H valL valR (phi3 c r) W x y x (y + 1) 5 7
          (fun by1 _ => by
            have heq : (y : ℤ) = r := by omega
            push_cast
            rw [heq]
            exact phi3_vert_slit c r W 0 by1 x (by omega) (by omega) (Or.inl rfl) (by omega) (by omega))
          (fun by1 _ => by
            have heq : (y : ℤ) = r := by omega
            push_cast
            rw [heq]
            exact phi3_vert_slit c r W W by1 x (by omega) (by omega) (Or.inr rfl) (by omega) (by omega))
        have hp1 := hPar x y hx hy
        have hp2 := hPar x (y + 1) hx (by omega)
        push_cast at hp2
        exact toFin3_ne_of_slit (z1 := h x y) (z2 := h x (y + 1)) hsub.1 hsub.2
          (by dsimp only [h] at hp1 hp2 ⊢; omega)
      · have hnotslit : ¬ ((c : ℤ) < x ∧ (y : ℤ) = r) := by
          intro hq; apply hslit; omega
        have hsub := hExt_sub_bounds H valL valR (phi3 c r) W x y x (y + 1) (-1) 1
          (fun by1 _ => phi3_vert_nonslit c r 0 by1 x y
            (fun hp => hcr (Prod.ext (by have := congrArg Prod.fst hp; omega) (by have := congrArg Prod.snd hp; omega)))
            (fun hp => hcr1 (Prod.ext (by have := congrArg Prod.fst hp; omega) (by have := congrArg Prod.snd hp; omega)))
            hnotslit)
          (fun by1 _ => phi3_vert_nonslit c r W by1 x y
            (fun hp => hcr (Prod.ext (by have := congrArg Prod.fst hp; omega) (by have := congrArg Prod.snd hp; omega)))
            (fun hp => hcr1 (Prod.ext (by have := congrArg Prod.fst hp; omega) (by have := congrArg Prod.snd hp; omega)))
            hnotslit)
        have hp1 := hPar x y hx hy
        have hp2 := hPar x (y + 1) hx (by omega)
        have hb1 : |h x (y + 1) - h x y| ≤ 1 := by
          rw [abs_eq_max_neg]
          change max (hExt H valL valR (phi3 c r) W x (y + 1) - hExt H valL valR (phi3 c r) W x y)
            (-(hExt H valL valR (phi3 c r) W x (y + 1) - hExt H valL valR (phi3 c r) W x y)) ≤ 1
          omega
        push_cast at hp2
        exact toFin3_ne_of_abs_le_one_odd hb1 (by dsimp only [h] at hp1 hp2 ⊢; omega)

lemma km_implies_sides (W H c r : ℕ) (hc1 : 2 ≤ c) (hc2 : c + 2 ≤ W) (hr1 : 0 < r) (hr2 : r < H)
    (a b : ℕ → ℤ) (ha : ∀ i < H, |a (i + 1) - a i| = 1) (hb : ∀ i < H, |b (i + 1) - b i| = 1)
    (hpar : (b 0 - a 0 - (W : ℤ)) % 2 = 0)
    (k m : ℤ) (hkm : |k - m| ≤ 1)
    (hbot : ∀ y < r, |b y + 6 * k - a y| ≤ (W : ℤ))
    (htop : ∀ y ≤ H, r < y → |b y + 6 * m - a y| ≤ (W : ℤ)) :
    ∃ f : ℕ → ℕ → Fin 3,
      (∀ y ≤ H, ((f 0 y).val : ℤ) = a y % 3 ∧ ((f W y).val : ℤ) = b y % 3) ∧
      ∀ x ≤ W, ∀ y ≤ H, (x, y) ≠ (c, r) →
        (x < W → (x + 1, y) ≠ (c, r) → f x y ≠ f (x + 1) y) ∧
        (y < H → (x, y + 1) ≠ (c, r) → f x y ≠ f x (y + 1)) := by
  have hcases : m = k ∨ m = k + 1 ∨ m = k - 1 := by
    rw [abs_eq_max_neg] at hkm
    omega
  rcases hcases with hmk | hmk | hmk
  · rw [hmk] at htop
    exact km_eq_implies_sides W H c r hc1 hc2 hr1 hr2 a b ha hb hpar k hbot htop
  · rw [hmk] at htop
    exact km_succ_implies_sides W H c r hc1 hc2 hr1 hr2 a b ha hb hpar k hbot htop
  · rw [hmk] at htop
    have hneg := km_succ_implies_sides W H c r hc1 hc2 hr1 hr2
      (fun y => -a y) (fun y => -b y)
      (fun i hi => by have h := ha i hi; rw [abs_eq_max_neg] at h ⊢; omega)
      (fun i hi => by have h := hb i hi; rw [abs_eq_max_neg] at h ⊢; omega)
      (by omega) (-k)
      (fun y hy => by have h := hbot y hy; rw [abs_eq_max_neg] at h ⊢; omega)
      (fun y hy hry => by have h := htop y hy hry; rw [abs_eq_max_neg] at h ⊢; omega)
    obtain ⟨f, hfB, hfE⟩ := hneg
    refine ⟨fun x y => toFin3 (-((f x y).val : ℤ)), ?_, ?_⟩
    · intro y hy
      have hb1 := (hfB y hy).1
      have hb2 := (hfB y hy).2
      dsimp only
      rw [toFin3_val, toFin3_val]
      omega
    · intro x hx y hy hcr
      have h1 := hfE x hx y hy hcr
      constructor
      · intro hxw hcr1 heq
        have hv := congrArg Fin.val heq
        dsimp [toFin3] at hv
        exact (h1.1 hxw hcr1) (Fin.ext (by omega))
      · intro hyh hcr1 heq
        have hv := congrArg Fin.val heq
        dsimp [toFin3] at hv
        exact (h1.2 hyh hcr1) (Fin.ext (by omega))

end PEqualNP.Outside.L_lib_2208

theorem PEqualNP.Outside.L_lib_2208 : (∀ (W H c r : Nat), 2 ≤ c → c+2 ≤ W → 0 < r → r < H →
  let steps := fun (a : Nat → Int) => ∀ i < H, |a (i+1) - a i| = 1
  let sides := fun (a b : Nat → Int) =>
    ∃ f : Nat → Nat → Fin 3,
      (∀ y ≤ H, ((f 0 y).val : Int) = a y % 3 ∧ ((f W y).val : Int) = b y % 3) ∧
      ∀ x ≤ W, ∀ y ≤ H, (x,y) ≠ (c,r) →
        (x < W → (x+1,y) ≠ (c,r) → f x y ≠ f (x+1) y) ∧
        (y < H → (x,y+1) ≠ (c,r) → f x y ≠ f x (y+1))
  ∀ a b : Nat → Int, steps a → steps b → (b 0 - a 0 - (W : Int)) % 2 = 0 →
    (sides a b ↔ ∃ k m : Int, |k-m| ≤ 1 ∧
      (∀ y < r, |b y + 6*k - a y| ≤ (W : Int)) ∧
      (∀ y ≤ H, r < y → |b y + 6*m - a y| ≤ (W : Int)))) := by
  intro W H c r hc1 hc2 hr1 hr2 steps sides a b ha hb hpar
  constructor
  · intro hs
    exact PEqualNP.Outside.L_lib_2208.sides_implies_km W H c r hc1 hc2 hr1 hr2 a b ha hb hpar hs
  · rintro ⟨k, m, hkm, hbot, htop⟩
    exact PEqualNP.Outside.L_lib_2208.km_implies_sides W H c r hc1 hc2 hr1 hr2 a b ha hb hpar k m hkm hbot htop
