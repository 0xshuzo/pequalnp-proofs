import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25429

-- Gadget and transport lemmas adapted from the public checked library rows
-- L25377, L25392, L25393 and L25416.

namespace L25377Aux

/-- the colour of an extra with offset e from L -/
theorem extra_col_lt (e : ℕ) :
    (if e / 2 % 2 = e % 2 then 1 - e / 2 % 2 else 2) < 3 := by
  split <;> omega

end L25377Aux

theorem support25377 :
    ∀ (nb ne : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ), (∀ v : ℕ, v < nb → c v % 2 = 0) →
      let L := 2 * ne
      let A : (ℕ → ℕ) → ℕ → ℕ → Prop := fun c x y =>
        (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
        (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
        (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
        (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
          (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
           ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))
      let col : ℕ → ℕ := fun x => if x < L then x % 2 else (if (x - L) / 2 % 2 = (x - L) % 2 then 1 - (x - L) / 2 % 2 else 2)
      (∀ x : ℕ, col x < 3) ∧ ∀ x y : ℕ, A c x y → col x ≠ col y := by
  intro nb ne inc c hc L A col
  refine ⟨?_, ?_⟩
  · intro x
    simp only [col]
    repeat' split
    all_goals omega
  · intro x y hA
    simp only [A] at hA
    simp only [col]
    rcases hA with ⟨hx, hy, _, _⟩ | ⟨hx, hy, _, h⟩ | ⟨hy, hx, _, h⟩ | ⟨hx, hy, _, hv, h⟩
    · rw [if_pos hx, if_pos hy]; omega
    · rw [if_pos hx, if_neg (Nat.not_lt_of_le hy)]
      rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> (repeat' split) <;> omega
    · rw [if_pos hy, if_neg (Nat.not_lt_of_le hx)]
      rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> (repeat' split) <;> omega
    · rw [if_neg (Nat.not_lt_of_le hx), if_neg (Nat.not_lt_of_le hy)]
      have hcv := hc ((x - L) / 8) hv
      generalize c ((x - L) / 8) = cv at h hcv
      rcases h with ⟨_, h1, h2⟩ | ⟨_, h⟩ <;> (repeat' split) <;> omega


namespace L25392Aux

/-- toggle the bit of weight p -/
def T (p e : ℕ) : ℕ := if e / p % 2 = 0 then e + p else e - p

/-- the flip on an extra's offset, given which of its two slots hold the flipped edge -/
def G (P0 P1 : Prop) [Decidable P0] [Decidable P1] (e : ℕ) : ℕ :=
  if P1 then T 1 (if P0 then T 2 e else e) else (if P0 then T 2 e else e)

theorem gfacts (P0 P1 : Prop) [Decidable P0] [Decidable P1] (e : ℕ) :
    G P0 P1 e / 8 = e / 8 ∧ G P0 P1 e / 4 % 2 = e / 4 % 2 ∧
    (G P0 P1 e / 2 % 2 + e / 2 % 2 + (if P0 then 1 else 0)) % 2 = 0 ∧
    (G P0 P1 e % 2 + e % 2 + (if P1 then 1 else 0)) % 2 = 0 := by
  unfold G T
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

/-- the four slots of a base vertex hold j0 once at w, once at w', never elsewhere -/
theorem count0 (nb j0 w w' i i' : ℕ) (inc : ℕ → ℕ → ℕ)
    (hw : w < nb) (hw' : w' < nb) (hne : w ≠ w') (hi : i < 4) (hi' : i' < 4)
    (hii : inc w i = j0) (hii' : inc w' i' = j0)
    (hu : ∀ v k : ℕ, v < nb → k < 4 → inc v k = j0 → (v = w ∧ k = i) ∨ (v = w' ∧ k = i'))
    (v : ℕ) (hv : v < nb) :
    (if inc v 0 = j0 then 1 else 0) + (if inc v 1 = j0 then 1 else 0) +
      (if inc v 2 = j0 then 1 else 0) + (if inc v 3 = j0 then 1 else 0) =
      (if v = w then 1 else 0) + (if v = w' then 1 else 0) := by
  by_cases hvw : v = w
  · subst hvw
    have e : ∀ s, s < 4 → (inc v s = j0 ↔ s = i) := fun s hs =>
      ⟨fun h => by rcases hu v s hv hs h with h | h <;> omega, fun h => h ▸ hii⟩
    simp only [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), if_pos rfl, if_neg hne]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  · by_cases hvw' : v = w'
    · subst hvw'
      have e : ∀ s, s < 4 → (inc v s = j0 ↔ s = i') := fun s hs =>
        ⟨fun h => by rcases hu v s hv hs h with h | h <;> omega, fun h => h ▸ hii'⟩
      simp only [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), if_pos rfl, if_neg hvw]
      rcases (by omega : i' = 0 ∨ i' = 1 ∨ i' = 2 ∨ i' = 3) with rfl | rfl | rfl | rfl <;> rfl
    · have e : ∀ s, s < 4 → ¬ inc v s = j0 := fun s hs h => by
        rcases hu v s hv hs h with h | h <;> omega
      rw [if_neg (e 0 (by omega)), if_neg (e 1 (by omega)), if_neg (e 2 (by omega)),
        if_neg (e 3 (by omega)), if_neg hvw, if_neg hvw']

theorem count (nb j0 w w' i i' : ℕ) (inc : ℕ → ℕ → ℕ)
    (hw : w < nb) (hw' : w' < nb) (hne : w ≠ w') (hi : i < 4) (hi' : i' < 4)
    (hii : inc w i = j0) (hii' : inc w' i' = j0)
    (hu : ∀ v k : ℕ, v < nb → k < 4 → inc v k = j0 → (v = w ∧ k = i) ∨ (v = w' ∧ k = i'))
    (v : ℕ) (hv : v < nb) (k k' : ℕ) (hk : k < 2) (hk' : k' < 2) (hkk : k ≠ k') :
    (if inc v (2 * k) = j0 then 1 else 0) + (if inc v (2 * k + 1) = j0 then 1 else 0) +
      (if inc v (2 * k') = j0 then 1 else 0) + (if inc v (2 * k' + 1) = j0 then 1 else 0) =
      (if v = w then 1 else 0) + (if v = w' then 1 else 0) := by
  have h := count0 nb j0 w w' i i' inc hw hw' hne hi hi' hii hii' hu v hv
  rcases (by omega : (k = 0 ∧ k' = 1) ∨ (k = 1 ∧ k' = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show 2 * 0 = 0 from rfl, show 2 * 0 + 1 = 1 from rfl, show 2 * 1 = 2 from rfl,
      show 2 * 1 + 1 = 3 from rfl]
    omega
  · rw [show 2 * 0 = 0 from rfl, show 2 * 0 + 1 = 1 from rfl, show 2 * 1 = 2 from rfl,
      show 2 * 1 + 1 = 3 from rfl]
    omega

/-- literal-literal clause under the flip -/
theorem litlit (x y X Y j0 : ℕ) (hX : X / 2 = x / 2) (hY : Y / 2 = y / 2)
    (h1 : (X % 2 + x % 2 + (if x / 2 = j0 then 1 else 0)) % 2 = 0)
    (h2 : (Y % 2 + y % 2 + (if y / 2 = j0 then 1 else 0)) % 2 = 0) :
    (x / 2 = y / 2 ∧ x ≠ y) ↔ (x / 2 = y / 2 ∧ X ≠ Y) := by
  split_ifs at h1 h2 <;> omega

/-- literal-extra clause under the flip -/
theorem litext (J j0 p0 p1 xb xb' a a' b b' : ℕ) (hxb : xb < 2) (hxb' : xb' < 2) (ha : a < 2)
    (ha' : a' < 2) (hb : b < 2) (hb' : b' < 2)
    (h1 : (xb' + xb + (if J = j0 then 1 else 0)) % 2 = 0)
    (h2 : (a' + a + (if p0 = j0 then 1 else 0)) % 2 = 0)
    (h3 : (b' + b + (if p1 = j0 then 1 else 0)) % 2 = 0) :
    ((p0 = J ∧ xb = a) ∨ (p1 = J ∧ xb = b)) ↔ ((p0 = J ∧ xb' = a') ∨ (p1 = J ∧ xb' = b')) := by
  split_ifs at h1 h2 h3 <;> omega

end L25392Aux

theorem support25392 :
    ∀ (nb ne j0 w w' i i' : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ),
      (∀ v i : ℕ, v < nb → i < 4 → inc v i < ne) →
      j0 < ne → w < nb → w' < nb → w ≠ w' → i < 4 → i' < 4 → inc w i = j0 → inc w' i' = j0 →
      (∀ v k : ℕ, v < nb → k < 4 → inc v k = j0 → (v = w ∧ k = i) ∨ (v = w' ∧ k = i')) →
      let L := 2 * ne
      let A : (ℕ → ℕ) → ℕ → ℕ → Prop := fun c x y =>
        (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
        (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
        (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
        (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
          (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
           ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))
      let tog : ℕ → ℕ → ℕ := fun p e => if e / p % 2 = 0 then e + p else e - p
      let fl : ℕ → ℕ := fun x =>
        if x < L then (if x / 2 = j0 then (if x % 2 = 0 then x + 1 else x - 1) else x)
        else L + (if inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = j0 then tog 1 (if inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = j0 then tog 2 (x - L) else x - L) else (if inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = j0 then tog 2 (x - L) else x - L))
      ∀ x y : ℕ, x < L + 8 * nb → y < L + 8 * nb →
        (A (fun v => c v + (if v = w then 1 else 0)) x y ↔ A (fun v => c v + (if v = w' then 1 else 0)) (fl x) (fl y)) := by
  intro nb ne j0 w w' i i' inc c _hinc _hj0 hw hw' hne hi hi' hii hii' hu L A tog fl x y hx hy
  have hlit : ∀ z, z < L → fl z < L ∧ fl z / 2 = z / 2 ∧
      (fl z % 2 + z % 2 + (if z / 2 = j0 then 1 else 0)) % 2 = 0 := by
    intro z hz
    simp only [fl]
    rw [if_pos hz]
    split_ifs <;> omega
  have hext : ∀ z, L ≤ z → L ≤ fl z ∧ (fl z - L) / 8 = (z - L) / 8 ∧
      (fl z - L) / 4 % 2 = (z - L) / 4 % 2 ∧
      ((fl z - L) / 2 % 2 + (z - L) / 2 % 2 +
        (if inc ((z - L) / 8) (2 * ((z - L) / 4 % 2)) = j0 then 1 else 0)) % 2 = 0 ∧
      ((fl z - L) % 2 + (z - L) % 2 +
        (if inc ((z - L) / 8) (2 * ((z - L) / 4 % 2) + 1) = j0 then 1 else 0)) % 2 = 0 := by
    intro z hz
    have hfz : fl z = L + L25392Aux.G (inc ((z - L) / 8) (2 * ((z - L) / 4 % 2)) = j0)
        (inc ((z - L) / 8) (2 * ((z - L) / 4 % 2) + 1) = j0) (z - L) := by
      simp only [fl]
      rw [if_neg (by omega)]
      rfl
    have hg := L25392Aux.gfacts (inc ((z - L) / 8) (2 * ((z - L) / 4 % 2)) = j0)
        (inc ((z - L) / 8) (2 * ((z - L) / 4 % 2) + 1) = j0) (z - L)
    rw [hfz, Nat.add_sub_cancel_left]
    exact ⟨Nat.le_add_right _ _, hg⟩
  have cnt := L25392Aux.count nb j0 w w' i i' inc hw hw' hne hi hi' hii hii' hu
  simp only [A]
  by_cases hxL : x < L <;> by_cases hyL : y < L
  · obtain ⟨a1, a2, a3⟩ := hlit x hxL
    obtain ⟨b1, b2, b3⟩ := hlit y hyL
    have n1 : ¬ L ≤ x := by omega
    have n2 : ¬ L ≤ y := by omega
    have n3 : ¬ L ≤ fl x := by omega
    have n4 : ¬ L ≤ fl y := by omega
    simp only [hxL, hyL, a1, b1, n1, n2, n3, n4, true_and, false_and, and_false, or_false, a2, b2]
    exact L25392Aux.litlit x y (fl x) (fl y) j0 a2 b2 a3 b3
  · obtain ⟨a1, a2, a3⟩ := hlit x hxL
    obtain ⟨b1, b2, b3, b4, b5⟩ := hext y (by omega)
    have n1 : ¬ L ≤ x := by omega
    have n2 : ¬ fl y < L := by omega
    have n3 : ¬ L ≤ fl x := by omega
    simp only [hxL, hyL, a1, b1, n1, n2, n3, true_and, false_and, and_false, or_false, false_or,
      a2, b2, b3, Nat.le_of_not_lt hyL]
    rw [L25392Aux.litext (x / 2) j0 _ _ (x % 2) (fl x % 2) _ _ _ _ (Nat.mod_lt _ (by omega))
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) a3 b4 b5]
  · obtain ⟨a1, a2, a3, a4, a5⟩ := hext x (by omega)
    obtain ⟨b1, b2, b3⟩ := hlit y hyL
    have n1 : ¬ L ≤ y := by omega
    have n2 : ¬ fl x < L := by omega
    have n3 : ¬ L ≤ fl y := by omega
    simp only [hxL, hyL, a1, b1, n1, n2, n3, true_and, false_and, and_false, or_false, false_or,
      a2, a3, b2, Nat.le_of_not_lt hxL]
    rw [L25392Aux.litext (y / 2) j0 _ _ (y % 2) (fl y % 2) _ _ _ _ (Nat.mod_lt _ (by omega))
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) b3 a4 a5]
  · obtain ⟨a1, a2, a3, a4, a5⟩ := hext x (by omega)
    obtain ⟨b1, b2, b3, b4, b5⟩ := hext y (by omega)
    have n2 : ¬ fl x < L := by omega
    have n3 : ¬ fl y < L := by omega
    simp only [hxL, hyL, a1, b1, n2, n3, true_and, false_and, and_false, or_false, false_or,
      a2, a3, b2, b3, Nat.le_of_not_lt hxL, Nat.le_of_not_lt hyL]
    have hkx2 : (x - L) / 4 % 2 < 2 := Nat.mod_lt _ (by omega)
    have hky2 : (y - L) / 4 % 2 < 2 := Nat.mod_lt _ (by omega)
    have t1 : (x - L) / 2 % 2 < 2 := Nat.mod_lt _ (by omega)
    have t2 : (x - L) % 2 < 2 := Nat.mod_lt _ (by omega)
    have t3 : (y - L) / 2 % 2 < 2 := Nat.mod_lt _ (by omega)
    have t4 : (y - L) % 2 < 2 := Nat.mod_lt _ (by omega)
    have t5 : (fl x - L) / 2 % 2 < 2 := Nat.mod_lt _ (by omega)
    have t6 : (fl x - L) % 2 < 2 := Nat.mod_lt _ (by omega)
    have t7 : (fl y - L) / 2 % 2 < 2 := Nat.mod_lt _ (by omega)
    have t8 : (fl y - L) % 2 < 2 := Nat.mod_lt _ (by omega)
    clear a1 b1 n2 n3 hx hy hlit hext
    generalize (x - L) / 8 = v at *
    generalize (y - L) / 8 = vy at *
    generalize (x - L) / 4 % 2 = kx at *
    generalize (y - L) / 4 % 2 = ky at *
    generalize (x - L) / 2 % 2 = ax at *
    generalize (x - L) % 2 = bx at *
    generalize (y - L) / 2 % 2 = ay at *
    generalize (y - L) % 2 = by' at *
    generalize (fl x - L) / 2 % 2 = ax' at *
    generalize (fl x - L) % 2 = bx' at *
    generalize (fl y - L) / 2 % 2 = ay' at *
    generalize (fl y - L) % 2 = by'' at *
    by_cases hvv : v = vy
    · subst hvv
      by_cases hkk : kx = ky
      · subst hkk
        omega
      · by_cases hvn : v < nb
        · have h4 := cnt v hvn kx ky (by omega) (by omega) hkk
          omega
        · omega
    · omega


namespace L25393Aux

/-- the colour forced on extra (0,b) of a half, from literal colours p q of the first slot and
the colour B of literal b of the second slot (colours as numbers below 3) -/
def h0 (p q B : ℕ) : ℕ := if B = q then 3 - p - q else q
/-- the colour forced on extra (1,b) -/
def h1 (p q B : ℕ) : ℕ := if B = p then 3 - p - q else p
/-- the per-edge bit: literal 1 is literal 0 plus one, mod 3 -/
def f (p q : ℕ) : ℕ := if q = (p + 1) % 3 then 1 else 0

def all3 (P : ℕ → Bool) : Bool := [0, 1, 2].all P

theorem all3_spec {P : ℕ → Bool} (h : all3 P = true) (x : ℕ) (hx : x < 3) : P x = true :=
  List.all_eq_true.1 h x (by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;> simp)

def all2 (P : ℕ → Bool) : Bool := [0, 1].all P

theorem all2_spec {P : ℕ → Bool} (h : all2 P = true) (x : ℕ) (hx : x < 2) : P x = true :=
  List.all_eq_true.1 h x (by rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> simp)

def halfchk : Bool := all3 fun p => all3 fun q => all3 fun B => all3 fun e0 => all3 fun e1 =>
  (p == q || e0 == p || e0 == B || e1 == q || e1 == B || e0 == e1 ||
    (e0 == h0 p q B && e1 == h1 p q B))

theorem halfchk_true : halfchk = true := by decide +kernel

theorem half (p q B e0 e1 : ℕ) (hp : p < 3) (hq : q < 3) (hB : B < 3) (he0 : e0 < 3) (he1 : e1 < 3)
    (hpq : p ≠ q) (a1 : e0 ≠ p) (a2 : e0 ≠ B) (a3 : e1 ≠ q) (a4 : e1 ≠ B) (a5 : e0 ≠ e1) :
    e0 = h0 p q B ∧ e1 = h1 p q B := by
  have h := all3_spec (all3_spec (all3_spec (all3_spec (all3_spec halfchk_true p hp) q hq) B hB)
    e0 he0) e1 he1
  simpa [hpq, a1, a2, a3, a4, a5] using h

def E (pA qA pB qB : ℕ) (a b : ℕ) : ℕ :=
  (if a = 0 then h0 else h1) pA qA (if b = 0 then pB else qB)

theorem or_spec {a b : ℕ} {R : Bool} (h : (a == b || R) = true) (hne : a ≠ b) : R = true := by
  simpa [hne] using h

theorem all2_spec_inv {P : ℕ → Bool} (h : ∀ x, x < 2 → P x = true) : all2 P = true := by
  unfold all2
  simp [h 0 (by decide), h 1 (by decide)]

def cross (pA qA pB qB pC qC pD qD : ℕ) (c : ℕ) : Bool :=
  all2 fun a => all2 fun b => all2 fun a' => all2 fun b' =>
      ((a + b + a' + b' + c) % 2 == 0 || E pA qA pB qB a b != E pC qC pD qD a' b')

def chk : Bool :=
  all2 fun c => all3 fun pA => all3 fun qA => (pA == qA || all3 fun pB => all3 fun qB =>
    (pB == qB || all3 fun pC => all3 fun qC => (pC == qC || all3 fun pD => all3 fun qD =>
      (pD == qD || (!cross pA qA pB qB pC qC pD qD c ||
        (f pA qA + f pB qB + f pC qC + f pD qD) % 2 == c)))))

theorem chk_true : chk = true := by decide +kernel

theorem block (c : ℕ) (hc : c < 2) (pA qA pB qB pC qC pD qD : ℕ)
    (hpA : pA < 3) (hqA : qA < 3) (hpB : pB < 3) (hqB : qB < 3)
    (hpC : pC < 3) (hqC : qC < 3) (hpD : pD < 3) (hqD : qD < 3)
    (hA : pA ≠ qA) (hB : pB ≠ qB) (hC : pC ≠ qC) (hD : pD ≠ qD)
    (H : ∀ a b a' b' : ℕ, a < 2 → b < 2 → a' < 2 → b' < 2 → (a + b + a' + b' + c) % 2 = 1 →
      E pA qA pB qB a b ≠ E pC qC pD qD a' b') :
    (f pA qA + f pB qB + f pC qC + f pD qD) % 2 = c := by
  have h := all2_spec chk_true c hc
  have h1 := or_spec (all3_spec (all3_spec h pA hpA) qA hqA) hA
  have h2 := or_spec (all3_spec (all3_spec h1 pB hpB) qB hqB) hB
  have h3 := or_spec (all3_spec (all3_spec h2 pC hpC) qC hqC) hC
  have h4 := or_spec (all3_spec (all3_spec h3 pD hpD) qD hqD) hD
  have hx : cross pA qA pB qB pC qC pD qD c = true := by
    unfold cross
    refine all2_spec_inv fun a ha => all2_spec_inv fun b hb => all2_spec_inv fun a' ha' =>
      all2_spec_inv fun b' hb' => ?_
    by_cases hp : (a + b + a' + b' + c) % 2 = 1
    · have := H a b a' b' ha hb ha' hb' hp
      simp [this]
    · have hp0 : (a + b + a' + b' + c) % 2 = 0 := by omega
      simp [hp0]
  rw [hx] at h4
  simpa using h4

def Adj (nb ne : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ) (x y : ℕ) : Prop :=
    let L := 2 * ne
    (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
    (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
    (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
    (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
      (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
       ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))

section
variable {nb ne : ℕ} {inc : ℕ → ℕ → ℕ} {c : ℕ → ℕ} {col : ℕ → Fin 3}
  (hinc : ∀ v i : ℕ, v < nb → i < 4 → inc v i < ne)
  (hcol : ∀ x y : ℕ, x < 2 * ne + 8 * nb → y < 2 * ne + 8 * nb → Adj nb ne inc c x y → col x ≠ col y)
include hcol

theorem lit_ne (j : ℕ) (hj : j < ne) : col (2 * j + 0) ≠ col (2 * j + 1) := by
  apply hcol _ _ (by omega) (by omega)
  dsimp only [Adj]
  left
  refine ⟨by omega, by omega, by omega, by omega⟩

include hinc

theorem ext_lit0 (v k a b : ℕ) (hv : v < nb) (hk : k < 2) (ha : a < 2) (hb : b < 2) :
    col (2 * ne + (8 * v + 4 * k + 2 * a + b)) ≠ col (2 * inc v (2 * k) + a) := by
  have hi := hinc v (2 * k) hv (by omega)
  apply hcol _ _ (by omega) (by omega)
  dsimp only [Adj]
  right; right; left
  have e : 2 * ne + (8 * v + 4 * k + 2 * a + b) - 2 * ne = 8 * v + 4 * k + 2 * a + b := by omega
  have e1 : (8 * v + 4 * k + 2 * a + b) / 8 = v := by omega
  have e2 : (8 * v + 4 * k + 2 * a + b) / 4 % 2 = k := by omega
  have e3 : (8 * v + 4 * k + 2 * a + b) / 2 % 2 = a := by omega
  have e5 : (2 * inc v (2 * k) + a) / 2 = inc v (2 * k) := by omega
  have e6 : (2 * inc v (2 * k) + a) % 2 = a := by omega
  rw [e, e1, e2, e3, e5, e6]
  exact ⟨by omega, by omega, hv, Or.inl ⟨rfl, rfl⟩⟩

theorem ext_lit1 (v k a b : ℕ) (hv : v < nb) (hk : k < 2) (ha : a < 2) (hb : b < 2) :
    col (2 * ne + (8 * v + 4 * k + 2 * a + b)) ≠ col (2 * inc v (2 * k + 1) + b) := by
  have hi := hinc v (2 * k + 1) hv (by omega)
  apply hcol _ _ (by omega) (by omega)
  dsimp only [Adj]
  right; right; left
  have e : 2 * ne + (8 * v + 4 * k + 2 * a + b) - 2 * ne = 8 * v + 4 * k + 2 * a + b := by omega
  have e1 : (8 * v + 4 * k + 2 * a + b) / 8 = v := by omega
  have e2 : (8 * v + 4 * k + 2 * a + b) / 4 % 2 = k := by omega
  have e4 : (8 * v + 4 * k + 2 * a + b) % 2 = b := by omega
  have e5 : (2 * inc v (2 * k + 1) + b) / 2 = inc v (2 * k + 1) := by omega
  have e6 : (2 * inc v (2 * k + 1) + b) % 2 = b := by omega
  rw [e, e1, e2, e4, e5, e6]
  exact ⟨by omega, by omega, hv, Or.inr ⟨rfl, rfl⟩⟩

theorem ext_ext (v k a b k' a' b' : ℕ) (hv : v < nb) (hk : k < 2) (ha : a < 2) (hb : b < 2)
    (hk' : k' < 2) (ha' : a' < 2) (hb' : b' < 2)
    (hadj : (k = k' ∧ b = b' ∧ a ≠ a') ∨ (k ≠ k' ∧ (a + b + a' + b' + c v) % 2 = 1)) :
    col (2 * ne + (8 * v + 4 * k + 2 * a + b)) ≠ col (2 * ne + (8 * v + 4 * k' + 2 * a' + b')) := by
  apply hcol _ _ (by omega) (by omega)
  dsimp only [Adj]
  right; right; right
  have e : 2 * ne + (8 * v + 4 * k + 2 * a + b) - 2 * ne = 8 * v + 4 * k + 2 * a + b := by omega
  have e1 : (8 * v + 4 * k + 2 * a + b) / 8 = v := by omega
  have e2 : (8 * v + 4 * k + 2 * a + b) / 4 % 2 = k := by omega
  have e3 : (8 * v + 4 * k + 2 * a + b) / 2 % 2 = a := by omega
  have e4 : (8 * v + 4 * k + 2 * a + b) % 2 = b := by omega
  have e' : 2 * ne + (8 * v + 4 * k' + 2 * a' + b') - 2 * ne = 8 * v + 4 * k' + 2 * a' + b' := by
    omega
  have e1' : (8 * v + 4 * k' + 2 * a' + b') / 8 = v := by omega
  have e2' : (8 * v + 4 * k' + 2 * a' + b') / 4 % 2 = k' := by omega
  have e3' : (8 * v + 4 * k' + 2 * a' + b') / 2 % 2 = a' := by omega
  have e4' : (8 * v + 4 * k' + 2 * a' + b') % 2 = b' := by omega
  rw [e, e1, e2, e3, e4, e', e1', e2', e3', e4']
  exact ⟨by omega, by omega, rfl, hv, hadj⟩

theorem blockv (v : ℕ) (hv : v < nb) :
    (f (col (2 * inc v 0 + 0)).val (col (2 * inc v 0 + 1)).val +
      f (col (2 * inc v 1 + 0)).val (col (2 * inc v 1 + 1)).val +
      f (col (2 * inc v 2 + 0)).val (col (2 * inc v 2 + 1)).val +
      f (col (2 * inc v 3 + 0)).val (col (2 * inc v 3 + 1)).val) % 2 = c v % 2 := by
  have vne : ∀ x y : ℕ, col x ≠ col y → (col x).val ≠ (col y).val := fun x y h e => h (Fin.ext e)
  -- the forced extras
  have hG : ∀ k b : ℕ, k < 2 → b < 2 →
      (col (2 * ne + (8 * v + 4 * k + 2 * 0 + b))).val =
        h0 (col (2 * inc v (2 * k) + 0)).val (col (2 * inc v (2 * k) + 1)).val
          (col (2 * inc v (2 * k + 1) + b)).val ∧
      (col (2 * ne + (8 * v + 4 * k + 2 * 1 + b))).val =
        h1 (col (2 * inc v (2 * k) + 0)).val (col (2 * inc v (2 * k) + 1)).val
          (col (2 * inc v (2 * k + 1) + b)).val :=
    fun k b hk hb => half _ _ _ _ _ (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _)
      (vne _ _ (lit_ne hcol _ (hinc v (2 * k) hv (by omega))))
      (vne _ _ (ext_lit0 hinc hcol v k 0 b hv hk (by omega) hb))
      (vne _ _ (ext_lit1 hinc hcol v k 0 b hv hk (by omega) hb))
      (vne _ _ (ext_lit0 hinc hcol v k 1 b hv hk (by omega) hb))
      (vne _ _ (ext_lit1 hinc hcol v k 1 b hv hk (by omega) hb))
      (vne _ _ (ext_ext hinc hcol v k 0 b k 1 b hv hk (by omega) hb hk (by omega) hb
        (Or.inl ⟨rfl, rfl, by omega⟩)))
  have GE : ∀ k a b : ℕ, k < 2 → a < 2 → b < 2 →
      (col (2 * ne + (8 * v + 4 * k + 2 * a + b))).val =
        E (col (2 * inc v (2 * k) + 0)).val (col (2 * inc v (2 * k) + 1)).val
          (col (2 * inc v (2 * k + 1) + 0)).val (col (2 * inc v (2 * k + 1) + 1)).val a b := by
    intro k a b hk ha hb
    obtain ⟨u0, u1⟩ := hG k 0 hk (by omega)
    obtain ⟨w0, w1⟩ := hG k 1 hk (by omega)
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · rw [u0]; simp [E]
    · rw [w0]; simp [E]
    · rw [u1]; simp [E]
    · rw [w1]; simp [E]
  have hc := Nat.mod_lt (c v) (by decide : 2 > 0)
  exact block (c v % 2) hc _ _ _ _ _ _ _ _
    (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _)
    (vne _ _ (lit_ne hcol _ (hinc v 0 hv (by omega)))) (vne _ _ (lit_ne hcol _ (hinc v 1 hv (by omega))))
    (vne _ _ (lit_ne hcol _ (hinc v 2 hv (by omega)))) (vne _ _ (lit_ne hcol _ (hinc v 3 hv (by omega))))
    (fun a b a' b' ha hb ha' hb' hp => by
      have hne := vne _ _ (ext_ext hinc hcol v 0 a b 1 a' b' hv (by omega) ha hb (by omega) ha' hb'
        (Or.inr ⟨by omega, by omega⟩))
      rw [GE 0 a b (by omega) ha hb, GE 1 a' b' (by omega) ha' hb'] at hne
      exact hne)

end


theorem necessary (nb ne : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ) (col : ℕ → Fin 3)
    (hinc : ∀ v i : ℕ, v < nb → i < 4 → inc v i < ne)
    (hcard : ∀ j : ℕ, j < ne → ((Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j)).card = 2)
    (hcol : ∀ x y : ℕ, x < 2 * ne + 8 * nb → y < 2 * ne + 8 * nb → Adj nb ne inc c x y → col x ≠ col y)
    (K : Finset ℕ) (hK : K ⊆ Finset.range nb)
    (closed : ∀ a ∈ K, ∀ b, b < nb → (∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc a i = inc b i') → b ∈ K) :
    ((K).filter (fun v => c v % 2 = 1)).card % 2 = 0 := by
  classical
  set F : ℕ → ℕ := fun j => f (col (2 * j + 0)).val (col (2 * j + 1)).val with hF
  have hb : ∀ v ∈ K, (∑ i ∈ Finset.range 4, F (inc v i)) % 2 = c v % 2 := by
    intro v hv
    have := blockv hinc hcol v (Finset.mem_range.1 (hK hv))
    simpa [Finset.sum_range_succ, hF] using this
  have h1 : ((K).filter (fun v => c v % 2 = 1)).card =
      ∑ v ∈ K, c v % 2 := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro v _
    rcases Nat.mod_two_eq_zero_or_one (c v) with h | h <;> simp [h]
  have h2 : (∑ v ∈ K, c v % 2) % 2 =
      (∑ v ∈ K, ∑ i ∈ Finset.range 4, F (inc v i)) % 2 := by
    rw [Finset.sum_congr rfl (fun v hv => (hb v hv).symm), ← Finset.sum_nat_mod]
  have h3 : ∑ v ∈ K, ∑ i ∈ Finset.range 4, F (inc v i) =
      ∑ j ∈ Finset.range ne, 2 * (if ∃ v ∈ K, ∃ i < 4, inc v i = j then F j else 0) := by
    rw [← Finset.sum_product (K) (Finset.range 4) (fun p => F (inc p.1 p.2))]
    rw [← Finset.sum_fiberwise_of_maps_to (s := K ×ˢ Finset.range 4)
      (t := Finset.range ne) (g := fun p => inc p.1 p.2)]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_const_nat (m := F j)]
      · by_cases h : ∃ v ∈ K, ∃ i < 4, inc v i = j
        · rw [if_pos h, ← hcard j (Finset.mem_range.1 hj)]
          congr 2
          ext ⟨v,i⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          obtain ⟨w,hw,k,hk,he⟩ := h
          exact ⟨fun z => ⟨⟨Finset.mem_range.1 (hK z.1.1), z.1.2⟩, z.2⟩,
            fun z => ⟨⟨closed w hw v z.1.1 ⟨k,hk,i,z.1.2,he.trans z.2.symm⟩,z.1.2⟩,z.2⟩⟩
        · rw [if_neg h]
          have he : ((K ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j)) = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.2
            rintro ⟨v,i⟩ hp
            obtain ⟨hp,hj⟩ := Finset.mem_filter.1 hp
            obtain ⟨hv,hi⟩ := Finset.mem_product.1 hp
            exact h ⟨v,hv,i,Finset.mem_range.1 hi,hj⟩
          simp [he]
      · intro p hp
        rw [(Finset.mem_filter.1 hp).2]
    · intro p hp
      rw [Finset.mem_product, Finset.mem_range] at hp
      exact Finset.mem_range.2 (hinc _ _ (Finset.mem_range.1 (hK hp.1)) hp.2)
  rw [h1, h2, h3, ← Finset.mul_sum]
  omega


end L25393Aux

namespace L25416Aux

set_option maxHeartbeats 100000 in
/-- the graph of charge c has a proper three-colouring on its vertices -/
def Col (nb ne : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ) : Prop :=
  ∃ col : ℕ → Fin 3, ∀ x y : ℕ, x < 2 * ne + 8 * nb → y < 2 * ne + 8 * nb →
    L25393Aux.Adj nb ne inc c x y → col x ≠ col y

set_option maxHeartbeats 100000 in
/-- add one unit of charge at w -/
def bump (c : ℕ → ℕ) (w : ℕ) : ℕ → ℕ := fun v => c v + (if v = w then 1 else 0)

set_option maxHeartbeats 100000 in
/-- colourability depends only on the charges mod 2 -/
theorem col_mod (nb ne : ℕ) (inc : ℕ → ℕ → ℕ) (d d' : ℕ → ℕ)
    (hd : ∀ v, v < nb → d v % 2 = d' v % 2) (h : Col nb ne inc d) : Col nb ne inc d' := by
  obtain ⟨col, hcol⟩ := h
  refine ⟨col, fun x y hx hy hA => hcol x y hx hy ?_⟩
  dsimp only [L25393Aux.Adj] at hA ⊢
  rcases hA with h | h | h | ⟨h1, h2, h3, h4, h5 | ⟨h6, h7⟩⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, Or.inl h5⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, Or.inr ⟨h6, ?_⟩⟩))
    rw [Nat.add_mod, hd _ h4, ← Nat.add_mod]
    exact h7

set_option maxHeartbeats 100000 in
/-- the flip of edge j0 -/
def fl (ne j0 : ℕ) (inc : ℕ → ℕ → ℕ) : ℕ → ℕ := fun x =>
  if x < 2 * ne then (if x / 2 = j0 then (if x % 2 = 0 then x + 1 else x - 1) else x)
  else 2 * ne + L25392Aux.G (inc ((x - 2 * ne) / 8) (2 * ((x - 2 * ne) / 4 % 2)) = j0)
    (inc ((x - 2 * ne) / 8) (2 * ((x - 2 * ne) / 4 % 2) + 1) = j0) (x - 2 * ne)

set_option maxHeartbeats 100000 in
theorem fl_lt (nb ne j0 : ℕ) (inc : ℕ → ℕ → ℕ) (x : ℕ) (hx : x < 2 * ne + 8 * nb) :
    fl ne j0 inc x < 2 * ne + 8 * nb := by
  unfold fl
  by_cases h : x < 2 * ne
  · rw [if_pos h]; split_ifs <;> omega
  · rw [if_neg h]
    have := (L25392Aux.gfacts (inc ((x - 2 * ne) / 8) (2 * ((x - 2 * ne) / 4 % 2)) = j0)
      (inc ((x - 2 * ne) / 8) (2 * ((x - 2 * ne) / 4 % 2) + 1) = j0) (x - 2 * ne)).1
    omega

set_option maxHeartbeats 100000 in
theorem flip_adj (nb ne j0 w w' i i' : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ)
    (hinc : ∀ v i : ℕ, v < nb → i < 4 → inc v i < ne)
    (hj0 : j0 < ne) (hw : w < nb) (hw' : w' < nb) (hne : w ≠ w') (hi : i < 4) (hi' : i' < 4)
    (hii : inc w i = j0) (hii' : inc w' i' = j0)
    (hu : ∀ v k : ℕ, v < nb → k < 4 → inc v k = j0 → (v = w ∧ k = i) ∨ (v = w' ∧ k = i'))
    (x y : ℕ) (hx : x < 2 * ne + 8 * nb) (hy : y < 2 * ne + 8 * nb) :
    L25393Aux.Adj nb ne inc (bump c w) x y ↔
      L25393Aux.Adj nb ne inc (bump c w') (fl ne j0 inc x) (fl ne j0 inc y) := by
  have H := support25392 nb ne j0 w w' i i' inc c hinc hj0 hw hw' hne hi hi' hii hii' hu
  dsimp only at H
  have H2 := H x y hx hy
  unfold L25393Aux.Adj bump fl L25392Aux.G L25392Aux.T
  dsimp only
  exact H2

set_option maxHeartbeats 100000 in
/-- one step: colourability of c + [w'] gives colourability of c + [w] -/
theorem step (nb ne j0 w w' i i' : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ)
    (hinc : ∀ v i : ℕ, v < nb → i < 4 → inc v i < ne)
    (hj0 : j0 < ne) (hw : w < nb) (hw' : w' < nb) (hne : w ≠ w') (hi : i < 4) (hi' : i' < 4)
    (hii : inc w i = j0) (hii' : inc w' i' = j0)
    (hu : ∀ v k : ℕ, v < nb → k < 4 → inc v k = j0 → (v = w ∧ k = i) ∨ (v = w' ∧ k = i'))
    (h : Col nb ne inc (bump c w')) : Col nb ne inc (bump c w) := by
  obtain ⟨col, hcol⟩ := h
  refine ⟨fun x => col (fl ne j0 inc x), fun x y hx hy hA => ?_⟩
  have := (flip_adj nb ne j0 w w' i i' inc c hinc hj0 hw hw' hne hi hi' hii hii' hu x y hx hy).1 hA
  exact hcol _ _ (fl_lt nb ne j0 inc x hx) (fl_lt nb ne j0 inc y hy) this

set_option maxHeartbeats 100000 in
/-- the two slots of an edge are the only ones holding it -/
theorem uniq (nb ne : ℕ) (inc : ℕ → ℕ → ℕ)
    (hcard : ∀ j : ℕ, j < ne → ((Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j)).card = 2)
    (j0 w w' i i' : ℕ) (hj0 : j0 < ne) (hw : w < nb) (hw' : w' < nb) (hne : w ≠ w') (hi : i < 4)
    (hi' : i' < 4) (hii : inc w i = j0) (hii' : inc w' i' = j0) :
    ∀ v k : ℕ, v < nb → k < 4 → inc v k = j0 → (v = w ∧ k = i) ∨ (v = w' ∧ k = i') := by
  intro v k hv hk hvk
  obtain ⟨p, q, hpq, hs⟩ := Finset.card_eq_two.1 (hcard j0 hj0)
  have m1 : (w, i) ∈ (Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j0) := by
    simp [hw, hi, hii]
  have m2 : (w', i') ∈ (Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j0) := by
    simp [hw', hi', hii']
  have m3 : (v, k) ∈ (Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j0) := by
    simp [hv, hk, hvk]
  rw [hs, Finset.mem_insert, Finset.mem_singleton] at m1 m2 m3
  have hne2 : (w, i) ≠ (w', i') := fun h => hne (Prod.mk.inj h).1
  rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2 <;> rcases m3 with m3 | m3
  · exact absurd (m1.trans m2.symm) hne2
  · exact absurd (m1.trans m2.symm) hne2
  · left; have := m3.trans m1.symm; exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩
  · right; have := m3.trans m2.symm; exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩
  · right; have := m3.trans m2.symm; exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩
  · left; have := m3.trans m1.symm; exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩
  · exact absurd (m1.trans m2.symm) hne2
  · exact absurd (m1.trans m2.symm) hne2

set_option maxHeartbeats 100000 in
/-- across one shared edge: Col d gives Col (d + [a] + [b]) -/
theorem edge (nb ne : ℕ) (inc : ℕ → ℕ → ℕ)
    (hinc : ∀ v i : ℕ, v < nb → i < 4 → inc v i < ne)
    (hcard : ∀ j : ℕ, j < ne → ((Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j)).card = 2)
    (a b : ℕ) (hab : a < nb ∧ b < nb ∧ ∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc a i = inc b i')
    (d : ℕ → ℕ) (h : Col nb ne inc d) : Col nb ne inc (bump (bump d a) b) := by
  obtain ⟨ha, hb, i, hi, i', hi', hii⟩ := hab
  by_cases hne : a = b
  · subst hne
    refine col_mod nb ne inc d _ (fun v _ => ?_) h
    simp only [bump]
    split_ifs <;> omega
  · -- Col d = Col (bump c b) with c = bump (bump d a) b ... use step with w := a, w' := b
    have hj0 : inc a i < ne := hinc a i ha hi
    have hu := uniq nb ne inc hcard (inc a i) a b i i' hj0 ha hb hne hi hi' rfl hii.symm
    -- c := bump d b; then bump c b ≡ d, bump c a ≡ bump (bump d a) b
    have h1 : Col nb ne inc (bump (bump d b) b) :=
      col_mod nb ne inc d _ (fun v _ => by simp only [bump]; split_ifs <;> omega) h
    have h2 := step nb ne (inc a i) a b i i' inc (bump d b) hinc hj0 ha hb hne hi hi' rfl hii.symm
      hu h1
    exact col_mod nb ne inc _ _ (fun v _ => by simp only [bump]; split_ifs <;> omega) h2

set_option maxHeartbeats 100000 in
/-- along a path -/
theorem path (nb ne : ℕ) (inc : ℕ → ℕ → ℕ)
    (hinc : ∀ v i : ℕ, v < nb → i < 4 → inc v i < ne)
    (hcard : ∀ j : ℕ, j < ne → ((Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j)).card = 2)
    (u v : ℕ)
    (hp : Relation.ReflTransGen (fun a b : ℕ => a < nb ∧ b < nb ∧ ∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc a i = inc b i') u v) :
    ∀ d, Col nb ne inc d → Col nb ne inc (bump (bump d u) v) := by
  induction hp with
  | refl =>
    intro d h
    refine col_mod nb ne inc d _ (fun w _ => ?_) h
    simp only [bump]
    split_ifs <;> omega
  | tail _ hbe ih =>
    rename_i b e _
    intro d h
    have h1 := edge nb ne inc hinc hcard b e hbe _ (ih d h)
    exact col_mod nb ne inc _ _ (fun w _ => by simp only [bump]; split_ifs <;> omega) h1

set_option maxHeartbeats 100000 in
theorem back (nb ne : ℕ) (inc : ℕ → ℕ → ℕ)
    (hinc : ∀ v i : ℕ, v < nb → i < 4 → inc v i < ne)
    (hcard : ∀ j : ℕ, j < ne → ((Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j)).card = 2) :
    let R := fun a b : ℕ => a < nb ∧ b < nb ∧ ∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc a i = inc b i'
    ∀ n c, ((Finset.range nb).filter (fun v => c v % 2 = 1)).card = n →
      (∀ K : Finset ℕ, K ⊆ Finset.range nb →
        (∀ a ∈ K, ∀ b, b < nb → (∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc a i = inc b i') → b ∈ K) →
        (K.filter (fun v => c v % 2 = 1)).card % 2 = 0) →
      Col nb ne inc c := by
  classical
  intro R n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hn hev
  by_cases hemp : ((Finset.range nb).filter (fun v => c v % 2 = 1)) = ∅
  · have hc : ∀ v : ℕ, v < nb → c v % 2 = 0 := by
      intro v hv
      by_contra hcv
      have : v ∈ ((Finset.range nb).filter (fun v => c v % 2 = 1)) := by
        simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hv, by omega⟩
      rw [hemp] at this
      simp at this
    have H := support25377 nb ne inc c hc
    dsimp only at H
    obtain ⟨hlt, hcol⟩ := H
    refine ⟨fun x => ⟨_, hlt x⟩, fun x y _ _ hA he => ?_⟩
    dsimp only [L25393Aux.Adj] at hA
    exact hcol x y hA (congrArg Fin.val he)
  · set S := (Finset.range nb).filter (fun v => c v % 2 = 1) with hS
    obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.2 hemp
    have hcard1 : (S.erase u).card = n - 1 := by rw [Finset.card_erase_of_mem hu, hn]
    have hpos : 0 < n := by rw [← hn]; exact Finset.card_pos.2 ⟨u, hu⟩
    let C := (Finset.range nb).filter (fun v => Relation.ReflTransGen R u v)
    have hC : C ⊆ Finset.range nb := Finset.filter_subset _ _
    have huC : u ∈ C := Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hu).1,.refl⟩
    have hclosed : ∀ a ∈ C, ∀ b, b < nb → (∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc a i = inc b i') → b ∈ C := by
      intro a ha b hb h
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hb,
        (Finset.mem_filter.1 ha).2.tail (show R a b from ⟨Finset.mem_range.1 (hC ha),hb,h⟩)⟩
    let O := C.filter (fun v => c v % 2 = 1)
    have huO : u ∈ O := Finset.mem_filter.2 ⟨huC,(Finset.mem_filter.1 hu).2⟩
    have hpO : 0 < O.card := Finset.card_pos.2 ⟨_,huO⟩
    have heO : O.card % 2 = 0 := hev C hC hclosed
    have hex : (O.erase u).Nonempty := by
      rw [← Finset.card_pos,Finset.card_erase_of_mem huO]; omega
    obtain ⟨v,hvO⟩ := hex
    have hvu := Finset.ne_of_mem_erase hvO
    have hvC := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hvO : v ∈ O)).1
    have hpath := (Finset.mem_filter.1 hvC).2
    have hvS : v ∈ S := Finset.mem_filter.2 ⟨hC hvC,(Finset.mem_filter.1 (Finset.mem_of_mem_erase hvO : v ∈ O)).2⟩
    have hv := Finset.mem_erase.2 ⟨hvu,hvS⟩
    have huS := hu
    rw [hS, Finset.mem_filter, Finset.mem_range] at hu
    rw [hS, Finset.mem_filter, Finset.mem_range] at hvS
    have hS' : (Finset.range nb).filter (fun w => bump (bump c u) v w % 2 = 1) = (S.erase u).erase v := by
      ext w
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, Finset.mem_erase, hS,
        Finset.mem_filter, Finset.mem_range]
      unfold bump
      by_cases hwu : w = u
      · subst hwu; rw [if_pos rfl, if_neg hvu.symm]; omega
      · by_cases hwv : w = v
        · subst hwv; rw [if_pos rfl, if_neg hwu]; omega
        · rw [if_neg hwu, if_neg hwv]; tauto
    have hc2 : ((Finset.range nb).filter (fun w => bump (bump c u) v w % 2 = 1)).card = n - 2 := by
      rw [hS', Finset.card_erase_of_mem hv, hcard1]; omega
    have hcol' := ih (n - 2) (by omega) _ hc2 (by
      intro K hK hcK
      have follows : ∀ x y, Relation.ReflTransGen R x y → x ∈ K → y ∈ K := by
        intro x y h
        induction h with
        | refl => exact id
        | tail _ e ih => exact fun hx => hcK _ (ih hx) _ e.2.1 e.2.2
      have sym : Symmetric R := by
        rintro a b ⟨ha,hb,i,hi,j,hj,he⟩
        exact ⟨hb,ha,j,hj,i,hi,he.symm⟩
      letI : Std.Symm R := ⟨fun _ _ h => sym h⟩
      have huvK : u ∈ K ↔ v ∈ K := ⟨follows _ _ hpath, follows _ _ (Std.Symm.symm _ _ hpath)⟩
      have old := hev K hK hcK
      let T := K.filter (fun w => c w % 2 = 1)
      have restrict (d : ℕ → ℕ) : K.filter (fun w => d w % 2 = 1) =
          K ∩ ((Finset.range nb).filter (fun w => d w % 2 = 1)) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_inter]
        exact ⟨fun h => ⟨h.1,hK h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
      rw [restrict, hS']
      have eq : K ∩ (S.erase u).erase v = (T.erase u).erase v := by
        ext w
        simp only [T,hS,Finset.mem_inter,Finset.mem_erase,Finset.mem_filter]
        exact ⟨fun h => ⟨h.2.1,h.2.2.1,h.1,h.2.2.2.2⟩,
          fun h => ⟨h.2.2.1,h.1,h.2.1,hK h.2.2.1,h.2.2.2⟩⟩
      rw [eq]
      by_cases h : u ∈ K
      · have h1 : u ∈ T := Finset.mem_filter.2 ⟨h,hu.2⟩
        have h2 : v ∈ T.erase u := Finset.mem_erase.2 ⟨hvu, Finset.mem_filter.2 ⟨huvK.mp h,hvS.2⟩⟩
        have pos := Finset.card_pos.2 ⟨v,h2⟩
        rw [Finset.card_erase_of_mem h1] at pos
        rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1]
        change T.card % 2 = 0 at old
        omega
      · have h1 : u ∉ T := fun z => h (Finset.mem_filter.1 z).1
        have h2 : v ∉ T := fun z => h (huvK.mpr (Finset.mem_filter.1 z).1)
        simpa [Finset.erase_eq_of_notMem h1,Finset.erase_eq_of_notMem h2] using old)
    have hcol'' := path nb ne inc hinc hcard u v hpath _ hcol'
    exact col_mod nb ne inc _ _ (fun w _ => by simp only [bump]; split_ifs <;> omega) hcol''


end L25416Aux

end PEqualNP.Outside.L_lib_25429
theorem PEqualNP.Outside.L_lib_25429 : ∀ (nb ne : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ),
  (∀ v i : ℕ, v < nb → i < 4 → inc v i < ne) →
  (∀ j : ℕ, j < ne → ((Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j)).card = 2) →
  let L := 2 * ne
  let A : (ℕ → ℕ) → ℕ → ℕ → Prop := fun c x y =>
    (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
    (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
    (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
    (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
      (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
       ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))
  ((∃ col : ℕ → Fin 3, ∀ x y : ℕ, x < L + 8 * nb → y < L + 8 * nb → A c x y → col x ≠ col y) ↔
    ∀ K : Finset ℕ, K ⊆ Finset.range nb →
      (∀ a : ℕ, a ∈ K → ∀ b : ℕ, b < nb →
        (∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc a i = inc b i') → b ∈ K) →
      (K.filter (fun v => c v % 2 = 1)).card % 2 = 0) := by
  intro nb ne inc c hinc hcard
  dsimp only
  constructor
  · rintro ⟨col,hcol⟩
    exact PEqualNP.Outside.L_lib_25429.L25393Aux.necessary nb ne inc c col hinc hcard hcol
  · intro h
    exact PEqualNP.Outside.L_lib_25429.L25416Aux.back nb ne inc hinc hcard _ c rfl h
