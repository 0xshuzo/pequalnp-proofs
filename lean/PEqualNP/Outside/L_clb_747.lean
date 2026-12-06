import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators

namespace PEqualNP.Outside.L_clb_747

theorem val_congr_on_V {n D : ℕ} {op sgn : ℕ → Prop} {lit : ℕ → Fin n}
    {val : Finset (Fin n) → ℕ → Prop} {V : Finset (Fin n)}
    (hgate : ∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ D →
      (val S j ↔ ((op j ∧ val S (2 * j) ∧ val S (2 * j + 1)) ∨
        (¬ op j ∧ (val S (2 * j) ∨ val S (2 * j + 1))))))
    (hleaf : ∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) →
      (val S j ↔ (lit j ∈ S ↔ sgn j)))
    (hlitV : ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → lit j ∈ V)
    {S T : Finset (Fin n)} (hST : ∀ v ∈ V, v ∈ S ↔ v ∈ T) :
    ∀ k : ℕ, k ≤ D → ∀ j : ℕ, 2 ^ (D - k) ≤ j → j < 2 ^ (D - k + 1) →
      (val S j ↔ val T j) := by
  intro k
  induction k with
  | zero =>
    intro _ j hj1 hj2
    rw [hleaf S j hj1 hj2, hleaf T j hj1 hj2, hST (lit j) (hlitV j hj1 hj2)]
  | succ k ih =>
    intro hk j hj1 hj2
    have hpow : 2 ^ (D - k) = 2 * 2 ^ (D - (k + 1)) := by
      have : D - k = D - (k + 1) + 1 := by omega
      rw [this, pow_succ']
    have hpow1 : 2 ^ (D - k + 1) = 2 * 2 ^ (D - (k + 1) + 1) := by
      have : D - k + 1 = D - (k + 1) + 1 + 1 := by omega
      rw [this, pow_succ']
    have hpos : 1 ≤ 2 ^ (D - (k + 1)) := Nat.one_le_two_pow
    have hltD : 2 ^ (D - (k + 1) + 1) ≤ 2 ^ D :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h0 := ih (by omega) (2 * j) (by omega) (by omega)
    have h1 := ih (by omega) (2 * j + 1) (by omega) (by omega)
    rw [hgate S j (by omega) (by omega), hgate T j (by omega) (by omega), h0, h1]

theorem diff_mem_V {n l g D : ℕ} {f : Finset (Fin n) → Prop}
    {op sgn : ℕ → Prop} {lit : ℕ → Fin n}
    {val : Finset (Fin n) → ℕ → Prop} {V : Finset (Fin n)}
    (hg : 1 ≤ g)
    (hmono : ∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l + g → f s → f s')
    (hgate : ∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ D →
      (val S j ↔ ((op j ∧ val S (2 * j) ∧ val S (2 * j + 1)) ∨
        (¬ op j ∧ (val S (2 * j) ∨ val S (2 * j + 1))))))
    (hleaf : ∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) →
      (val S j ↔ (lit j ∈ S ↔ sgn j)))
    (heq : ∀ S : Finset (Fin n), l ≤ S.card → S.card ≤ l + g → (val S 1 ↔ f S))
    (hlitV : ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → lit j ∈ V)
    {x y : Finset (Fin n)} (hx : x.card = l) (hy : y.card = l + g)
    (hfx : f x) (hnfy : ¬ f y) (hxy : (x \ y).card = 1)
    {e : Fin n} (he : e ∈ x \ y) : e ∈ V := by
  by_contra hneV
  have hxy_eq : x \ y = {e} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr he)
      (by rw [hxy, Finset.card_singleton])).symm
  have hyx_pos : 0 < (y \ x).card := by
    have h1 := Finset.card_sdiff_add_card_inter x y
    have h2 := Finset.card_sdiff_add_card_inter y x
    rw [Finset.inter_comm] at h2
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hyx_pos
  have hzy : z ∈ y := (Finset.mem_sdiff.mp hz).1
  have hzx : z ∉ x := (Finset.mem_sdiff.mp hz).2
  have hex : e ∈ x := (Finset.mem_sdiff.mp he).1
  have hey : e ∉ y := (Finset.mem_sdiff.mp he).2
  let w := y.erase z
  have hwcard : w.card = l + g - 1 := by
    have hce := Finset.card_erase_add_one hzy
    change w.card + 1 = y.card at hce
    omega
  have hew : e ∉ w := fun h => hey (Finset.mem_of_mem_erase h)
  let u := insert e w
  have hucard : u.card = l + g := by
    rw [Finset.card_insert_of_notMem hew, hwcard]
    omega
  have hxu : x ⊆ u := by
    intro a ha
    by_cases hay : a ∈ y
    · have haz : a ≠ z := fun h => hzx (h ▸ ha)
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨haz, hay⟩)
    · have hae : a ∈ x \ y := Finset.mem_sdiff.mpr ⟨ha, hay⟩
      rw [hxy_eq, Finset.mem_singleton] at hae
      subst hae
      exact Finset.mem_insert_self a w
  have hfu : f u := hmono x u hxu (by omega) (by omega) hfx
  have hvu : val u 1 := (heq u (by omega) (by omega)).mpr hfu
  have huv : ∀ v ∈ V, v ∈ u ↔ v ∈ w := by
    intro v hv
    have hve : v ≠ e := fun h => hneV (h ▸ hv)
    simp [u, hve]
  have hvw : val w 1 :=
    (val_congr_on_V hgate hleaf hlitV huv D (le_refl D) 1 (by simp) (by simp)).mp hvu
  have hfw : f w := (heq w (by omega) (by omega)).mp hvw
  have hfy : f y := hmono w y (Finset.erase_subset z y) (by omega) (by omega) hfw
  exact hnfy hfy

theorem sum_pow_two_pow {α F : Type*} [CommRing F] [CharP F 2]
    (s : Finset α) (f : α → F) :
    ∀ e : ℕ, (∑ x ∈ s, f x) ^ (2 ^ e) = ∑ x ∈ s, (f x) ^ (2 ^ e) := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul, ih]
    clear ih
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t ha iht =>
      rw [Finset.sum_cons, Finset.sum_cons, add_pow_char, iht, ← pow_mul]

theorem odd_factor (k : ℕ) (hk : 1 ≤ k) :
    ∃ e r : ℕ, k = (2 * r + 1) * 2 ^ e ∧ 2 * r + 1 ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hodd : k % 2 = 1
    · exact ⟨0, k / 2, by omega, by omega⟩
    · have hpos : 1 ≤ k / 2 := by omega
      obtain ⟨e, r, heq, hle⟩ := ih (k / 2) (by omega) hpos
      refine ⟨e + 1, r, ?_, by omega⟩
      rw [pow_succ, ← mul_assoc, ← heq]
      omega

theorem odd_power_sums_inj {α F : Type*} [Field F] [CharP F 2] [DecidableEq α]
    (φ : α → F) (hinj : Function.Injective φ) (hne0 : ∀ a, φ a ≠ 0)
    (t : ℕ) {E1 E2 : Finset α} (h1 : E1.card ≤ t) (h2 : E2.card ≤ t)
    (hsum : ∀ r : ℕ, r < t → ∑ a ∈ E1, (φ a) ^ (2 * r + 1) = ∑ a ∈ E2, (φ a) ^ (2 * r + 1)) :
    E1 = E2 := by
  let D : Finset α := (E1 \ E2) ∪ (E2 \ E1)
  have hD_sum : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * t → ∑ a ∈ D, (φ a) ^ k = 0 := by
    intro k hk1 hk2
    have hD_add : ∑ a ∈ D, (φ a) ^ k = (∑ a ∈ E1, (φ a) ^ k) + (∑ a ∈ E2, (φ a) ^ k) := by
      have hd : Disjoint (E1 \ E2) (E2 \ E1) :=
        Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)
      have he1 : ∑ a ∈ E1, (φ a) ^ k = (∑ a ∈ E1 \ E2, (φ a) ^ k) + (∑ a ∈ E1 ∩ E2, (φ a) ^ k) := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter E1 E2), Finset.sdiff_union_inter]
      have he2 : ∑ a ∈ E2, (φ a) ^ k = (∑ a ∈ E2 \ E1, (φ a) ^ k) + (∑ a ∈ E1 ∩ E2, (φ a) ^ k) := by
        rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter E2 E1), Finset.sdiff_union_inter]
      rw [Finset.sum_union hd, he1, he2]
      have hcancel : ∀ u : F, u + u = 0 := CharTwo.add_self_eq_zero
      calc (∑ a ∈ E1 \ E2, φ a ^ k) + (∑ a ∈ E2 \ E1, φ a ^ k)
          = (∑ a ∈ E1 \ E2, φ a ^ k) + (∑ a ∈ E2 \ E1, φ a ^ k) +
            ((∑ a ∈ E1 ∩ E2, φ a ^ k) + (∑ a ∈ E1 ∩ E2, φ a ^ k)) := by rw [hcancel, add_zero]
        _ = _ := by ring
    rw [hD_add]
    obtain ⟨e, r, hkeq, hrle⟩ := odd_factor k hk1
    have hrt : r < t := by omega
    have hodd := hsum r hrt
    have hpow_eq : ∑ a ∈ E1, (φ a) ^ k = ∑ a ∈ E2, (φ a) ^ k := by
      simp_rw [hkeq, pow_mul, ← sum_pow_two_pow]
      rw [hodd]
    rw [hpow_eq]
    exact CharTwo.add_self_eq_zero _
  have hD_card : D.card ≤ 2 * t := by
    have hle1 : (E1 \ E2).card ≤ E1.card := Finset.card_le_card Finset.sdiff_subset
    have hle2 : (E2 \ E1).card ≤ E2.card := Finset.card_le_card Finset.sdiff_subset
    have hu : D.card ≤ (E1 \ E2).card + (E2 \ E1).card := Finset.card_union_le (E1 \ E2) (E2 \ E1)
    omega
  by_contra hne
  have hDne : D.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext a
    constructor
    · intro ha
      by_contra ha2
      have : a ∈ D := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, ha2⟩)
      rw [hemp] at this; exact Finset.notMem_empty a this
    · intro ha
      by_contra ha1
      have : a ∈ D := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, ha1⟩)
      rw [hemp] at this; exact Finset.notMem_empty a this
  obtain ⟨a0, ha0⟩ := hDne
  let P : Polynomial F := Polynomial.X * ∏ b ∈ D.erase a0, (Polynomial.X - Polynomial.C (φ b))
  have hP0 : P.coeff 0 = 0 := by
    simp [P]
  have hPdeg : P.natDegree ≤ D.card := by
    have h1 : P.natDegree ≤ (Polynomial.X : Polynomial F).natDegree +
        (∏ b ∈ D.erase a0, (Polynomial.X - Polynomial.C (φ b))).natDegree :=
      Polynomial.natDegree_mul_le
    have h2 : (∏ b ∈ D.erase a0, (Polynomial.X - Polynomial.C (φ b))).natDegree ≤ (D.erase a0).card := by
      refine (Polynomial.natDegree_prod_le (D.erase a0) (fun b => Polynomial.X - Polynomial.C (φ b))).trans ?_
      have hs : ∑ b ∈ D.erase a0, (Polynomial.X - Polynomial.C (φ b)).natDegree ≤
          ∑ _b ∈ D.erase a0, (1 : ℕ) :=
        Finset.sum_le_sum (fun b _ => by simp)
      simpa using hs
    have h3 : (D.erase a0).card + 1 = D.card := Finset.card_erase_add_one ha0
    have hX : (Polynomial.X : Polynomial F).natDegree ≤ 1 := by simp
    omega
  have hsumP : ∑ a ∈ D, P.eval (φ a) = 0 := by
    have heval : ∀ a : α, P.eval (φ a) =
        ∑ k ∈ Finset.range (D.card + 1), P.coeff k * (φ a) ^ k := by
      intro a
      rw [Polynomial.eval_eq_sum_range' (by omega : P.natDegree < D.card + 1)]
    simp_rw [heval]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← Finset.mul_sum]
    by_cases hk0 : k = 0
    · subst hk0; simp [hP0]
    · rw [hD_sum k (by omega) (by omega), mul_zero]
  have hsumP2 : ∑ a ∈ D, P.eval (φ a) = P.eval (φ a0) := by
    rw [← Finset.add_sum_erase D _ ha0]
    have hrest : ∑ a ∈ D.erase a0, P.eval (φ a) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      simp only [P, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_C]
      have hprod0 : ∏ b ∈ D.erase a0, (φ a - φ b) = 0 :=
        Finset.prod_eq_zero ha (sub_self _)
      rw [hprod0, mul_zero]
    rw [hrest, add_zero]
  have hPa0 : P.eval (φ a0) ≠ 0 := by
    simp only [P, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_C]
    apply mul_ne_zero (hne0 a0)
    rw [Finset.prod_ne_zero_iff]
    intro b hb
    have hneab : b ≠ a0 := (Finset.mem_erase.mp hb).1
    exact sub_ne_zero.mpr (fun heq => hneab (hinj heq).symm)
  exact hPa0 (hsumP2.symm.trans hsumP)

theorem nat_bits_inj (k : ℕ) {a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : ∀ j : Fin k, a.testBit j.val = b.testBit j.val) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · exact h ⟨j, hj⟩
  · have hja : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hja),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hja)]

theorem main_proof (n l g D : ℕ) (f : Finset (Fin n) → Prop) (op sgn : ℕ → Prop)
    (lit : ℕ → Fin n) (val : Finset (Fin n) → ℕ → Prop) (V : Finset (Fin n))
    (hn : 1 ≤ n) (hg : 1 ≤ g)
    (hmono : ∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l + g → f s → f s')
    (hgate : ∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ D →
      (val S j ↔ ((op j ∧ val S (2 * j) ∧ val S (2 * j + 1)) ∨
        (¬ op j ∧ (val S (2 * j) ∨ val S (2 * j + 1))))))
    (hleaf : ∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) →
      (val S j ↔ (lit j ∈ S ↔ sgn j)))
    (heq : ∀ S : Finset (Fin n), l ≤ S.card → S.card ≤ l + g → (val S 1 ↔ f S))
    (hlitV : ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → lit j ∈ V) :
    ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
      d ≤ (g + 2) * Nat.clog 2 (V.card + 1) + Nat.clog 2 V.card ∧
      (∀ t : Fin d, ∀ w : Fin d → Bool,
        (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
          τ x y t = τ x y' t) ∨
        (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
          τ x y t = τ x' y t)) ∧
      ∀ x y : Finset (Fin n), x.card = l → y.card = l + g → f x → ¬ f y → (x \ y).card = 1 →
        o (τ x y) ∈ x ∧ o (τ x y) ∉ y := by
  classical
  let defFin : Fin n := ⟨0, hn⟩
  by_cases hV0 : V.card = 0
  · refine ⟨0, fun _ _ i => Fin.elim0 i, fun _ => defFin, Nat.zero_le _,
      fun i => Fin.elim0 i, ?_⟩
    intro x y hx hy hfx hnfy hxy
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (x \ y).card)
    have heV := diff_mem_V hg hmono hgate hleaf heq hlitV hx hy hfx hnfy hxy he
    have : 0 < V.card := Finset.card_pos.mpr ⟨e, heV⟩
    omega
  · have hVpos : 1 ≤ V.card := by omega
    let m : ℕ := Nat.clog 2 (V.card + 1)
    let k : ℕ := Nat.clog 2 V.card
    let T : ℕ := g + 2
    have hm_pos : 1 ≤ m := by
      have h1 : 2 ≤ V.card + 1 := by omega
      have h2 := Nat.clog_of_two_le (by omega : 1 < 2) h1
      omega
    have hVle_pow : V.card + 1 ≤ 2 ^ m := Nat.le_pow_clog (by omega : 1 < 2) (V.card + 1)
    have hVle_k : V.card ≤ 2 ^ k := Nat.le_pow_clog (by omega : 1 < 2) V.card
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    letI : Fintype (GaloisField 2 m) := Fintype.ofFinite (GaloisField 2 m)
    have hFcard : Fintype.card (GaloisField 2 m) = 2 ^ m := by
      simpa [Nat.card_eq_fintype_card] using GaloisField.card 2 m (by omega)
    let eqF : GaloisField 2 m ≃ Fin (2 ^ m) := Fintype.equivFinOfCardEq hFcard
    let nzF : Finset (GaloisField 2 m) := Finset.univ.erase (0 : GaloisField 2 m)
    have hnzCard : nzF.card = 2 ^ m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hFcard]
    have hVle_nz : V.card ≤ nzF.card := by omega
    obtain ⟨Ssub, hSsub, hScard⟩ := Finset.exists_subset_card_eq hVle_nz
    let eqVS : {v : Fin n // v ∈ V} ≃ {z : GaloisField 2 m // z ∈ Ssub} :=
      Fintype.equivOfCardEq (by simp [hScard])
    let φ : {v : Fin n // v ∈ V} → GaloisField 2 m := fun v => (eqVS v).val
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      apply eqVS.injective
      exact Subtype.ext hab
    have hφ_ne0 : ∀ v, φ v ≠ 0 := by
      intro v
      have hm := hSsub (eqVS v).property
      exact (Finset.mem_erase.mp hm).1
    let eqV : {v : Fin n // v ∈ V} ≃ Fin V.card := Fintype.equivFinOfCardEq (by simp)
    let restr (S : Finset (Fin n)) : Finset {v : Fin n // v ∈ V} :=
      Finset.univ.filter (fun v => v.val ∈ S)
    let syn (S : Finset (Fin n)) (r : Fin T) : GaloisField 2 m :=
      ∑ v ∈ restr S, (φ v) ^ (2 * r.val + 1)
    let aliceBits (x : Finset (Fin n)) (i : Fin (T * m)) : Bool :=
      (eqF (syn x ⟨i.val / m, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm T m))⟩)).val.testBit
        (i.val % m)
    have halice_inj : ∀ x x' : Finset (Fin n),
        (∀ i : Fin (T * m), aliceBits x i = aliceBits x' i) →
        ∀ r : Fin T, syn x r = syn x' r := by
      intro x x' h r
      apply eqF.injective
      apply Fin.ext
      apply nat_bits_inj m (eqF _).isLt (eqF _).isLt
      intro j
      have hilt : r.val * m + j.val < T * m := by
        have hr1 : r.val + 1 ≤ T := r.isLt
        calc r.val * m + j.val < r.val * m + m := Nat.add_lt_add_left j.isLt _
          _ = (r.val + 1) * m := by ring
          _ ≤ T * m := Nat.mul_le_mul_right m hr1
      have hi := h ⟨r.val * m + j.val, hilt⟩
      have hdiv : (r.val * m + j.val) / m = r.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < m), Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hmod : (r.val * m + j.val) % m = j.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      simpa [aliceBits, hdiv, hmod] using hi
    let bobPick (aW : Fin (T * m) → Bool) (y : Finset (Fin n)) : ℕ :=
      if h : ∃ x0 : Finset (Fin n),
          (∀ i : Fin (T * m), aliceBits x0 i = aW i) ∧
          ((restr x0 \ restr y) ∪ (restr y \ restr x0)).card ≤ T ∧
          ∃ e : {v : Fin n // v ∈ V}, e ∈ restr x0 \ restr y
      then
        let x0 := Classical.choose h
        let e := Classical.choose (Classical.choose_spec h).2.2
        (eqV e).val
      else 0
    have hbob_eq : ∀ (x y : Finset (Fin n)) (e : {v : Fin n // v ∈ V}),
        ((restr x \ restr y) ∪ (restr y \ restr x)).card ≤ T →
        restr x \ restr y = {e} →
        bobPick (aliceBits x) y = (eqV e).val := by
      intro x y e hcard huniq
      have hex : ∃ x0 : Finset (Fin n),
          (∀ i : Fin (T * m), aliceBits x0 i = aliceBits x i) ∧
          ((restr x0 \ restr y) ∪ (restr y \ restr x0)).card ≤ T ∧
          ∃ e0 : {v : Fin n // v ∈ V}, e0 ∈ restr x0 \ restr y :=
        ⟨x, fun _ => rfl, hcard, e, by rw [huniq]; exact Finset.mem_singleton_self e⟩
      dsimp only [bobPick]
      rw [dif_pos hex]
      let x0 := Classical.choose hex
      have hx0 := Classical.choose_spec hex
      let e0 := Classical.choose hx0.2.2
      have he0 : e0 ∈ restr x0 \ restr y := Classical.choose_spec hx0.2.2
      have hsyn : ∀ r : Fin T, syn x0 r = syn x r := halice_inj x0 x hx0.1
      let E0 := (restr x0 \ restr y) ∪ (restr y \ restr x0)
      let E1 := (restr x \ restr y) ∪ (restr y \ restr x)
      have hsum_sym : ∀ (A B : Finset {v : Fin n // v ∈ V}) (r : Fin T),
          ∑ v ∈ (A \ B) ∪ (B \ A), (φ v) ^ (2 * r.val + 1) =
          (∑ v ∈ A, (φ v) ^ (2 * r.val + 1)) + (∑ v ∈ B, (φ v) ^ (2 * r.val + 1)) := by
        intro A B r
        have hd : Disjoint (A \ B) (B \ A) :=
          Finset.disjoint_left.mpr (fun z h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)
        have hA : ∑ v ∈ A, (φ v) ^ (2 * r.val + 1) =
            (∑ v ∈ A \ B, (φ v) ^ (2 * r.val + 1)) + (∑ v ∈ A ∩ B, (φ v) ^ (2 * r.val + 1)) := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
        have hB : ∑ v ∈ B, (φ v) ^ (2 * r.val + 1) =
            (∑ v ∈ B \ A, (φ v) ^ (2 * r.val + 1)) + (∑ v ∈ A ∩ B, (φ v) ^ (2 * r.val + 1)) := by
          rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter B A), Finset.sdiff_union_inter]
        rw [Finset.sum_union hd, hA, hB]
        have hc : ∀ u : GaloisField 2 m, u + u = 0 := CharTwo.add_self_eq_zero
        calc (∑ v ∈ A \ B, φ v ^ (2 * r.val + 1)) + (∑ v ∈ B \ A, φ v ^ (2 * r.val + 1))
            = (∑ v ∈ A \ B, φ v ^ (2 * r.val + 1)) + (∑ v ∈ B \ A, φ v ^ (2 * r.val + 1)) +
              ((∑ v ∈ A ∩ B, φ v ^ (2 * r.val + 1)) + (∑ v ∈ A ∩ B, φ v ^ (2 * r.val + 1))) := by
              rw [hc, add_zero]
          _ = _ := by ring
      have hEeq : E0 = E1 := by
        apply odd_power_sums_inj φ hφ_inj hφ_ne0 T hx0.2.1 hcard
        intro r hr
        rw [hsum_sym (restr x0) (restr y) ⟨r, hr⟩, hsum_sym (restr x) (restr y) ⟨r, hr⟩]
        exact congrArg (· + _) (hsyn ⟨r, hr⟩)
      have he0_in : e0 ∈ restr x \ restr y := by
        have h1 : e0 ∈ E0 := Finset.mem_union_left _ he0
        rw [hEeq] at h1
        rcases Finset.mem_union.mp h1 with hL | hR
        · exact hL
        · exact absurd (Finset.mem_sdiff.mp hR).1 (Finset.mem_sdiff.mp he0).2
      rw [huniq, Finset.mem_singleton] at he0_in
      change (eqV e0).val = (eqV e).val
      rw [he0_in]
    let d : ℕ := T * m + k
    let τ (x y : Finset (Fin n)) (i : Fin d) : Bool :=
      if h : i.val < T * m then aliceBits x ⟨i.val, h⟩
      else (bobPick (aliceBits x) y).testBit (i.val - T * m)
    let decode (w : Fin d → Bool) : ℕ :=
      ∑ j ∈ Finset.range k, if h : T * m + j < d then (if w ⟨T * m + j, h⟩ then 2 ^ j else 0) else 0
    have hdecode_eq : ∀ a : ℕ, a < 2 ^ k → ∀ w : Fin d → Bool,
        (∀ j : Fin k, w ⟨T * m + j.val, by omega⟩ = a.testBit j.val) →
        decode w = a := by
      intro a ha w hw
      have hrec : ∀ s : ℕ, s ≤ k →
          (∑ j ∈ Finset.range s,
            if h : T * m + j < d then (if w ⟨T * m + j, h⟩ then 2 ^ j else 0) else 0) =
          a % 2 ^ s := by
        intro s
        induction s with
        | zero => intro _; simp [Nat.mod_one]
        | succ s ih =>
          intro hs
          rw [Finset.sum_range_succ, ih (by omega)]
          have hlt : T * m + s < d := by omega
          rw [dif_pos hlt, hw ⟨s, hs⟩]
          have hmod : a % 2 ^ (s + 1) = a % 2 ^ s + 2 ^ s * (a / 2 ^ s % 2) := Nat.mod_pow_succ
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hbit : (a / 2 ^ s) % 2 = 0 ∨ (a / 2 ^ s) % 2 = 1 := by omega
          rcases hbit with hb | hb
          · have h1 : (a / 2 ^ s &&& 1) = 0 := by rw [Nat.and_one_is_mod]; exact hb
            simp [h1, hmod, hb]
          · have h1 : (a / 2 ^ s &&& 1) = 1 := by rw [Nat.and_one_is_mod]; exact hb
            simp [h1, hmod, hb]
      dsimp only [decode]
      rw [hrec k (le_refl k), Nat.mod_eq_of_lt ha]
    let o (w : Fin d → Bool) : Fin n :=
      if h : decode w < V.card then (eqV.symm ⟨decode w, h⟩).val else defFin
    refine ⟨d, τ, o, le_refl _, ?_, ?_⟩
    · intro i w
      by_cases hi : i.val < T * m
      · left
        intro x y y' _ _
        simp only [τ, dif_pos hi]
      · right
        intro x x' y hx hx'
        simp only [τ, dif_neg hi]
        have haeq : aliceBits x = aliceBits x' := by
          funext j
          have hjlt : (⟨j.val, by omega⟩ : Fin d) < i := by
            change j.val < i.val; omega
          have h1 := hx ⟨j.val, by omega⟩ hjlt
          have h2 := hx' ⟨j.val, by omega⟩ hjlt
          simp only [τ, dif_pos j.isLt] at h1 h2
          exact h1.trans h2.symm
        rw [haeq]
    · intro x y hx hy hfx hnfy hxy
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (x \ y).card)
      have heV := diff_mem_V hg hmono hgate hleaf heq hlitV hx hy hfx hnfy hxy he
      have hxy_eq : x \ y = {e} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr he)
          (by rw [hxy, Finset.card_singleton])).symm
      have hrestr_diff : restr x \ restr y = {⟨e, heV⟩} := by
        ext v
        simp only [restr, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hvx, hvy⟩
          have : v.val ∈ x \ y := Finset.mem_sdiff.mpr ⟨hvx, hvy⟩
          rw [hxy_eq, Finset.mem_singleton] at this
          exact Subtype.ext this
        · intro hv; rw [hv]
          exact Finset.mem_sdiff.mp he
      have hsym_card : ((restr x \ restr y) ∪ (restr y \ restr x)).card ≤ T := by
        have h1 : (restr x \ restr y).card ≤ (x \ y).card := by
          have : (restr x \ restr y).image Subtype.val ⊆ x \ y := by
            intro a ha
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
            simp only [restr, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact Finset.mem_sdiff.mpr hv
          have hinj := Finset.card_image_of_injective (restr x \ restr y) Subtype.val_injective
          rw [← hinj]
          exact Finset.card_le_card this
        have h2 : (restr y \ restr x).card ≤ (y \ x).card := by
          have : (restr y \ restr x).image Subtype.val ⊆ y \ x := by
            intro a ha
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
            simp only [restr, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact Finset.mem_sdiff.mpr hv
          have hinj := Finset.card_image_of_injective (restr y \ restr x) Subtype.val_injective
          rw [← hinj]
          exact Finset.card_le_card this
        have hyx : (y \ x).card = g + 1 := by
          have ha := Finset.card_sdiff_add_card_inter x y
          have hb := Finset.card_sdiff_add_card_inter y x
          rw [Finset.inter_comm] at hb
          omega
        have hu := Finset.card_union_le (restr x \ restr y) (restr y \ restr x)
        omega
      have hbp := hbob_eq x y ⟨e, heV⟩ hsym_card hrestr_diff
      have hdec : decode (τ x y) = (eqV ⟨e, heV⟩).val := by
        apply hdecode_eq _ (lt_of_lt_of_le (eqV ⟨e, heV⟩).isLt hVle_k)
        intro j
        have hnot : ¬ (T * m + j.val < T * m) := by omega
        simp only [τ, dif_neg hnot, Nat.add_sub_cancel_left, hbp]
      have ho : o (τ x y) = e := by
        dsimp only [o]
        rw [hdec, dif_pos (eqV ⟨e, heV⟩).isLt]
        simp
      rw [ho]
      exact Finset.mem_sdiff.mp he

end PEqualNP.Outside.L_clb_747

theorem PEqualNP.Outside.L_clb_747 : (∀ (n l g D : ℕ) (f : Finset (Fin n) → Prop) (op sgn : ℕ → Prop) (lit : ℕ → Fin n)
    (val : Finset (Fin n) → ℕ → Prop) (V : Finset (Fin n)), 1 ≤ n → 1 ≤ g →
  (∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l + g → f s → f s') →
  (∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ D →
    (val S j ↔ ((op j ∧ val S (2 * j) ∧ val S (2 * j + 1)) ∨
      (¬ op j ∧ (val S (2 * j) ∨ val S (2 * j + 1)))))) →
  (∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → (val S j ↔ (lit j ∈ S ↔ sgn j))) →
  (∀ S : Finset (Fin n), l ≤ S.card → S.card ≤ l + g → (val S 1 ↔ f S)) →
  (∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → lit j ∈ V) →
  ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ (g + 2) * Nat.clog 2 (V.card + 1) + Nat.clog 2 V.card ∧
    (∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)) ∧
    ∀ x y : Finset (Fin n), x.card = l → y.card = l + g → f x → ¬ f y → (x \ y).card = 1 →
      o (τ x y) ∈ x ∧ o (τ x y) ∉ y) := by
  exact PEqualNP.Outside.L_clb_747.main_proof
