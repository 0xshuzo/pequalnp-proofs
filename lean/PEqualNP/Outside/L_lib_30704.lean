import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30704_aux

open PEqualNP.UniformTemplate

theorem dig_decomp (n t a : ℕ) :
    t = t % n ^ (a - 1) + n ^ (a - 1) * (dig n t a + n * (t / (n ^ (a - 1) * n))) := by
  unfold dig
  have h1 := Nat.mod_add_div t (n ^ (a - 1))
  have h2 := Nat.mod_add_div (t / n ^ (a - 1)) n
  rw [Nat.div_div_eq_div_mul] at h2
  rw [h2]; exact h1.symm

theorem setDig_eq (n t a v : ℕ) :
    setDig n t a v = t % n ^ (a - 1) + n ^ (a - 1) * (v + n * (t / (n ^ (a - 1) * n))) := by
  have hd := dig_decomp n t a
  unfold setDig
  generalize t % n ^ (a - 1) = lo at hd ⊢
  generalize t / (n ^ (a - 1) * n) = hi at hd ⊢
  generalize dig n t a = d at hd ⊢
  generalize n ^ (a - 1) = p at hd ⊢
  have e1 : p * (d + n * hi) = d * p + p * (n * hi) := by ring
  have e2 : p * (v + n * hi) = v * p + p * (n * hi) := by ring
  rw [e2]; rw [e1] at hd; omega

theorem dig_split_self (n a lo v hi : ℕ) (hn : 1 ≤ n) (hlo : lo < n ^ (a - 1)) (hv : v < n) :
    dig n (lo + n ^ (a - 1) * (v + n * hi)) a = v := by
  unfold dig
  have hp : 0 < n ^ (a - 1) := pow_pos hn _
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlo, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hv]

theorem dig_split_ne (n a b lo v v' hi : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : b ≠ a)
    (hlo : lo < n ^ (a - 1)) (hv : v < n) (hv' : v' < n) :
    dig n (lo + n ^ (a - 1) * (v + n * hi)) b = dig n (lo + n ^ (a - 1) * (v' + n * hi)) b := by
  unfold dig
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · have ep : n ^ (a - 1) = n ^ (b - 1) * (n * n ^ (a - 1 - b)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hp : 0 < n ^ (b - 1) := pow_pos hn _
    have e : ∀ w, lo + n ^ (a - 1) * (w + n * hi) = lo + n ^ (b - 1) * (n * (n ^ (a - 1 - b) * (w + n * hi))) := by
      intro w; rw [ep]; ring
    rw [e v, e v', Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp, Nat.add_mul_mod_self_left,
      Nat.add_mul_mod_self_left]
  · have ep : n ^ (b - 1) = n ^ (a - 1) * n * n ^ (b - 1 - a) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    have key : ∀ w, w < n → (lo + n ^ (a - 1) * (w + n * hi)) / (n ^ (a - 1) * n) = hi := by
      intro w hw
      have hpn : 0 < n ^ (a - 1) * n := Nat.mul_pos (pow_pos hn _) hn
      have e : lo + n ^ (a - 1) * (w + n * hi) = (lo + n ^ (a - 1) * w) + (n ^ (a - 1) * n) * hi := by ring
      rw [e, Nat.add_mul_div_left _ _ hpn, Nat.div_eq_of_lt, zero_add]
      calc lo + n ^ (a - 1) * w < n ^ (a - 1) + n ^ (a - 1) * w := by omega
        _ = n ^ (a - 1) * (w + 1) := by ring
        _ ≤ n ^ (a - 1) * n := Nat.mul_le_mul_left _ hw
    rw [ep, ← Nat.div_div_eq_div_mul, key v hv, ← Nat.div_div_eq_div_mul, key v' hv']

theorem dig_setDig_self (n t a v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t a v) a = v := by
  rw [setDig_eq n t a v]
  exact dig_split_self n a _ v _ hn (Nat.mod_lt _ (pow_pos hn _)) hv

theorem dig_lt (n t a : ℕ) (hn : 1 ≤ n) : dig n t a < n := Nat.mod_lt _ hn

theorem dig_setDig_ne (n t a b v : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : b ≠ a) (hv : v < n) :
    dig n (setDig n t a v) b = dig n t b := by
  rw [setDig_eq n t a v]
  conv_rhs => rw [dig_decomp n t a]
  exact dig_split_ne n a b _ v _ _ hn ha hb hab (Nat.mod_lt _ (pow_pos hn _)) hv (dig_lt n t a hn)

theorem setDig_lt (n t a v r : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (har : a ≤ r) (hv : v < n) (ht : t < n ^ r) :
    setDig n t a v < n ^ r := by
  rw [setDig_eq n t a v]
  have hp : 0 < n ^ (a - 1) := pow_pos hn _
  have hr : n ^ r = n ^ (a - 1) * n * n ^ (r - a) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  have hpn : 0 < n ^ (a - 1) * n := Nat.mul_pos hp hn
  have hhi : t / (n ^ (a - 1) * n) < n ^ (r - a) := by
    rw [Nat.div_lt_iff_lt_mul hpn]; rw [hr] at ht; simpa [Nat.mul_comm] using ht
  have hmod := Nat.mod_lt t hp
  generalize t / (n ^ (a - 1) * n) = hi at hhi ⊢
  generalize t % n ^ (a - 1) = lo at hmod ⊢
  rw [hr]
  generalize n ^ (a - 1) = p at hp hpn hmod ⊢
  calc lo + p * (v + n * hi) < p + p * (v + n * hi) := by omega
    _ = p * (v + 1) + p * n * hi := by ring
    _ ≤ p * n + p * n * hi := by
      have : p * (v + 1) ≤ p * n := Nat.mul_le_mul_left p hv
      omega
    _ = p * n * (hi + 1) := by ring
    _ ≤ p * n * n ^ (r - a) := Nat.mul_le_mul_left _ hhi

def enc (col : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => enc col k + col k * 3 ^ k

theorem enc_succ (col : ℕ → ℕ) (k : ℕ) : enc col (k + 1) = enc col k + col k * 3 ^ k := rfl

theorem enc_spec (col : ℕ → ℕ) (hc : ∀ u, col u < 3) :
    ∀ k, enc col k < 3 ^ k ∧ ∀ u, u < k → (enc col k / 3 ^ u) % 3 = col u := by
  intro k
  induction k with
  | zero => exact ⟨by simp [enc], fun u hu => absurd hu (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hk : 0 < 3 ^ k := pow_pos (by norm_num) k
    rw [enc_succ]
    refine ⟨?_, ?_⟩
    · have h2 : col k * 3 ^ k ≤ 2 * 3 ^ k := Nat.mul_le_mul_right _ (by have := hc k; omega)
      rw [pow_succ]; omega
    · intro u hu
      rcases Nat.lt_or_ge u k with hlt | hge
      · have e : col k * 3 ^ k = 3 ^ u * (3 * (col k * 3 ^ (k - u - 1))) := by
          have h3 : 3 ^ k = 3 ^ u * (3 * 3 ^ (k - u - 1)) := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          rw [h3]; ring
        rw [e, Nat.add_mul_div_left _ _ (pow_pos (by norm_num : (0:ℕ) < 3) u), Nat.add_mul_mod_self_left]
        exact ih2 u hlt
      · have heq : u = k := by omega
        subst heq
        rw [Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt ih1, zero_add, Nat.mod_eq_of_lt (hc _)]

theorem threeCol_iff (n m : ℕ) : threeCol n m = true ↔
    ∃ col : ℕ → ℕ, (∀ u, u < n → col u < 3) ∧
      ∀ u v, u < n → v < n → adj m u v = true → col u ≠ col v := by
  unfold threeCol
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨c, -, hc⟩
    refine ⟨fun u => dig 3 c (u + 1), fun u _ => dig_lt 3 c (u + 1) (by norm_num),
      fun u v hu hv huv heq => ?_⟩
    have heq' : dig 3 c (u + 1) = dig 3 c (v + 1) := heq
    have h2 := hc u hu v hv
    simp [huv, heq'] at h2
  · rintro ⟨col, hcol, hadj⟩
    obtain ⟨h1, h2⟩ := enc_spec (fun u => col u % 3) (fun u => Nat.mod_lt _ (by norm_num)) n
    refine ⟨enc (fun u => col u % 3) n, h1, ?_⟩
    have dg : ∀ u, u < n → dig 3 (enc (fun u => col u % 3) n) (u + 1) = col u := by
      intro u hu
      unfold dig
      rw [Nat.add_sub_cancel, h2 u hu]
      exact Nat.mod_eq_of_lt (hcol u hu)
    intro u hu v hv
    rw [dg u hu, dg v hv]
    cases h : adj m u v
    · simp
    · have := hadj u v hu hv h
      simp [this]

theorem adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  have h1 : pairIdx u v = pairIdx v u := by simp only [pairIdx, min_comm u v, max_comm u v]
  unfold adj
  rw [h1, bne_comm]

theorem adj_ne {m u v : ℕ} (h : adj m u v = true) : u ≠ v := by
  intro he; subst he; simp [adj] at h

def Good (r n : ℕ) (Z : ℕ → ℕ → Prop) (B : Fin n → Finset (Fin n)) (img : Fin n → ℕ) (x : Fin n) : Prop :=
  ∃ s t, Z s t ∧ (∀ y ∈ B x, ∃ a, 1 ≤ a ∧ a ≤ r ∧ dig n t a = y.val) ∧
    (∀ a, 1 ≤ a → a ≤ r → ∀ y ∈ B x, dig n t a = y.val → dig n s a = img y)

theorem free_pebble (r n t : ℕ) (B' : Finset (Fin n)) (hc : B'.card < r)
    (hcov : ∀ y ∈ B', ∃ a, 1 ≤ a ∧ a ≤ r ∧ dig n t a = y.val) :
    ∃ a0, 1 ≤ a0 ∧ a0 ≤ r ∧ ∀ y ∈ B', ∃ a, 1 ≤ a ∧ a ≤ r ∧ a ≠ a0 ∧ dig n t a = y.val := by
  by_cases h : ∃ a0, 1 ≤ a0 ∧ a0 ≤ r ∧ ∀ y ∈ B', dig n t a0 ≠ y.val
  · obtain ⟨a0, h1, h2, h3⟩ := h
    refine ⟨a0, h1, h2, fun y hy => ?_⟩
    obtain ⟨a, ha1, ha2, ha3⟩ := hcov y hy
    refine ⟨a, ha1, ha2, ?_, ha3⟩
    rintro rfl; exact h3 y hy ha3
  · push Not at h
    have hmap : ∀ a ∈ Finset.Icc 1 r, dig n t a ∈ B'.image (fun y => y.val) := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      obtain ⟨y, hy, hy2⟩ := h a ha.1 ha.2
      exact Finset.mem_image.mpr ⟨y, hy, hy2.symm⟩
    have hcard : (B'.image (fun y => y.val)).card < (Finset.Icc 1 r).card := by
      rw [Nat.card_Icc]
      exact lt_of_le_of_lt Finset.card_image_le (by omega)
    obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmap
    rw [Finset.mem_Icc] at ha hb
    refine ⟨a, ha.1, ha.2, fun y hy => ?_⟩
    obtain ⟨c, hc1, hc2, hc3⟩ := hcov y hy
    by_cases hca : c = a
    · subst hca
      exact ⟨b, hb.1, hb.2, fun e => hab e.symm, heq ▸ hc3⟩
    · exact ⟨c, hc1, hc2, hca, hc3⟩

theorem core (r n m m' : ℕ) (Z : ℕ → ℕ → Prop) (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hiso : ∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      ((dig n s a = dig n s b ↔ dig n t a = dig n t b) ∧
       adj m (dig n s a) (dig n s b) = adj m' (dig n t a) (dig n t b)))
    (hback : ∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n →
      ∃ v : ℕ, v < n ∧ Z (setDig n s a v) (setDig n t a w))
    (hne : ∃ s t : ℕ, Z s t)
    (hm : threeCol n m = true) (hm' : threeCol n m' = false)
    (B : Fin n → Finset (Fin n)) (ρ : Fin n → ℕ) (hρ : Function.Injective ρ)
    (hself : ∀ x, x ∈ B x) (hcard : ∀ x, (B x).card ≤ r) (hmono : ∀ x, ∀ y ∈ B x, ρ y ≤ ρ x)
    (hpar : ∀ x, (∀ y ∈ B x, y = x) ∨ ∃ q, ρ q < ρ x ∧ (B x).erase x ⊆ B q)
    (hcover : ∀ x y : Fin n, adj m' x.val y.val = true → y ∈ B x ∨ x ∈ B y) : False := by

  have stage : ∀ k, ∃ img : Fin n → ℕ, ∀ x, ρ x < k → Good r n Z B img x := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => 0, fun x hx => absurd hx (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨img, himg⟩ := ih
      by_cases hk : ∃ x0, ρ x0 = k
      · obtain ⟨x0, hx0⟩ := hk

        have build : ∃ v0, ∃ s t, Z s t ∧ (∀ y ∈ B x0, ∃ a, 1 ≤ a ∧ a ≤ r ∧ dig n t a = y.val) ∧
            (∀ a, 1 ≤ a → a ≤ r → ∀ y ∈ B x0, dig n t a = y.val →
              dig n s a = Function.update img x0 v0 y) := by
          rcases hpar x0 with hroot | ⟨q, hq, hsub⟩
          · obtain ⟨s, t, hst⟩ := hne
            obtain ⟨v, hv, hZ⟩ := hback s t hst 1 x0.val le_rfl hr x0.isLt
            refine ⟨v, _, _, hZ, fun y hy => ⟨1, le_rfl, hr, ?_⟩, fun a ha1 ha2 y hy hdy => ?_⟩
            · rw [hroot y hy, dig_setDig_self n t 1 _ hn x0.isLt]
            · have hy' := hroot y hy
              subst hy'
              rw [Function.update_self]
              have h1 := (hiso _ _ hZ a 1 ha1 ha2 le_rfl hr).1
              rw [dig_setDig_self n t 1 _ hn y.isLt] at h1
              rw [h1.mpr hdy]
              exact dig_setDig_self n s 1 v hn hv
          · have hqk : ρ q < k := by omega
            obtain ⟨s, t, hst, hcov, hcons⟩ := himg q hqk
            have hcB : ((B x0).erase x0).card < r := by
              have := Finset.card_erase_of_mem (hself x0)
              have := hcard x0
              have : 0 < (B x0).card := Finset.card_pos.mpr ⟨x0, hself x0⟩
              omega
            obtain ⟨a0, ha01, ha02, hfree⟩ := free_pebble r n t ((B x0).erase x0) hcB
              (fun y hy => hcov y (hsub hy))
            obtain ⟨v, hv, hZ⟩ := hback s t hst a0 x0.val ha01 ha02 x0.isLt
            refine ⟨v, _, _, hZ, fun y hy => ?_, fun a ha1 ha2 y hy hdy => ?_⟩
            · by_cases hyx : y = x0
              · subst hyx; exact ⟨a0, ha01, ha02, dig_setDig_self n t a0 _ hn y.isLt⟩
              · obtain ⟨a, h1, h2, h3, h4⟩ := hfree y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
                exact ⟨a, h1, h2, by rw [dig_setDig_ne n t a0 a _ hn ha01 h1 h3 x0.isLt]; exact h4⟩
            · by_cases haa : a = a0
              · subst haa
                rw [dig_setDig_self n t a _ hn x0.isLt] at hdy
                have hyx : y = x0 := Fin.ext hdy.symm
                subst hyx
                rw [Function.update_self, dig_setDig_self n s a v hn hv]
              · by_cases hyx : y = x0
                · subst hyx
                  rw [Function.update_self]
                  have h1 := (hiso _ _ hZ a a0 ha1 ha2 ha01 ha02).1
                  rw [dig_setDig_self n t a0 _ hn y.isLt, dig_setDig_self n s a0 v hn hv] at h1
                  exact h1.mpr hdy
                · rw [Function.update_of_ne hyx]
                  rw [dig_setDig_ne n t a0 a _ hn ha01 ha1 haa x0.isLt] at hdy
                  rw [dig_setDig_ne n s a0 a _ hn ha01 ha1 haa hv]
                  exact hcons a ha1 ha2 y (hsub (Finset.mem_erase.mpr ⟨hyx, hy⟩)) hdy
        obtain ⟨v0, s, t, hZ, hcov, hcons⟩ := build
        refine ⟨Function.update img x0 v0, fun x hx => ?_⟩
        by_cases hxx : x = x0
        · subst hxx; exact ⟨s, t, hZ, hcov, hcons⟩
        · have hxk : ρ x < k := by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h | h
            · exact h
            · exact absurd (hρ (h.trans hx0.symm)) hxx
          obtain ⟨s', t', hZ', hcov', hcons'⟩ := himg x hxk
          refine ⟨s', t', hZ', hcov', fun a ha1 ha2 y hy hdy => ?_⟩
          have hyx : y ≠ x0 := by
            rintro rfl; have := hmono x _ hy; omega
          rw [Function.update_of_ne hyx]
          exact hcons' a ha1 ha2 y hy hdy
      · refine ⟨img, fun x hx => himg x ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h | h
        · exact h
        · exact absurd ⟨x, h⟩ hk
  obtain ⟨img, himg⟩ := stage ((Finset.univ.sup ρ) + 1)
  have hall : ∀ x, Good r n Z B img x := fun x =>
    himg x (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ x)))
  obtain ⟨cm, hcm, hcmadj⟩ := (threeCol_iff n m).mp hm
  have himg_lt : ∀ x, img x < n := by
    intro x
    obtain ⟨s, t, -, hcov, hcons⟩ := hall x
    obtain ⟨a, ha1, ha2, ha3⟩ := hcov x (hself x)
    rw [← hcons a ha1 ha2 x (hself x) ha3]
    exact dig_lt n s a hn

  have hedge : ∀ x y : Fin n, y ∈ B x → adj m' x.val y.val = true → cm (img x) ≠ cm (img y) := by
    intro x y hy he
    obtain ⟨s, t, hZ, hcov, hcons⟩ := hall x
    obtain ⟨a, ha1, ha2, ha3⟩ := hcov x (hself x)
    obtain ⟨b, hb1, hb2, hb3⟩ := hcov y hy
    have h2 := (hiso s t hZ a b ha1 ha2 hb1 hb2).2
    rw [ha3, hb3, he, hcons a ha1 ha2 x (hself x) ha3, hcons b hb1 hb2 y hy hb3] at h2
    exact hcmadj _ _ (himg_lt x) (himg_lt y) h2
  have : threeCol n m' = true := by
    rw [threeCol_iff]
    refine ⟨fun u => if h : u < n then cm (img ⟨u, h⟩) else 0, fun u hu => ?_, fun u v hu hv he => ?_⟩
    · simp only [hu, dif_pos]; exact hcm _ (himg_lt _)
    · simp only [hu, hv, dif_pos]
      rcases hcover ⟨u, hu⟩ ⟨v, hv⟩ he with h | h
      · exact hedge _ _ h he
      · rw [adj_symm] at he
        exact fun e => hedge _ _ h he e.symm
  rw [hm'] at this
  exact Bool.false_ne_true this

theorem main (r n m m' : ℕ) (Z : ℕ → ℕ → Prop) (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hiso : ∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      ((dig n s a = dig n s b ↔ dig n t a = dig n t b) ∧
       adj m (dig n s a) (dig n s b) = adj m' (dig n t a) (dig n t b)))
    (hback : ∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n →
      ∃ v : ℕ, v < n ∧ Z (setDig n s a v) (setDig n t a w))
    (hne : ∃ s t : ℕ, Z s t)
    (hm : threeCol n m = true) (hm' : threeCol n m' = false) :
    ((∀ g : Fin n ≃ Fin n, ∃ i : ℕ, i ≤ n ∧
      r ≤ ((Finset.univ : Finset (Fin n)).filter (fun p => p.val < i ∧ ∃ q : Fin n, i ≤ q.val ∧ adj m' (g p).val (g q).val = true)).card) ∧
     (∀ (g : Fin n ≃ Fin n) (H : Fin n → Fin n → Bool),
      (∀ p q : Fin n, adj m' (g p).val (g q).val = true → H p q = true) →
      (∀ p q q' : Fin n, p < q → p < q' → q ≠ q' → H p q = true → H p q' = true → H q q' = true) →
      ∃ p : Fin n, r ≤ ((Finset.univ : Finset (Fin n)).filter (fun q => p < q ∧ H p q = true)).card)) := by
  have hne' : ∀ x y : Fin n, adj m' x.val y.val = true → x ≠ y := by
    intro x y h e; subst e; exact adj_ne h rfl
  refine ⟨fun g => ?_, fun g H hH1 hH2 => ?_⟩
  · by_contra hcon
    push Not at hcon
    set S : ℕ → Finset (Fin n) := fun i => (Finset.univ : Finset (Fin n)).filter
      (fun p => p.val < i ∧ ∃ q : Fin n, i ≤ q.val ∧ adj m' (g p).val (g q).val = true) with hSdef
    have memS : ∀ i (p : Fin n), p ∈ S i ↔
        (p.val < i ∧ ∃ q : Fin n, i ≤ q.val ∧ adj m' (g p).val (g q).val = true) := by
      intro i p; simp [hSdef]
    let B : Fin n → Finset (Fin n) := fun x => insert x ((S (g.symm x).val).map g.toEmbedding)
    have memB : ∀ x y, y ∈ B x ↔ y = x ∨ g.symm y ∈ S (g.symm x).val := by
      intro x y; simp only [B, Finset.mem_insert, Finset.mem_map_equiv]
    refine core r n m m' Z hr hn hiso hback hne hm hm' B (fun x => (g.symm x).val) ?_ ?_ ?_ ?_ ?_ ?_
    · intro x y h; exact g.symm.injective (Fin.ext h)
    · intro x; exact Finset.mem_insert_self _ _
    · intro x
      calc (B x).card ≤ ((S (g.symm x).val).map g.toEmbedding).card + 1 := Finset.card_insert_le _ _
        _ = (S (g.symm x).val).card + 1 := by rw [Finset.card_map]
        _ ≤ r := by have h : (S (g.symm x).val).card < r := hcon (g.symm x).val (g.symm x).isLt.le; omega
    · intro x y hy
      rcases (memB x y).mp hy with h | h
      · rw [h]
      · exact ((memS _ _).mp h).1.le
    · intro x
      by_cases h0 : (g.symm x).val = 0
      · left; intro y hy
        rcases (memB x y).mp hy with h | h
        · exact h
        · have := ((memS _ _).mp h).1; omega
      · right
        refine ⟨g ⟨(g.symm x).val - 1, by omega⟩, by simp; omega, fun y hy => ?_⟩
        obtain ⟨hyx, hy⟩ := Finset.mem_erase.mp hy
        rcases (memB x y).mp hy with h | h
        · exact absurd h hyx
        · obtain ⟨h1, q', hq1, hq2⟩ := (memS _ _).mp h
          rw [memB]
          by_cases he : (g.symm y).val = (g.symm x).val - 1
          · left
            rw [← Equiv.apply_symm_apply g y]; congr 1; exact Fin.ext he
          · right
            rw [memS]; simp only [Equiv.symm_apply_apply]
            exact ⟨by omega, q', by omega, hq2⟩
    · intro x y he
      have hxy := hne' x y he
      have hp : g.symm x ≠ g.symm y := fun e => hxy (g.symm.injective e)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hp) with hlt | hgt
      · right; rw [memB]; right; rw [memS]
        exact ⟨hlt, g.symm y, le_rfl, by simpa using he⟩
      · left; rw [memB]; right; rw [memS]
        exact ⟨hgt, g.symm x, le_rfl, by rw [adj_symm]; simpa using he⟩
  · by_contra hcon
    push Not at hcon
    set F : Fin n → Finset (Fin n) := fun p => (Finset.univ : Finset (Fin n)).filter
      (fun q => p < q ∧ H p q = true) with hFdef
    have memF : ∀ p q : Fin n, q ∈ F p ↔ (p < q ∧ H p q = true) := by
      intro p q; simp [hFdef]
    let B : Fin n → Finset (Fin n) := fun x => insert x ((F (g.symm x)).map g.toEmbedding)
    have memB : ∀ x y, y ∈ B x ↔ y = x ∨ g.symm y ∈ F (g.symm x) := by
      intro x y; simp only [B, Finset.mem_insert, Finset.mem_map_equiv]
    refine core r n m m' Z hr hn hiso hback hne hm hm' B (fun x => n - (g.symm x).val) ?_ ?_ ?_ ?_ ?_ ?_
    · intro x y h
      have h1 := (g.symm x).isLt; have h2 := (g.symm y).isLt
      exact g.symm.injective (Fin.ext (by simp only at h; omega))
    · intro x; exact Finset.mem_insert_self _ _
    · intro x
      calc (B x).card ≤ ((F (g.symm x)).map g.toEmbedding).card + 1 := Finset.card_insert_le _ _
        _ = (F (g.symm x)).card + 1 := by rw [Finset.card_map]
        _ ≤ r := by have h : (F (g.symm x)).card < r := hcon (g.symm x); omega
    · intro x y hy
      rcases (memB x y).mp hy with h | h
      · rw [h]
      · have := ((memF _ _).mp h).1; rw [Fin.lt_def] at this; show n - _ ≤ n - _; omega
    · intro x
      by_cases hF : (F (g.symm x)).Nonempty
      · right
        set qp := (F (g.symm x)).min' hF with hqp
        have hqmem : qp ∈ F (g.symm x) := Finset.min'_mem _ hF
        obtain ⟨hq1, hq2⟩ := (memF _ _).mp hqmem
        refine ⟨g qp, ?_, fun y hy => ?_⟩
        · simp only [Equiv.symm_apply_apply]; rw [Fin.lt_def] at hq1; have := qp.isLt; omega
        · obtain ⟨hyx, hy⟩ := Finset.mem_erase.mp hy
          rcases (memB x y).mp hy with h | h
          · exact absurd h hyx
          · obtain ⟨h1, h2⟩ := (memF _ _).mp h
            rw [memB]
            by_cases he : g.symm y = qp
            · left; rw [← he]; simp
            · right; rw [memF]; simp only [Equiv.symm_apply_apply]
              have hle : qp ≤ g.symm y := Finset.min'_le _ _ h
              exact ⟨lt_of_le_of_ne hle (Ne.symm he), hH2 _ _ _ hq1 h1 (Ne.symm he) hq2 h2⟩
      · left; intro y hy
        rcases (memB x y).mp hy with h | h
        · exact h
        · exact absurd ⟨_, h⟩ hF
    · intro x y he
      have hxy := hne' x y he
      have hp : g.symm x ≠ g.symm y := fun e => hxy (g.symm.injective e)
      rcases lt_or_gt_of_ne hp with hlt | hgt
      · left; rw [memB]; right; rw [memF]
        exact ⟨hlt, hH1 _ _ (by simpa using he)⟩
      · right; rw [memB]; right; rw [memF]
        exact ⟨hgt, hH1 _ _ (by rw [adj_symm]; simpa using he)⟩

end PEqualNP.Outside.L_lib_30704_aux

theorem PEqualNP.Outside.L_lib_30704 : ∀ (r n m m' : ℕ) (Z : ℕ → ℕ → Prop), 1 ≤ r → 1 ≤ n →
  (∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n ^ r) →
  (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
    ((PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b ↔ PEqualNP.UniformTemplate.dig n t a = PEqualNP.UniformTemplate.dig n t b) ∧
     PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = PEqualNP.UniformTemplate.adj m' (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b))) →
  (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ w : ℕ, w < n ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n t a w)) →
  (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n → ∃ v : ℕ, v < n ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n t a w)) →
  (∃ s t : ℕ, Z s t) →
  PEqualNP.UniformTemplate.threeCol n m = true → PEqualNP.UniformTemplate.threeCol n m' = false →
  ((∀ g : Fin n ≃ Fin n, ∃ i : ℕ, i ≤ n ∧
      r ≤ ((Finset.univ : Finset (Fin n)).filter (fun p => p.val < i ∧ ∃ q : Fin n, i ≤ q.val ∧ PEqualNP.UniformTemplate.adj m' (g p).val (g q).val = true)).card) ∧
   (∀ (g : Fin n ≃ Fin n) (H : Fin n → Fin n → Bool),
      (∀ p q : Fin n, PEqualNP.UniformTemplate.adj m' (g p).val (g q).val = true → H p q = true) →
      (∀ p q q' : Fin n, p < q → p < q' → q ≠ q' → H p q = true → H p q' = true → H q q' = true) →
      ∃ p : Fin n, r ≤ ((Finset.univ : Finset (Fin n)).filter (fun q => p < q ∧ H p q = true)).card)) := by
  intro r n m m' Z hr hn _ hiso _ hback hne hm hm'
  exact PEqualNP.Outside.L_lib_30704_aux.main r n m m' Z hr hn hiso hback hne hm hm'
