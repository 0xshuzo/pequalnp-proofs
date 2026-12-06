import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171409_aux

open PEqualNP.UniformTemplate

def T (h : ℕ) : ℕ := h * (h - 1) / 2

lemma T_succ (h : ℕ) : T (h + 1) = T h + h := by
  unfold T
  have : (h + 1) * (h + 1 - 1) = h * (h - 1) + h * 2 := by
    cases h with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel]; ring
  rw [this, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]

lemma T_mono : Monotone T :=
  monotone_nat_of_le_succ (fun n => by rw [T_succ]; omega)

lemma T_inj (h l h' l' : ℕ) (a : l < h) (b : l' < h') (e : T h + l = T h' + l') :
    h = h' ∧ l = l' := by
  rcases lt_trichotomy h h' with c | c | c
  · have := T_mono (Nat.succ_le_of_lt c)
    rw [Nat.succ_eq_add_one, T_succ] at this
    omega
  · subst c; omega
  · have := T_mono (Nat.succ_le_of_lt c)
    rw [Nat.succ_eq_add_one, T_succ] at this
    omega

lemma pairIdx_eq (u v : ℕ) : pairIdx u v = T (max u v) + min u v := rfl

lemma pairIdx_symm (u v : ℕ) : pairIdx u v = pairIdx v u := by
  rw [pairIdx_eq, pairIdx_eq, max_comm, min_comm]

lemma pairIdx_lt (N i j : ℕ) (hij : i < j) (hj : j < N) : pairIdx i j < T N := by
  rw [pairIdx_eq, max_eq_right hij.le, min_eq_left hij.le]
  have := T_mono (show j + 1 ≤ N by omega)
  rw [T_succ] at this
  omega

lemma pairIdx_surj (N w : ℕ) (hw : w < T N) : ∃ i j : ℕ, i < j ∧ j < N ∧ pairIdx i j = w := by
  induction N with
  | zero => simp [T] at hw
  | succ N ih =>
    rw [T_succ] at hw
    by_cases h : w < T N
    · obtain ⟨i, j, h1, h2, h3⟩ := ih h
      exact ⟨i, j, h1, by omega, h3⟩
    · refine ⟨w - T N, N, by omega, by omega, ?_⟩
      rw [pairIdx_eq, max_eq_right (by omega), min_eq_left (by omega)]
      omega

lemma pairIdx_inj (u v u' v' : ℕ) (h1 : u ≠ v) (h2 : u' ≠ v') (e : pairIdx u v = pairIdx u' v') :
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  rw [pairIdx_eq, pairIdx_eq] at e
  have := T_inj _ _ _ _ (by omega) (by omega) e
  omega

end PEqualNP.Outside.L_meta_171409_aux

open PEqualNP.Outside.L_meta_171409_aux PEqualNP.UniformTemplate in
theorem PEqualNP.Outside.L_meta_171409 :
  ∀ (N : ℕ) (G : Subgroup (Equiv.Perm (Fin N))) (C : PEqualNP.CircuitLowerBounds.Circuit),
    let n := N * (N - 1) / 2
    let op := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (w : ℕ) => (D.gates.map PEqualNP.CircuitLowerBounds.Gate.op).getD (w - n) PEqualNP.CircuitLowerBounds.GateOp.and
    let rd := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (w : ℕ) => (D.gates.map PEqualNP.CircuitLowerBounds.Gate.inputs).getD (w - n) []
    let Sym := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (π : Equiv.Perm (Fin N)) => ∃ σ : ℕ → ℕ,
      (∀ i j : Fin N, i < j → σ (PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ)) = PEqualNP.UniformTemplate.pairIdx ((π i : Fin N) : ℕ) ((π j : Fin N) : ℕ)) ∧
      (∀ w : ℕ, n ≤ w → w < n + D.gates.length → n ≤ σ w ∧ σ w < n + D.gates.length ∧ op D (σ w) = op D w ∧
        (rd D (σ w)).toFinset = (rd D w).toFinset.image σ) ∧
      (∀ w w' : ℕ, w < n + D.gates.length → w' < n + D.gates.length → σ w = σ w' → w = w') ∧
      σ D.output = D.output
    3 ≤ N →
    (∀ w : ℕ, n ≤ w → w < n + C.gates.length → (rd C w).toFinset.card ≤ 2) →
    (∀ π ∈ G, Sym C π) →
    ∀ i j : Fin N, i < j →
      (∀ S : Set ℕ, C.output ∈ S → (∀ w ∈ S, n ≤ w → w < n + C.gates.length → ∀ r ∈ rd C w, r ∈ S) →
        PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ) ∈ S) →
      ∀ g ∈ Subgroup.closure {h : Equiv.Perm (Fin N) | h ∈ G ∧ Odd (orderOf h)},
        PEqualNP.UniformTemplate.pairIdx ((g i : Fin N) : ℕ) ((g j : Fin N) : ℕ) = PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ) := by
  intro N G C n op rd Sym hN hfan hsym i j hij hreach g hg
  have hn : n = T N := rfl
  have hijv : (i : ℕ) ≠ (j : ℕ) := fun e => absurd (Fin.ext e) (ne_of_lt hij)
  -- an odd-order element of G fixes the pair {i, j}
  have key : ∀ h ∈ G, Odd (orderOf h) → pairIdx ((h i : Fin N) : ℕ) ((h j : Fin N) : ℕ) = pairIdx (i : ℕ) (j : ℕ) := by
    intro h hG hodd
    obtain ⟨σ, hpair, hgate, hinj, hout⟩ := hsym h hG
    set L := C.gates.length with hL
    have hpair' : ∀ a b : Fin N, a ≠ b → σ (pairIdx (a : ℕ) (b : ℕ)) = pairIdx ((h a : Fin N) : ℕ) ((h b : Fin N) : ℕ) := by
      intro a b hab
      rcases lt_or_gt_of_ne hab with c | c
      · exact hpair a b c
      · rw [pairIdx_symm, hpair b a c, pairIdx_symm]
    have hW : ∀ w, w < n + L → σ w < n + L := by
      intro w hw
      by_cases hwn : w < n
      · obtain ⟨a, b, hab, hb, rfl⟩ := pairIdx_surj N w (hn ▸ hwn)
        rw [hpair' ⟨a, by omega⟩ ⟨b, hb⟩ (fun e => by simp [Fin.ext_iff] at e; omega)]
        have hne : ((h ⟨a, by omega⟩ : Fin N) : ℕ) ≠ ((h ⟨b, hb⟩ : Fin N) : ℕ) := by
          intro e; have := h.injective (Fin.ext e); simp [Fin.ext_iff] at this; omega
        rcases lt_or_gt_of_ne hne with c | c
        · have := pairIdx_lt N _ _ c (h ⟨b, hb⟩).isLt; rw [hn]; omega
        · rw [pairIdx_symm]; have := pairIdx_lt N _ _ c (h ⟨a, by omega⟩).isLt; rw [hn]; omega
      · exact (hgate w (by omega) hw).2.1
    have itW : ∀ k w, w < n + L → σ^[k] w < n + L := by
      intro k; induction k with
      | zero => intro w hw; exact hw
      | succ k ih => intro w hw; rw [Function.iterate_succ_apply']; exact hW _ (ih w hw)
    have itPair : ∀ k (a b : Fin N), a ≠ b →
        σ^[k] (pairIdx (a : ℕ) (b : ℕ)) = pairIdx (((h ^ k) a : Fin N) : ℕ) (((h ^ k) b : Fin N) : ℕ) := by
      intro k; induction k with
      | zero => intro a b _; simp
      | succ k ih =>
        intro a b hab
        rw [Function.iterate_succ_apply', ih a b hab, hpair' _ _ (fun e => hab ((h ^ k).injective e)), pow_succ',
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have itGate : ∀ k w, n ≤ w → w < n + L → n ≤ σ^[k] w ∧ σ^[k] w < n + L ∧
        (rd C (σ^[k] w)).toFinset = (rd C w).toFinset.image (σ^[k]) := by
      intro k; induction k with
      | zero => intro w h1 h2; simp [h1, h2]
      | succ k ih =>
        intro w h1 h2
        obtain ⟨a1, a2, a3⟩ := ih w h1 h2
        obtain ⟨b1, b2, -, b4⟩ := hgate _ a1 a2
        refine ⟨by rw [Function.iterate_succ_apply']; exact b1, by rw [Function.iterate_succ_apply']; exact b2, ?_⟩
        rw [Function.iterate_succ_apply', b4, a3, Finset.image_image]
        congr 1
        funext x
        rw [Function.comp_apply, Function.iterate_succ_apply']
    have itOut : ∀ k, σ^[k] C.output = C.output := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hout]
    have itInj : ∀ k w w', w < n + L → w' < n + L → σ^[k] w = σ^[k] w' → w = w' := by
      intro k; induction k with
      | zero => intro w w' _ _ e; exact e
      | succ k ih =>
        intro w w' h1 h2 e
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at e
        exact ih w w' h1 h2 (hinj _ _ (itW k w h1) (itW k w' h2) e)
    -- σ as a permutation of the wires
    let τ : Equiv.Perm {w : ℕ // w < n + L} :=
      Equiv.ofBijective (fun w => ⟨σ w.1, hW w.1 w.2⟩)
        (Finite.injective_iff_bijective.mp (fun x y hxy => Subtype.ext (hinj _ _ x.2 y.2 (congrArg Subtype.val hxy))))
    have τpow : ∀ k (w : {w : ℕ // w < n + L}), ((τ ^ k) w).1 = σ^[k] w.1 := by
      intro k; induction k with
      | zero => intro w; rfl
      | succ k ih => intro w; rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih]; rfl
    obtain ⟨a, r, hr, hM⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos τ).ne'
    have hcop : Nat.Coprime (2 ^ a) (orderOf h) := Nat.Coprime.pow_left a (Nat.coprime_comm.1 hodd.coprime_two_right)
    let e := (Nat.chineseRemainder hcop 0 1).val
    have he1 : e ≡ 0 [MOD 2 ^ a] := (Nat.chineseRemainder hcop 0 1).prop.1
    have he2 : e ≡ 1 [MOD orderOf h] := (Nat.chineseRemainder hcop 0 1).prop.2
    have hhe : h ^ e = h := by
      have h' : e % orderOf h = 1 % orderOf h := he2
      rw [← pow_mod_orderOf, h', pow_mod_orderOf, pow_one]
    -- τ ^ e has odd order
    have hodd' : Odd (orderOf (τ ^ e)) := by
      by_cases e0 : e = 0
      · rw [e0, pow_zero, orderOf_one]; exact odd_one
      · rw [orderOf_pow' τ e0]
        have h2a : 2 ^ a ∣ Nat.gcd (orderOf τ) e :=
          Nat.dvd_gcd (hM ▸ Dvd.intro r rfl) (Nat.modEq_zero_iff_dvd.1 he1)
        apply Odd.of_dvd_nat hr
        obtain ⟨c, hc⟩ := h2a
        have hcpos : 0 < c := by
          rcases Nat.eq_zero_or_pos c with h0 | h0
          · rw [h0, mul_zero, Nat.gcd_eq_zero_iff] at hc; exact absurd hc.2 e0
          · exact h0
        have hcr : c ∣ r := by
          have : 2 ^ a * c ∣ 2 ^ a * r := by rw [← hc, ← hM]; exact Nat.gcd_dvd_left _ _
          exact Nat.dvd_of_mul_dvd_mul_left (by positivity) this
        rw [hc, hM, Nat.mul_div_mul_left _ _ (by positivity)]
        exact Nat.div_dvd_of_dvd hcr
    set m := orderOf (τ ^ e)
    have hfixm : ∀ w, w < n + L → (σ^[e])^[m] w = w := by
      intro w hw
      have h1 : ((τ ^ e) ^ m) ⟨w, hw⟩ = ⟨w, hw⟩ := by rw [pow_orderOf_eq_one]; rfl
      rw [← pow_mul] at h1
      have h2 := congrArg Subtype.val h1
      rw [τpow] at h2
      rw [← Function.iterate_mul]; exact h2
    have swap : ∀ x y, (σ^[e]) x = y → (σ^[e]) y = x → ∀ t, (σ^[e])^[t] x = if t % 2 = 0 then x else y := by
      intro x y hx hy t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih]
        by_cases ht : t % 2 = 0
        · rw [if_pos ht, if_neg (by omega), hx]
        · rw [if_neg ht, if_pos (by omega), hy]
    let S : Set ℕ := {w | w < n + L → (σ^[e]) w = w}
    have hSout : C.output ∈ S := fun _ => itOut e
    have hSclosed : ∀ w ∈ S, n ≤ w → w < n + L → ∀ x ∈ rd C w, x ∈ S := by
      intro w hw hnw hwL x hx hxL
      have fw : (σ^[e]) w = w := hw hwL
      have img := (itGate e w hnw hwL).2.2
      rw [fw] at img
      by_contra hne
      set x' := (σ^[e]) x
      have hxT : x ∈ (rd C w).toFinset := List.mem_toFinset.2 hx
      have hx'T : x' ∈ (rd C w).toFinset := by rw [img]; exact Finset.mem_image_of_mem _ hxT
      have hx'L : x' < n + L := itW e x hxL
      have hx''T : (σ^[e]) x' ∈ (rd C w).toFinset := by rw [img]; exact Finset.mem_image_of_mem _ hx'T
      have hpair2 : (rd C w).toFinset = {x, x'} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz
          · exact hxT
          · rw [Finset.mem_singleton.1 hz]; exact hx'T
        · rw [Finset.card_pair (Ne.symm hne)]; exact hfan w hnw hwL
      rw [hpair2, Finset.mem_insert, Finset.mem_singleton] at hx''T
      rcases hx''T with h1 | h1
      · have hm := hfixm x hxL
        rw [swap x x' rfl h1 m, if_neg (by have := Nat.odd_iff.1 hodd'; omega)] at hm
        exact hne hm
      · exact hne (itInj e x x' hxL hx'L (by rw [h1])).symm
    have hmem := hreach S hSout hSclosed
    have hlt : pairIdx (i : ℕ) (j : ℕ) < n + L := by
      have := pairIdx_lt N i j hij j.isLt; rw [hn]; omega
    have hfix := hmem hlt
    rw [itPair e i j (ne_of_lt hij), hhe] at hfix
    exact hfix
  -- the stabiliser of {i, j} is a subgroup
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact key x hx.1 hx.2
  | one => rfl
  | mul x y _ _ hx hy =>
    have hyv : ((y i : Fin N) : ℕ) ≠ ((y j : Fin N) : ℕ) := fun e => hijv (congrArg Fin.val (y.injective (Fin.ext e)))
    rcases pairIdx_inj _ _ _ _ hyv hijv hy with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, show y i = i from Fin.ext e1, show y j = j from Fin.ext e2]
      exact hx
    · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, show y i = j from Fin.ext e1, show y j = i from Fin.ext e2,
        pairIdx_symm]
      exact hx
  | inv x _ hx =>
    have hxv : ((x i : Fin N) : ℕ) ≠ ((x j : Fin N) : ℕ) := fun e => hijv (congrArg Fin.val (x.injective (Fin.ext e)))
    rcases pairIdx_inj _ _ _ _ hxv hijv hx with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have a1 : x⁻¹ i = i := by rw [Equiv.Perm.inv_eq_iff_eq]; exact (Fin.ext e1).symm
      have a2 : x⁻¹ j = j := by rw [Equiv.Perm.inv_eq_iff_eq]; exact (Fin.ext e2).symm
      rw [a1, a2]
    · have a1 : x⁻¹ i = j := by rw [Equiv.Perm.inv_eq_iff_eq]; exact (Fin.ext e2).symm
      have a2 : x⁻¹ j = i := by rw [Equiv.Perm.inv_eq_iff_eq]; exact (Fin.ext e1).symm
      rw [a1, a2, pairIdx_symm]
