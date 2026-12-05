import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24814

open PEqualNP.UniformTemplate

theorem enc3 (f : ℕ → ℕ) (hf : ∀ u, f u < 3) :
    ∀ n : ℕ, ∃ c, c < 3 ^ n ∧ ∀ u, u < n → c / 3 ^ u % 3 = f u := by
  intro n
  induction n with
  | zero => exact ⟨0, by norm_num, fun u hu => absurd hu (by omega)⟩
  | succ n ih =>
    obtain ⟨c, hc, hd⟩ := ih
    refine ⟨c + 3 ^ n * f n, ?_, fun u hu => ?_⟩
    · have h1 : 3 ^ n * f n ≤ 3 ^ n * 2 := Nat.mul_le_mul_left _ (by have := hf n; omega)
      rw [pow_succ]
      omega
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
      · have e : 3 ^ n * f n = 3 ^ u * (3 ^ (n - u) * f n) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hu.le]
        rw [e, Nat.add_mul_div_left _ _ (by positivity)]
        obtain ⟨k, hk⟩ : ∃ k, n - u = k + 1 := ⟨n - u - 1, by omega⟩
        have h3 : 3 ^ (n - u) * f n % 3 = 0 := by
          rw [hk, show 3 ^ (k + 1) * f n = 3 * (3 ^ k * f n) by ring, Nat.mul_mod_right]
        rw [Nat.add_mod, h3, add_zero, Nat.mod_mod, hd u hu]
      · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hc, zero_add,
          Nat.mod_eq_of_lt (hf _)]

theorem threeCol_iff (n m : ℕ) : threeCol n m = true ↔
    ∃ f : ℕ → ℕ, (∀ u, f u < 3) ∧ ∀ u v, u < n → v < n → adj m u v = true → f u ≠ f v := by
  unfold threeCol
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨c, _, h⟩
    refine ⟨fun u => dig 3 c (u + 1), fun u => Nat.mod_lt _ (by norm_num), fun u v hu hv huv => ?_⟩
    have h' := h u hu v hv
    rw [huv] at h'
    simpa using h'
  · rintro ⟨f, hf, hprop⟩
    obtain ⟨c, hc, hcd⟩ := enc3 f hf n
    refine ⟨c, hc, fun u hu v hv => ?_⟩
    have hdu : dig 3 c (u + 1) = f u := by unfold dig; simp only [Nat.add_sub_cancel]; exact hcd u hu
    have hdv : dig 3 c (v + 1) = f v := by unfold dig; simp only [Nat.add_sub_cancel]; exact hcd v hv
    rw [hdu, hdv]
    cases h : adj m u v
    · simp
    · simp [hprop u v hu hv h]

def ok7 (a b c g0 g1 g2 g3 : ZMod 3) : Bool :=
  b != g0 && c != g0 && a != g1 && c != g1 && a != g2 && b != g2 && a != g3 && b != g3 && g0 != g1 &&
    g0 != g3 && g1 != g2

theorem ok7_sum : ∀ a b c g0 g1 g2 g3 : ZMod 3, ok7 a b c g0 g1 g2 g3 = true → a + b + c = 0 := by
  decide +kernel

theorem gadget_sum (a b c g0 g1 g2 g3 : ZMod 3) (h1 : b ≠ g0) (h2 : c ≠ g0) (h3 : a ≠ g1) (h4 : c ≠ g1)
    (h5 : a ≠ g2) (h6 : b ≠ g2) (h7 : a ≠ g3) (h8 : b ≠ g3) (h9 : g0 ≠ g1) (h10 : g0 ≠ g3)
    (h11 : g1 ≠ g2) : a + b + c = 0 := by
  apply ok7_sum a b c g0 g1 g2 g3
  simp only [ok7, Bool.and_eq_true, bne_iff_ne, ne_eq]
  tauto

def ext (i : ℕ) (a b c : ZMod 3) : ZMod 3 :=
  if a = b then (if i = 0 ∨ i = 2 then a + 1 else a + 2) else (if i = 0 then a else if i = 1 then b else c)

theorem ok7_ext : ∀ a b c : ZMod 3, a + b + c = 0 →
    ok7 a b c (ext 0 a b c) (ext 1 a b c) (ext 2 a b c) (ext 3 a b c) = true := by
  decide +kernel

theorem gadget_ext (a b c : ZMod 3) (hs : a + b + c = 0) :
    b ≠ ext 0 a b c ∧ c ≠ ext 0 a b c ∧ a ≠ ext 1 a b c ∧ c ≠ ext 1 a b c ∧ a ≠ ext 2 a b c ∧
    b ≠ ext 2 a b c ∧ a ≠ ext 3 a b c ∧ b ≠ ext 3 a b c ∧ ext 0 a b c ≠ ext 1 a b c ∧
    ext 0 a b c ≠ ext 3 a b c ∧ ext 1 a b c ≠ ext 2 a b c := by
  have h := ok7_ext a b c hs
  simp only [ok7, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  tauto

def sig (a0 a1 y : ℕ) : ZMod 3 := if y = a0 then 0 else if y = a1 then 1 else 2

theorem sigma_inj {a0 a1 a2 y y' : ℕ} (h0 : a0 < 3) (h1 : a1 < 3) (h2 : a2 < 3) (d01 : a0 ≠ a1)
    (d02 : a0 ≠ a2) (d12 : a1 ≠ a2) (hy : y < 3) (hy' : y' < 3) (h : sig a0 a1 y = sig a0 a1 y') :
    y = y' := by
  unfold sig at h
  split_ifs at h <;> first | omega | exact absurd h (by decide)

def E (nv : ℕ) (cl : List (ℕ × ℕ × ℕ)) (u v : ℕ) : Prop :=
      (u < v ∧ v < 3) ∨
      (∃ j : ℕ, ∃ t : ℕ × ℕ × ℕ, cl[j]? = some t ∧
        ((u = t.2.1 ∧ v = 3 + nv + 4 * j) ∨ (u = t.2.2 ∧ v = 3 + nv + 4 * j) ∨ (u = t.1 ∧ v = 4 + nv + 4 * j) ∨ (u = t.2.2 ∧ v = 4 + nv + 4 * j) ∨ (u = t.1 ∧ v = 5 + nv + 4 * j) ∨ (u = t.2.1 ∧ v = 5 + nv + 4 * j) ∨ (u = t.1 ∧ v = 6 + nv + 4 * j) ∨ (u = t.2.1 ∧ v = 6 + nv + 4 * j) ∨ (u = 3 + nv + 4 * j ∧ v = 4 + nv + 4 * j) ∨ (u = 3 + nv + 4 * j ∧ v = 6 + nv + 4 * j) ∨ (u = 4 + nv + 4 * j ∧ v = 5 + nv + 4 * j)))

def fcol (nv : ℕ) (cl : List (ℕ × ℕ × ℕ)) (x : ℕ → ZMod 3) (u : ℕ) : ℕ :=
  if u < 3 + nv then (x u).val
  else (cl[(u - (3 + nv)) / 4]?).elim 0 (fun t => (ext ((u - (3 + nv)) % 4) (x t.1) (x t.2.1) (x t.2.2)).val)

theorem fcol_lt (nv : ℕ) (cl : List (ℕ × ℕ × ℕ)) (x : ℕ → ZMod 3) (u : ℕ) : fcol nv cl x u < 3 := by
  unfold fcol
  split_ifs
  · exact ZMod.val_lt (n := 3) _
  · cases cl[(u - (3 + nv)) / 4]? with
    | none => simp
    | some t => exact ZMod.val_lt (n := 3) _

theorem fcol_low {nv : ℕ} {cl : List (ℕ × ℕ × ℕ)} {x : ℕ → ZMod 3} {u : ℕ} (hu : u < 3 + nv) :
    fcol nv cl x u = (x u).val := by
  unfold fcol; rw [if_pos hu]

theorem fcol_gad {nv : ℕ} {cl : List (ℕ × ℕ × ℕ)} {x : ℕ → ZMod 3} {u j i : ℕ} {t : ℕ × ℕ × ℕ}
    (hj : cl[j]? = some t) (hi : i < 4) (hu : u = 3 + nv + 4 * j + i) :
    fcol nv cl x u = (ext i (x t.1) (x t.2.1) (x t.2.2)).val := by
  subst hu
  unfold fcol
  rw [if_neg (by omega), show (3 + nv + 4 * j + i - (3 + nv)) / 4 = j by omega,
    show (3 + nv + 4 * j + i - (3 + nv)) % 4 = i by omega, hj]
  rfl

theorem aux (nv : ℕ) (cl : List (ℕ × ℕ × ℕ)) (m : ℕ)
    (hcl : ∀ t ∈ cl, t.1 < 3 + nv ∧ t.2.1 < 3 + nv ∧ t.2.2 < 3 + nv ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (hadj : ∀ u v : ℕ, u < 3 + nv + 4 * cl.length → v < 3 + nv + 4 * cl.length →
      (adj m u v = true ↔ (E nv cl u v ∨ E nv cl v u))) :
    threeCol (3 + nv + 4 * cl.length) m = true ↔
      ∃ x : ℕ → ZMod 3, x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 2 ∧ ∀ t ∈ cl, x t.1 + x t.2.1 + x t.2.2 = 0 := by
  rw [threeCol_iff]
  constructor
  · rintro ⟨f, hf, hprop⟩
    have adjE : ∀ u v, u < 3 + nv + 4 * cl.length → v < 3 + nv + 4 * cl.length → E nv cl u v →
        f u ≠ f v := fun u v hu hv h => hprop u v hu hv ((hadj u v hu hv).2 (Or.inl h))
    have d01 := adjE 0 1 (by omega) (by omega) (by unfold E; exact Or.inl ⟨by norm_num, by norm_num⟩)
    have d02 := adjE 0 2 (by omega) (by omega) (by unfold E; exact Or.inl ⟨by norm_num, by norm_num⟩)
    have d12 := adjE 1 2 (by omega) (by omega) (by unfold E; exact Or.inl ⟨by norm_num, by norm_num⟩)
    have xne : ∀ u v, u < 3 + nv + 4 * cl.length → v < 3 + nv + 4 * cl.length → E nv cl u v →
        sig (f 0) (f 1) (f u) ≠ sig (f 0) (f 1) (f v) :=
      fun u v hu hv h hx => adjE u v hu hv h (sigma_inj (hf 0) (hf 1) (hf 2) d01 d02 d12 (hf u) (hf v) hx)
    refine ⟨fun u => sig (f 0) (f 1) (f u), by simp [sig], by simp [sig, Ne.symm d01],
      by simp [sig, Ne.symm d02, Ne.symm d12], fun t ht => ?_⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ht
    have hjl : j < cl.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hj
      simp at hj
    obtain ⟨ha, hb, hc, -⟩ := hcl t ht
    exact gadget_sum (sig (f 0) (f 1) (f (t.1))) (sig (f 0) (f 1) (f (t.2.1))) (sig (f 0) (f 1) (f (t.2.2))) (sig (f 0) (f 1) (f (3 + nv + 4 * j))) (sig (f 0) (f 1) (f (4 + nv + 4 * j))) (sig (f 0) (f 1) (f (5 + nv + 4 * j))) (sig (f 0) (f 1) (f (6 + nv + 4 * j)))
      (xne (t.2.1) (3 + nv + 4 * j) (by omega) (by omega) (by unfold E; exact Or.inr ⟨j, t, hj, by simp⟩))
      (xne (t.2.2) (3 + nv + 4 * j) (by omega) (by omega) (by unfold E; exact Or.inr ⟨j, t, hj, by simp⟩))
      (xne (t.1) (4 + nv + 4 * j) (by omega) (by omega) (by unfold E; exact Or.inr ⟨j, t, hj, by simp⟩))
      (xne (t.2.2) (4 + nv + 4 * j) (by omega) (by omega) (by unfold E; exact Or.inr ⟨j, t, hj, by simp⟩))
      (xne (t.1) (5 + nv + 4 * j) (by omega) (by omega) (by unfold E; exact Or.inr ⟨j, t, hj, by simp⟩))
      (xne (t.2.1) (5 + nv + 4 * j) (by omega) (by omega) (by unfold E; exact Or.inr ⟨j, t, hj, by simp⟩))
      (xne (t.1) (6 + nv + 4 * j) (by omega) (by omega) (by unfold E; exact Or.inr ⟨j, t, hj, by simp⟩))
      (xne (t.2.1) (6 + nv + 4 * j) (by omega) (by omega) (by unfold E; exact Or.inr ⟨j, t, hj, by simp⟩))
      (xne (3 + nv + 4 * j) (4 + nv + 4 * j) (by omega) (by omega) (by unfold E; exact Or.inr ⟨j, t, hj, by simp⟩))
      (xne (3 + nv + 4 * j) (6 + nv + 4 * j) (by omega) (by omega) (by unfold E; exact Or.inr ⟨j, t, hj, by simp⟩))
      (xne (4 + nv + 4 * j) (5 + nv + 4 * j) (by omega) (by omega) (by unfold E; exact Or.inr ⟨j, t, hj, by simp⟩))
  · rintro ⟨x, hx0, hx1, hx2, hsum⟩
    have key : ∀ u v, E nv cl u v → fcol nv cl x u ≠ fcol nv cl x v := by
      intro u v h
      unfold E at h
      rcases h with ⟨huv, hv3⟩ | ⟨j, t, hj, hcase⟩
      · rw [fcol_low (by omega), fcol_low (by omega)]
        interval_cases v <;> interval_cases u <;> simp [hx0, hx1, hx2] <;> decide
      · have ht : t ∈ cl := List.mem_of_getElem? hj
        obtain ⟨ha, hb, hc, -⟩ := hcl t ht
        obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := gadget_ext _ _ _ (hsum t ht)
        have fa : fcol nv cl x t.1 = (x t.1).val := fcol_low ha
        have fb : fcol nv cl x t.2.1 = (x t.2.1).val := fcol_low hb
        have fc : fcol nv cl x t.2.2 = (x t.2.2).val := fcol_low hc
        have g0 : fcol nv cl x (3 + nv + 4 * j) = (ext 0 (x t.1) (x t.2.1) (x t.2.2)).val :=
          fcol_gad hj (by norm_num) (by omega)
        have g1 : fcol nv cl x (4 + nv + 4 * j) = (ext 1 (x t.1) (x t.2.1) (x t.2.2)).val :=
          fcol_gad hj (by norm_num) (by omega)
        have g2 : fcol nv cl x (5 + nv + 4 * j) = (ext 2 (x t.1) (x t.2.1) (x t.2.2)).val :=
          fcol_gad hj (by norm_num) (by omega)
        have g3 : fcol nv cl x (6 + nv + 4 * j) = (ext 3 (x t.1) (x t.2.1) (x t.2.2)).val :=
          fcol_gad hj (by norm_num) (by omega)
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [fb, g0]; exact fun h => n1 (ZMod.val_injective _ h)
        · rw [fc, g0]; exact fun h => n2 (ZMod.val_injective _ h)
        · rw [fa, g1]; exact fun h => n3 (ZMod.val_injective _ h)
        · rw [fc, g1]; exact fun h => n4 (ZMod.val_injective _ h)
        · rw [fa, g2]; exact fun h => n5 (ZMod.val_injective _ h)
        · rw [fb, g2]; exact fun h => n6 (ZMod.val_injective _ h)
        · rw [fa, g3]; exact fun h => n7 (ZMod.val_injective _ h)
        · rw [fb, g3]; exact fun h => n8 (ZMod.val_injective _ h)
        · rw [g0, g1]; exact fun h => n9 (ZMod.val_injective _ h)
        · rw [g0, g3]; exact fun h => n10 (ZMod.val_injective _ h)
        · rw [g1, g2]; exact fun h => n11 (ZMod.val_injective _ h)
    refine ⟨fcol nv cl x, fcol_lt nv cl x, fun u v hu hv huv => ?_⟩
    rcases (hadj u v hu hv).1 huv with h | h
    · exact key u v h
    · exact (key v u h).symm

end PEqualNP.Outside.L_lib_24814

theorem PEqualNP.Outside.L_lib_24814 : (
  ∀ (nv : ℕ) (cl : List (ℕ × ℕ × ℕ)) (m : ℕ),
    (∀ t ∈ cl, t.1 < 3 + nv ∧ t.2.1 < 3 + nv ∧ t.2.2 < 3 + nv ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) →
    let n : ℕ := 3 + nv + 4 * cl.length;
    let e : ℕ → ℕ → Prop := fun u v =>
      (u < v ∧ v < 3) ∨
      (∃ j : ℕ, ∃ t : ℕ × ℕ × ℕ, cl[j]? = some t ∧
        ((u = t.2.1 ∧ v = 3 + nv + 4 * j) ∨ (u = t.2.2 ∧ v = 3 + nv + 4 * j) ∨ (u = t.1 ∧ v = 4 + nv + 4 * j) ∨ (u = t.2.2 ∧ v = 4 + nv + 4 * j) ∨ (u = t.1 ∧ v = 5 + nv + 4 * j) ∨ (u = t.2.1 ∧ v = 5 + nv + 4 * j) ∨ (u = t.1 ∧ v = 6 + nv + 4 * j) ∨ (u = t.2.1 ∧ v = 6 + nv + 4 * j) ∨ (u = 3 + nv + 4 * j ∧ v = 4 + nv + 4 * j) ∨ (u = 3 + nv + 4 * j ∧ v = 6 + nv + 4 * j) ∨ (u = 4 + nv + 4 * j ∧ v = 5 + nv + 4 * j)));
    (∀ u v : ℕ, u < n → v < n → (PEqualNP.UniformTemplate.adj m u v = true ↔ (e u v ∨ e v u))) →
    (PEqualNP.UniformTemplate.threeCol n m = true ↔
      ∃ x : ℕ → ZMod 3, x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 2 ∧ ∀ t ∈ cl, x t.1 + x t.2.1 + x t.2.2 = 0)
  ) := by
  intro nv cl m hcl
  exact PEqualNP.Outside.L_lib_24814.aux nv cl m hcl
