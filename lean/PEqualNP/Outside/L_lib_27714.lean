import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27714_aux

def g (x : ZMod 3) : ℤ := if x = 0 then 0 else if x = 1 then 1 else -1

theorem g_cast : ∀ x : ZMod 3, ((g x : ℤ) : ZMod 3) = x := by decide

theorem g_neg : ∀ x : ZMod 3, g (-x) = - g x := by decide

theorem g_pm : ∀ x : ZMod 3, x ≠ 0 → g x = 1 ∨ g x = -1 := by decide

theorem fwd (E : List (ℕ × ℕ)) (col : ℕ → ZMod 3) (h : ∀ e ∈ E, col e.1 ≠ col e.2) :
    ∃ d : ℕ → ℕ → ℤ,
      (∀ e ∈ E, (d e.1 e.2 = 1 ∨ d e.1 e.2 = -1) ∧ d e.2 e.1 = - d e.1 e.2) ∧
      ∀ (n : ℕ) (p : ℕ → ℕ), p n = p 0 →
        (∀ i : ℕ, i < n → ((p i, p (i + 1)) ∈ E ∨ (p (i + 1), p i) ∈ E)) →
        (3 : ℤ) ∣ Finset.sum (Finset.range n) (fun i => d (p i) (p (i + 1))) := by
  refine ⟨fun u v => g (col v - col u), fun e he => ⟨g_pm _ ?_, ?_⟩, fun n p hc _ => ?_⟩
  · intro h0
    exact h e he (sub_eq_zero.mp h0).symm
  · simp only
    rw [← g_neg, neg_sub]
  · have key : ((Finset.sum (Finset.range n) (fun i => g (col (p (i + 1)) - col (p i))) : ℤ) : ZMod 3) = 0 := by
      push_cast
      simp only [g_cast]
      rw [Finset.sum_range_sub (fun i => col (p i)) n, hc, sub_self]
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp key
    exact_mod_cast this

def adj (E : List (ℕ × ℕ)) (x y : ℕ) : Prop := (x, y) ∈ E ∨ (y, x) ∈ E

theorem adj_symm {E : List (ℕ × ℕ)} {x y : ℕ} (h : adj E x y) : adj E y x := h.symm

def W (E : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  ∃ n : ℕ, ∃ p : ℕ → ℕ, p 0 = u ∧ p n = v ∧ ∀ i < n, adj E (p i) (p (i + 1))

theorem snoc {E : List (ℕ × ℕ)} {u a b : ℕ} (h : W E u a) (hab : adj E a b) : W E u b := by
  obtain ⟨n, p, h0, hn, hs⟩ := h
  refine ⟨n + 1, fun i => if i ≤ n then p i else b, by simp [h0], by simp, fun i hi => ?_⟩
  by_cases hin : i < n
  · simp only [hin.le, (show i + 1 ≤ n by omega), ite_true]
    exact hs i hin
  · have : i = n := by omega
    subst this
    simp only [le_refl, ite_true, show ¬ (i + 1 ≤ i) by omega, ite_false, hn]
    exact hab

theorem anti {E : List (ℕ × ℕ)} {d : ℕ → ℕ → ℤ}
    (hd : ∀ e ∈ E, (d e.1 e.2 = 1 ∨ d e.1 e.2 = -1) ∧ d e.2 e.1 = - d e.1 e.2)
    {x y : ℕ} (h : adj E x y) : d y x = - d x y := by
  rcases h with h | h
  · exact (hd _ h).2
  · have := (hd _ h).2
    simp only at this
    linarith

theorem bwd (E : List (ℕ × ℕ)) (d : ℕ → ℕ → ℤ)
    (hd : ∀ e ∈ E, (d e.1 e.2 = 1 ∨ d e.1 e.2 = -1) ∧ d e.2 e.1 = - d e.1 e.2)
    (hc : ∀ (n : ℕ) (p : ℕ → ℕ), p n = p 0 →
      (∀ i : ℕ, i < n → ((p i, p (i + 1)) ∈ E ∨ (p (i + 1), p i) ∈ E)) →
      (3 : ℤ) ∣ Finset.sum (Finset.range n) (fun i => d (p i) (p (i + 1)))) :
    ∃ col : ℕ → ZMod 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  classical
  have hW : ∀ v, ∃ u, W E u v := fun v =>
    ⟨v, 0, fun _ => v, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  have hroot : ∀ v, W E (Nat.find (hW v)) v := fun v => Nat.find_spec (hW v)
  have hroot' := hroot
  choose N P hP0 hPn hPs using hroot'
  refine ⟨fun v => ((Finset.sum (Finset.range (N v)) (fun i => d (P v i) (P v (i + 1))) : ℤ) : ZMod 3),
    fun e he => ?_⟩
  obtain ⟨a, b⟩ := e
  simp only
  have hab : adj E a b := Or.inl he
  have r1 : Nat.find (hW a) ≤ Nat.find (hW b) := Nat.find_min' (hW a) (snoc (hroot b) (adj_symm hab))
  have r2 : Nat.find (hW b) ≤ Nat.find (hW a) := Nat.find_min' (hW b) (snoc (hroot a) hab)
  have rr : Nat.find (hW a) = Nat.find (hW b) := le_antisymm r1 r2
  set na := N a
  set nb := N b
  set pa := P a
  set pb := P b
  let w : ℕ → ℕ := fun i => if i ≤ na then pa i else pb (na + 1 + nb - i)
  have hclosed : w (na + 1 + nb) = w 0 := by
    simp only [w, show ¬ (na + 1 + nb ≤ na) by omega, ite_false, Nat.sub_self, Nat.zero_le, ite_true]
    show P b 0 = P a 0
    rw [hP0, hP0]
    exact rr.symm
  have hstep : ∀ i, i < na + 1 + nb → ((w i, w (i + 1)) ∈ E ∨ (w (i + 1), w i) ∈ E) := by
    intro i hi
    show adj E (w i) (w (i + 1))
    by_cases h1 : i < na
    · simp only [w, h1.le, (show i + 1 ≤ na by omega), ite_true]
      exact hPs a i h1
    · by_cases h2 : i = na
      · subst h2
        simp only [w, le_refl, ite_true, show ¬ (na + 1 ≤ na) by omega, ite_false,
          show na + 1 + nb - (na + 1) = nb by omega]
        rw [show pa na = a from hPn a, show pb nb = b from hPn b]
        exact hab
      · simp only [w, show ¬ (i ≤ na) by omega, show ¬ (i + 1 ≤ na) by omega, ite_false]
        have hk := hPs b (na + nb - i) (by omega)
        rw [show na + nb - i + 1 = na + 1 + nb - i by omega,
          show na + nb - i = na + 1 + nb - (i + 1) by omega] at hk
        exact adj_symm hk
  have h3 := hc (na + 1 + nb) w hclosed hstep
  have split : Finset.sum (Finset.range (na + 1 + nb)) (fun i => d (w i) (w (i + 1))) =
      Finset.sum (Finset.range na) (fun i => d (pa i) (pa (i + 1))) + d a b -
      Finset.sum (Finset.range nb) (fun i => d (pb i) (pb (i + 1))) := by
    rw [Finset.sum_range_add, Finset.sum_range_succ]
    have e1 : Finset.sum (Finset.range na) (fun i => d (w i) (w (i + 1))) =
        Finset.sum (Finset.range na) (fun i => d (pa i) (pa (i + 1))) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      simp only [w, hi.le, (show i + 1 ≤ na by omega), ite_true]
    have e2 : d (w na) (w (na + 1)) = d a b := by
      simp only [w, le_refl, ite_true, show ¬ (na + 1 ≤ na) by omega, ite_false,
        show na + 1 + nb - (na + 1) = nb by omega]
      rw [show pa na = a from hPn a, show pb nb = b from hPn b]
    have e3 : Finset.sum (Finset.range nb) (fun j => d (w (na + 1 + j)) (w (na + 1 + j + 1))) =
        - Finset.sum (Finset.range nb) (fun i => d (pb i) (pb (i + 1))) := by
      rw [← Finset.sum_range_reflect, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      simp only [w, show ¬ (na + 1 + (nb - 1 - j) ≤ na) by omega,
        show ¬ (na + 1 + (nb - 1 - j) + 1 ≤ na) by omega, ite_false,
        show na + 1 + nb - (na + 1 + (nb - 1 - j)) = j + 1 by omega,
        show na + 1 + nb - (na + 1 + (nb - 1 - j) + 1) = j by omega]
      exact anti hd (hPs b j hj)
    rw [e1, e2, e3]
    ring
  rw [split] at h3
  intro hcol
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (by exact_mod_cast h3)
  push_cast at hz
  have hdab : ((d a b : ℤ) : ZMod 3) = 0 := by
    have : ((Finset.sum (Finset.range na) (fun i => d (pa i) (pa (i + 1))) : ℤ) : ZMod 3) =
        ((Finset.sum (Finset.range nb) (fun i => d (pb i) (pb (i + 1))) : ℤ) : ZMod 3) := by
      exact hcol
    push_cast at this
    rw [this] at hz
    simpa using hz
  rcases (hd (a, b) he).1 with h1 | h1
  · rw [h1] at hdab
    exact absurd hdab (by decide)
  · rw [h1] at hdab
    exact absurd hdab (by decide)

end PEqualNP.Outside.L_lib_27714_aux

theorem PEqualNP.Outside.L_lib_27714 :
    ∀ (E : List (ℕ × ℕ)),
      (∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) ↔
      ∃ d : ℕ → ℕ → ℤ,
        (∀ e ∈ E, (d e.1 e.2 = 1 ∨ d e.1 e.2 = -1) ∧ d e.2 e.1 = - d e.1 e.2) ∧
        ∀ (n : ℕ) (p : ℕ → ℕ), p n = p 0 →
          (∀ i : ℕ, i < n → ((p i, p (i + 1)) ∈ E ∨ (p (i + 1), p i) ∈ E)) →
          (3 : ℤ) ∣ Finset.sum (Finset.range n) (fun i => d (p i) (p (i + 1))) := by
  intro E
  constructor
  · rintro ⟨col, h⟩
    exact PEqualNP.Outside.L_lib_27714_aux.fwd E (fun v => (col v : ZMod 3)) h
  · rintro ⟨d, hd, hc⟩
    obtain ⟨col, h⟩ := PEqualNP.Outside.L_lib_27714_aux.bwd E d hd hc
    exact ⟨fun v => (col v : Fin 3), h⟩
