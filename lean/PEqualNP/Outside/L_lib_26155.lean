import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26155

def L_lib_26155_Sched (N : List (List ℕ)) (rk : ℕ → ℕ) (P Q : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, ((P (t + 1) ∈ N.getD (P t) [] ∧ Q (t + 1) = Q t ∧ rk (P t) ≤ rk (Q t)) ∨
            (Q (t + 1) ∈ N.getD (Q t) [] ∧ P (t + 1) = P t ∧ rk (Q t) ≤ rk (P t)))

theorem L_lib_26155_swap {N : List (List ℕ)} {rk P Q : ℕ → ℕ}
    (h : L_lib_26155_Sched N rk P Q) : L_lib_26155_Sched N rk Q P := fun t => (h t).symm

theorem L_lib_26155_step {N : List (List ℕ)} {rk P Q : ℕ → ℕ}
    (hrk : ∀ w y : ℕ, y ∈ N.getD w [] → y ≠ w → rk w < rk y)
    (h : L_lib_26155_Sched N rk P Q) (t : ℕ) :
    P (t + 1) = P t ∨ rk (P t) < rk (P (t + 1)) := by
  rcases h t with ⟨h1, -, -⟩ | ⟨-, h2, -⟩
  · by_cases he : P (t + 1) = P t
    · exact Or.inl he
    · exact Or.inr (hrk _ _ h1 he)
  · exact Or.inl h2

theorem L_lib_26155_mono {N : List (List ℕ)} {rk P Q : ℕ → ℕ}
    (hrk : ∀ w y : ℕ, y ∈ N.getD w [] → y ≠ w → rk w < rk y)
    (h : L_lib_26155_Sched N rk P Q) {s t : ℕ} (hst : s ≤ t) :
    P s = P t ∨ rk (P s) < rk (P t) := by
  induction t, hst using Nat.le_induction with
  | base => exact Or.inl rfl
  | succ t _ ih =>
    rcases L_lib_26155_step hrk h t with e | e
    · rw [e]; exact ih
    · rcases ih with ih | ih
      · right; rw [ih]; exact e
      · right; exact lt_trans ih e

theorem L_lib_26155_bound {N : List (List ℕ)} {rk P Q : ℕ → ℕ}
    (hN : ∀ w : ℕ, w < N.length → (N.getD w [] ≠ [] ∧ ∀ y : ℕ, y ∈ N.getD w [] → y < N.length))
    (h : L_lib_26155_Sched N rk P Q) (h0 : P 0 < N.length) : ∀ t, P t < N.length := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    rcases h t with ⟨h1, -, -⟩ | ⟨-, h2, -⟩
    · exact (hN _ ih).2 _ h1
    · rw [h2]; exact ih

theorem L_lib_26155_key1 {N : List (List ℕ)} {rk P Q : ℕ → ℕ}
    (hrk : ∀ w y : ℕ, y ∈ N.getD w [] → y ≠ w → rk w < rk y)
    (h : L_lib_26155_Sched N rk P Q) (hd : ∀ t, P t ≠ Q t)
    {s t : ℕ} (hst : s ≤ t) (he : P s = Q t) : False := by
  have hall : ∀ k, s + k ≤ t → P (s + k) = P s := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hτ : P (s + k) ≠ Q (s + k) := hd _
      rcases L_lib_26155_mono hrk (L_lib_26155_swap h) (show s + k ≤ t by omega) with m | m
      · exact absurd (by rw [ih', he, m]) hτ
      · rcases h (s + k) with ⟨-, -, h3⟩ | ⟨-, h2, -⟩
        · rw [ih', he] at h3; omega
        · rw [show s + (k + 1) = s + k + 1 by omega, h2, ih']
  have := hall (t - s) (by omega)
  rw [show s + (t - s) = t by omega] at this
  exact hd t (by rw [this, he])

theorem L_lib_26155_key {N : List (List ℕ)} {rk P Q : ℕ → ℕ}
    (hrk : ∀ w y : ℕ, y ∈ N.getD w [] → y ≠ w → rk w < rk y)
    (h : L_lib_26155_Sched N rk P Q) (hd : ∀ t, P t ≠ Q t) : ∀ s t, P s ≠ Q t := by
  intro s t he
  rcases le_total s t with hst | hst
  · exact L_lib_26155_key1 hrk h hd hst he
  · exact L_lib_26155_key1 hrk (L_lib_26155_swap h) (fun t e => hd t e.symm) hst he.symm

theorem L_lib_26155_const {N : List (List ℕ)} {rk P Q : ℕ → ℕ}
    (h : L_lib_26155_Sched N rk P Q) {t : ℕ}
    (ht : ∀ s, P s = P t → P (s + 1) ∉ N.getD (P t) []) : ∀ k, P (t + k) = P t := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases h (t + k) with ⟨h1, -, -⟩ | ⟨-, h2, -⟩
    · rw [ih] at h1; exact absurd h1 (ht _ ih)
    · rw [← add_assoc, h2, ih]

theorem L_lib_26155_term {N : List (List ℕ)} {rk P Q : ℕ → ℕ}
    (hrk : ∀ w y : ℕ, y ∈ N.getD w [] → y ≠ w → rk w < rk y)
    (h : L_lib_26155_Sched N rk P Q) {t : ℕ}
    (ht : ∀ s, P s = P t → P (s + 1) ∉ N.getD (P t) []) : ∀ s, rk (Q s) ≤ rk (P t) := by
  have hc := L_lib_26155_const h ht
  have hge : ∀ s, t ≤ s → rk (Q s) ≤ rk (P t) := by
    intro s hs
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
    rcases h (t + k) with ⟨h1, -, -⟩ | ⟨-, -, h3⟩
    · rw [hc k] at h1; exact absurd h1 (ht _ (hc k))
    · rw [hc k] at h3; exact h3
  intro s
  rcases le_total t s with hs | hs
  · exact hge s hs
  · have := hge t le_rfl
    rcases L_lib_26155_mono hrk (L_lib_26155_swap h) hs with m | m
    · rw [m]; exact this
    · omega

theorem L_lib_26155_both {N : List (List ℕ)} {rk P Q : ℕ → ℕ}
    (h : L_lib_26155_Sched N rk P Q) {t t' : ℕ}
    (ht : ∀ s, P s = P t → P (s + 1) ∉ N.getD (P t) [])
    (ht' : ∀ s, Q s = Q t' → Q (s + 1) ∉ N.getD (Q t') []) : False := by
  have e1 := L_lib_26155_const h ht t'
  have e2 := L_lib_26155_const (L_lib_26155_swap h) ht' t
  rw [add_comm] at e2
  rcases h (t + t') with ⟨h1, -, -⟩ | ⟨h1, -, -⟩
  · rw [e1] at h1; exact ht _ e1 h1
  · rw [e2] at h1; exact ht' _ e2 h1

theorem L_lib_26155_closeA {N : List (List ℕ)} {rk P Q : ℕ → ℕ}
    (hN : ∀ w : ℕ, w < N.length → (N.getD w [] ≠ [] ∧ ∀ y : ℕ, y ∈ N.getD w [] → y < N.length))
    (hrk : ∀ w y : ℕ, y ∈ N.getD w [] → y ≠ w → rk w < rk y)
    (h : L_lib_26155_Sched N rk P Q) (hb : ∀ t, P t < N.length) :
    ∀ x, ((∃ t, P t = x) ∨ (x < N.length ∧ ∀ s, rk (Q s) < rk x)) →
      ∃ y ∈ N.getD x [], ((∃ t, P t = y) ∨ (y < N.length ∧ ∀ s, rk (Q s) < rk y)) := by
  intro x hx
  rcases hx with ⟨t, rfl⟩ | ⟨hxl, hxr⟩
  · by_cases hs : ∃ s, P s = P t ∧ P (s + 1) ∈ N.getD (P t) []
    · obtain ⟨s, -, hs2⟩ := hs
      exact ⟨P (s + 1), hs2, Or.inl ⟨s + 1, rfl⟩⟩
    · push Not at hs
      have hq := L_lib_26155_term hrk h hs
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (hN _ (hb t)).1
      refine ⟨y, hy, ?_⟩
      by_cases hyx : y = P t
      · exact Or.inl ⟨t, hyx.symm⟩
      · right
        refine ⟨(hN _ (hb t)).2 _ hy, fun s => ?_⟩
        have := hrk _ _ hy hyx
        have := hq s
        omega
  · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (hN _ hxl).1
    refine ⟨y, hy, Or.inr ⟨(hN _ hxl).2 _ hy, fun s => ?_⟩⟩
    have := hxr s
    by_cases hyx : y = x
    · subst hyx; exact this
    · have := hrk _ _ hy hyx; omega

theorem L_lib_26155_walk (N : List (List ℕ)) (S : ℕ → Prop)
    (hS : ∀ x, S x → ∃ y ∈ N.getD x [], S y) (u : ℕ) (hu : S u) :
    ∃ p : ℕ → ℕ, p 0 = u ∧ (∀ i, p (i + 1) ∈ N.getD (p i) []) ∧ ∀ i, S (p i) := by
  let f : {x // S x} → {x // S x} := fun x =>
    ⟨Classical.choose (hS x.1 x.2), (Classical.choose_spec (hS x.1 x.2)).2⟩
  refine ⟨fun i => (f^[i] ⟨u, hu⟩).1, rfl, fun i => ?_, fun i => (f^[i] ⟨u, hu⟩).2⟩
  show (f^[i + 1] ⟨u, hu⟩).1 ∈ N.getD (f^[i] ⟨u, hu⟩).1 []
  rw [Function.iterate_succ_apply']
  exact (Classical.choose_spec (hS _ (f^[i] ⟨u, hu⟩).2)).1

def L_lib_26155_st (rk : ℕ → ℕ) (p q : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 =>
    if rk (p (L_lib_26155_st rk p q t).1) ≤ rk (q (L_lib_26155_st rk p q t).2) then
      ((L_lib_26155_st rk p q t).1 + 1, (L_lib_26155_st rk p q t).2)
    else ((L_lib_26155_st rk p q t).1, (L_lib_26155_st rk p q t).2 + 1)

end PEqualNP.Outside.L_lib_26155

theorem PEqualNP.Outside.L_lib_26155 : ∀ (N : List (List ℕ)) (u v : ℕ) (rk : ℕ → ℕ),
  (∀ w : ℕ, w < N.length → (N.getD w [] ≠ [] ∧ ∀ y : ℕ, y ∈ N.getD w [] → y < N.length)) →
  u < N.length → v < N.length →
  (∀ w y : ℕ, y ∈ N.getD w [] → y ≠ w → rk w < rk y) →
  ((∃ p q : ℕ → ℕ, p 0 = u ∧ q 0 = v ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) ↔
   (∃ P Q : ℕ → ℕ, P 0 = u ∧ Q 0 = v ∧ (∀ t : ℕ, P t ≠ Q t) ∧
      (∀ t : ℕ, ((P (t + 1) ∈ N.getD (P t) [] ∧ Q (t + 1) = Q t ∧ rk (P t) ≤ rk (Q t)) ∨
                 (Q (t + 1) ∈ N.getD (Q t) [] ∧ P (t + 1) = P t ∧ rk (Q t) ≤ rk (P t)))))) := by
  intro N u v rk hN hu hv hrk
  constructor
  · rintro ⟨p, q, hp0, hq0, hpq, hd⟩
    refine ⟨fun t => p (L_lib_26155.L_lib_26155_st rk p q t).1, fun t => q (L_lib_26155.L_lib_26155_st rk p q t).2,
      by simp [L_lib_26155.L_lib_26155_st, hp0], by simp [L_lib_26155.L_lib_26155_st, hq0], fun t => hd _ _, fun t => ?_⟩
    dsimp only
    by_cases hle : rk (p (L_lib_26155.L_lib_26155_st rk p q t).1) ≤ rk (q (L_lib_26155.L_lib_26155_st rk p q t).2)
    · have e : L_lib_26155.L_lib_26155_st rk p q (t + 1) =
          ((L_lib_26155.L_lib_26155_st rk p q t).1 + 1, (L_lib_26155.L_lib_26155_st rk p q t).2) := by
        rw [L_lib_26155.L_lib_26155_st, if_pos hle]
      rw [e]
      exact Or.inl ⟨(hpq _).1, rfl, hle⟩
    · have e : L_lib_26155.L_lib_26155_st rk p q (t + 1) =
          ((L_lib_26155.L_lib_26155_st rk p q t).1, (L_lib_26155.L_lib_26155_st rk p q t).2 + 1) := by
        rw [L_lib_26155.L_lib_26155_st, if_neg hle]
      rw [e]
      exact Or.inr ⟨(hpq _).2, rfl, by omega⟩
  · rintro ⟨P, Q, hP0, hQ0, hd, hs⟩
    have h : L_lib_26155.L_lib_26155_Sched N rk P Q := hs
    have h' := L_lib_26155.L_lib_26155_swap h
    have hbP := L_lib_26155.L_lib_26155_bound hN h (hP0 ▸ hu)
    have hbQ := L_lib_26155.L_lib_26155_bound hN h' (hQ0 ▸ hv)
    have hkey : ∀ s t, P s ≠ Q t := L_lib_26155.L_lib_26155_key hrk h hd
    by_cases hT : ∃ t, ∀ s, P s = P t → P (s + 1) ∉ N.getD (P t) []
    · obtain ⟨t0, ht0⟩ := hT
      have hQc : ∀ x, (∃ t, Q t = x) → ∃ y ∈ N.getD x [], ∃ t, Q t = y := by
        rintro x ⟨t, rfl⟩
        by_cases hs2 : ∃ s, Q s = Q t ∧ Q (s + 1) ∈ N.getD (Q t) []
        · obtain ⟨s, -, hs3⟩ := hs2
          exact ⟨Q (s + 1), hs3, s + 1, rfl⟩
        · push Not at hs2
          exact (L_lib_26155.L_lib_26155_both h ht0 hs2).elim
      obtain ⟨p, hp0, hp, hpA⟩ := L_lib_26155.L_lib_26155_walk N _ (L_lib_26155.L_lib_26155_closeA hN hrk h hbP) u
        (Or.inl ⟨0, hP0⟩)
      obtain ⟨q, hq0, hq, hqB⟩ := L_lib_26155.L_lib_26155_walk N _ hQc v ⟨0, hQ0⟩
      refine ⟨p, q, hp0, hq0, fun i => ⟨hp i, hq i⟩, fun i j e => ?_⟩
      obtain ⟨t', ht'⟩ := hqB j
      rcases hpA i with ⟨t, ht⟩ | ⟨-, hr⟩
      · exact hkey t t' (by rw [ht, ht', e])
      · have := hr t'
        rw [ht', ← e] at this
        exact lt_irrefl _ this
    · push Not at hT
      have hPc : ∀ x, (∃ t, P t = x) → ∃ y ∈ N.getD x [], ∃ t, P t = y := by
        rintro x ⟨t, rfl⟩
        obtain ⟨s, -, hs3⟩ := hT t
        exact ⟨P (s + 1), hs3, s + 1, rfl⟩
      obtain ⟨p, hp0, hp, hpA⟩ := L_lib_26155.L_lib_26155_walk N _ hPc u ⟨0, hP0⟩
      obtain ⟨q, hq0, hq, hqB⟩ := L_lib_26155.L_lib_26155_walk N _ (L_lib_26155.L_lib_26155_closeA hN hrk h' hbQ) v
        (Or.inl ⟨0, hQ0⟩)
      refine ⟨p, q, hp0, hq0, fun i => ⟨hp i, hq i⟩, fun i j e => ?_⟩
      obtain ⟨t, ht⟩ := hpA i
      rcases hqB j with ⟨t', ht'⟩ | ⟨-, hr⟩
      · exact hkey t t' (by rw [ht, ht', e])
      · have := hr t
        rw [ht, e] at this
        exact lt_irrefl _ this

