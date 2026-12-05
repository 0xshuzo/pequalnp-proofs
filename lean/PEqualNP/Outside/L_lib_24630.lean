import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24630_aux

theorem cover : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool), 0 < n →
  (∀ u v, adj u v = adj v u) →
  (¬ ∃ f : Fin 4 → Fin n, ∀ i j, i ≠ j → adj (f i) (f j) = true) →
  ∃ r : Fin 3 → Fin n, ∀ v, ∃ i, adj v (r i) = false := by
  intro n adj hn hsym hno
  let r0 : Fin n := ⟨0, hn⟩
  by_cases h1 : ∃ r1, adj r0 r1 = true
  · obtain ⟨r1, h01⟩ := h1
    by_cases h2 : ∃ r2, adj r0 r2 = true ∧ adj r1 r2 = true
    · obtain ⟨r2, h02, h12⟩ := h2
      refine ⟨![r0, r1, r2], fun v => ?_⟩
      by_contra hv
      push_neg at hv
      have a0 : adj v r0 = true := by simpa using hv 0
      have a1 : adj v r1 = true := by simpa using hv 1
      have a2 : adj v r2 = true := by simpa using hv 2
      have b0 : adj r0 v = true := by rw [hsym]; exact a0
      have b1 : adj r1 v = true := by rw [hsym]; exact a1
      have b2 : adj r2 v = true := by rw [hsym]; exact a2
      have h10 : adj r1 r0 = true := by rw [hsym]; exact h01
      have h20 : adj r2 r0 = true := by rw [hsym]; exact h02
      have h21 : adj r2 r1 = true := by rw [hsym]; exact h12
      apply hno
      refine ⟨![r0, r1, r2, v], ?_⟩
      clear hno hv hsym
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · push_neg at h2
      refine ⟨![r0, r1, r1], fun v => ?_⟩
      by_cases hv0 : adj v r0 = true
      · by_cases hv1 : adj v r1 = true
        · exfalso
          have b0 : adj r0 v = true := by rw [hsym]; exact hv0
          have b1 : adj r1 v = true := by rw [hsym]; exact hv1
          exact h2 v b0 b1
        · exact ⟨1, by simpa using hv1⟩
      · exact ⟨0, by simpa using hv0⟩
  · push_neg at h1
    refine ⟨![r0, r0, r0], fun v => ⟨0, ?_⟩⟩
    have := h1 v
    rw [hsym] at this
    simpa using this

theorem colour : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (r : Fin 3 → Fin n),
  (∀ u v, adj u v = adj v u) →
  (∀ x y z, adj x y = false → adj y z = false → adj x z = false) →
  (∀ v, ∃ i, adj v (r i) = false) →
  ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v := by
  intro n adj r hsym htr hall
  have key : ∀ v, adj v (r (if adj v (r 0) = false then 0 else if adj v (r 1) = false then 1 else 2)) = false := by
    intro v
    obtain ⟨i, hi⟩ := hall v
    split_ifs with h0 h1
    · exact h0
    · exact h1
    · fin_cases i <;> simp_all
  refine ⟨fun v => if adj v (r 0) = false then 0 else if adj v (r 1) = false then 1 else 2, ?_⟩
  intro u v huv heq
  have h1 := key u
  have h2 := key v
  beta_reduce at heq
  rw [heq] at h1
  have h2' : adj (r (if adj v (r 0) = false then 0 else if adj v (r 1) = false then 1 else 2)) v = false := by
    rw [hsym]; exact h2
  have := htr _ _ _ h1 h2'
  rw [this] at huv
  exact Bool.false_ne_true huv

def add {n : ℕ} (adj : Fin n → Fin n → Bool) (a b : Fin n) : Fin n → Fin n → Bool :=
  fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else adj u v

def miss {n : ℕ} (adj : Fin n → Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => adj p.1 p.2 = false)).card

theorem add_sym {n : ℕ} (adj : Fin n → Fin n → Bool) (a b : Fin n)
    (hsym : ∀ u v, adj u v = adj v u) : ∀ u v, add adj a b u v = add adj a b v u := by
  intro u v
  unfold add
  by_cases h : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
  · have h' : (v = a ∧ u = b) ∨ (v = b ∧ u = a) := by tauto
    rw [if_pos h, if_pos h']
  · have h' : ¬ ((v = a ∧ u = b) ∨ (v = b ∧ u = a)) := by tauto
    rw [if_neg h, if_neg h', hsym]

theorem add_loop {n : ℕ} (adj : Fin n → Fin n → Bool) (a b : Fin n) (hab : a ≠ b)
    (hloop : ∀ u, adj u u = false) : ∀ u, add adj a b u u = false := by
  intro u
  unfold add
  have h : ¬ ((u = a ∧ u = b) ∨ (u = b ∧ u = a)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hab (h1.symm.trans h2)
    · exact hab (h2.symm.trans h1)
  rw [if_neg h]
  exact hloop u

theorem add_true {n : ℕ} (adj : Fin n → Fin n → Bool) (a b : Fin n) : add adj a b a b = true := by
  unfold add
  rw [if_pos (Or.inl ⟨rfl, rfl⟩)]

theorem add_ge {n : ℕ} (adj : Fin n → Fin n → Bool) (a b : Fin n) :
    ∀ u v, adj u v = true → add adj a b u v = true := by
  intro u v h
  unfold add
  split_ifs
  · rfl
  · exact h

theorem add_other {n : ℕ} (adj : Fin n → Fin n → Bool) (a b : Fin n) :
    ∀ u v, add adj a b u v = true → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) → adj u v = true := by
  intro u v h h1 h2
  unfold add at h
  have h3 : ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := by tauto
  rw [if_neg h3] at h
  exact h

theorem add_noncol {n : ℕ} (adj : Fin n → Fin n → Bool) (a b : Fin n)
    (hno : ¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) :
    ¬ ∃ c : Fin n → Fin 3, ∀ u v, add adj a b u v = true → c u ≠ c v := by
  rintro ⟨c, hc⟩
  exact hno ⟨c, fun u v h => hc u v (add_ge adj a b u v h)⟩

theorem add_miss {n : ℕ} (adj : Fin n → Fin n → Bool) (a b : Fin n) (hab : adj a b = false) :
    miss (add adj a b) < miss adj := by
  unfold miss
  apply Finset.card_lt_card
  have hsub : (Finset.univ.filter (fun p : Fin n × Fin n => add adj a b p.1 p.2 = false)) ⊆
      (Finset.univ.filter (fun p : Fin n × Fin n => adj p.1 p.2 = false)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    cases hq : adj p.1 p.2
    · rfl
    · rw [add_ge adj a b p.1 p.2 hq] at hp
      exact absurd hp (by decide)
  refine (Finset.ssubset_iff_of_subset hsub).2 ⟨(a, b), ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hab
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [add_true]
    decide

theorem main (C : (k : ℕ) → (Fin k → Fin k → Bool) → Prop)
  (hbase : ∀ (k : ℕ) (g : Fin k → Fin k → Bool), (∀ u v, g u v = g v u) → (∀ u, g u u = false) →
      (∃ f : Fin 4 → Fin k, ∀ i j, i ≠ j → g (f i) (f j) = true) → C k g)
  (hjoin : ∀ (n1 n2 m : ℕ) (adj1 : Fin n1 → Fin n1 → Bool) (adj2 : Fin n2 → Fin n2 → Bool)
      (adjH : Fin m → Fin m → Bool) (f1 : Fin n1 → Fin m) (f2 : Fin n2 → Fin m)
      (x1 y1 : Fin n1) (x2 y2 : Fin n2),
      C n1 adj1 → C n2 adj2 →
      (∀ u v, adjH u v = adjH v u) → (∀ u, adjH u u = false) →
      adj1 x1 y1 = true → adj2 x2 y2 = true → f1 x1 = f2 x2 →
      (∀ u v, adj1 u v = true → ¬ (u = x1 ∧ v = y1) → ¬ (u = y1 ∧ v = x1) → adjH (f1 u) (f1 v) = true) →
      (∀ u v, adj2 u v = true → ¬ (u = x2 ∧ v = y2) → ¬ (u = y2 ∧ v = x2) → adjH (f2 u) (f2 v) = true) →
      adjH (f1 y1) (f2 y2) = true →
      C m adjH)
  (n : ℕ) : ∀ (N : ℕ) (adj : Fin n → Fin n → Bool), miss adj = N →
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
    C n adj := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro adj hN hsym hloop hno
  by_cases htr : ∀ x y z, adj x y = false → adj y z = false → adj x z = false
  · apply hbase n adj hsym hloop
    by_contra h4
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        exact absurd ⟨fun x => x.elim0, fun u => u.elim0⟩ hno
      · exact h
    obtain ⟨r, hr⟩ := cover n adj hn hsym h4
    exact hno (colour n adj r hsym htr hr)
  · push_neg at htr
    obtain ⟨x, y, z, hxy, hyz, hxz⟩ := htr
    have hxz' : adj x z = true := by simpa using hxz
    have hxy_ne : x ≠ y := by
      rintro rfl
      rw [hyz] at hxz'
      exact Bool.false_ne_true hxz'
    have hyz_ne : y ≠ z := by
      rintro rfl
      rw [hxy] at hxz'
      exact Bool.false_ne_true hxz'
    have hyx : adj y x = false := by rw [hsym]; exact hxy
    have h1 : C n (add adj y x) :=
      ih _ (by rw [← hN]; exact add_miss adj y x hyx) _ rfl (add_sym adj y x hsym)
        (add_loop adj y x (Ne.symm hxy_ne) hloop) (add_noncol adj y x hno)
    have h2 : C n (add adj y z) :=
      ih _ (by rw [← hN]; exact add_miss adj y z hyz) _ rfl (add_sym adj y z hsym)
        (add_loop adj y z hyz_ne hloop) (add_noncol adj y z hno)
    exact hjoin n n n (add adj y x) (add adj y z) adj id id y x y z h1 h2 hsym hloop
      (add_true adj y x) (add_true adj y z) rfl
      (fun u v huv ha hb => add_other adj y x u v huv ha hb)
      (fun u v huv ha hb => add_other adj y z u v huv ha hb) hxz'

end PEqualNP.Outside.L_lib_24630_aux

theorem PEqualNP.Outside.L_lib_24630 :
∀ C : (k : ℕ) → (Fin k → Fin k → Bool) → Prop,
  (∀ (k : ℕ) (g : Fin k → Fin k → Bool), (∀ u v, g u v = g v u) → (∀ u, g u u = false) →
      (∃ f : Fin 4 → Fin k, ∀ i j, i ≠ j → g (f i) (f j) = true) → C k g) →
  (∀ (n1 n2 m : ℕ) (adj1 : Fin n1 → Fin n1 → Bool) (adj2 : Fin n2 → Fin n2 → Bool)
      (adjH : Fin m → Fin m → Bool) (f1 : Fin n1 → Fin m) (f2 : Fin n2 → Fin m)
      (x1 y1 : Fin n1) (x2 y2 : Fin n2),
      C n1 adj1 → C n2 adj2 →
      (∀ u v, adjH u v = adjH v u) → (∀ u, adjH u u = false) →
      adj1 x1 y1 = true → adj2 x2 y2 = true → f1 x1 = f2 x2 →
      (∀ u v, adj1 u v = true → ¬ (u = x1 ∧ v = y1) → ¬ (u = y1 ∧ v = x1) → adjH (f1 u) (f1 v) = true) →
      (∀ u v, adj2 u v = true → ¬ (u = x2 ∧ v = y2) → ¬ (u = y2 ∧ v = x2) → adjH (f2 u) (f2 v) = true) →
      adjH (f1 y1) (f2 y2) = true →
      C m adjH) →
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
    C n adj := by
  intro C hbase hjoin n adj hsym hloop hno
  exact PEqualNP.Outside.L_lib_24630_aux.main C hbase hjoin n _ adj rfl hsym hloop hno
