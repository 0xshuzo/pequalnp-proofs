import Mathlib
import PEqualNP.Defs

open PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_171479

def adj {n : ℕ} (x y : Fin n → Bool) : Prop := (Finset.univ.filter fun i => x i ≠ y i).card = 1

instance {n : ℕ} : DecidableRel (@adj n) := fun x y => by unfold adj; infer_instance

def edges {n : ℕ} (A B : Finset (Fin n → Bool)) : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
  (A ×ˢ B).filter fun p => adj p.1 p.2

theorem adj_other {n : ℕ} {x y : Fin n → Bool} {i : Fin n} (h : adj x y) (hi : x i ≠ y i) :
    ∀ j, j ≠ i → x j = y j := by
  intro j hj
  by_contra hne
  have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ.filter fun k => x k ≠ y k := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [hi, hne]
  have := Finset.card_le_card hsub
  rw [Finset.card_pair (Ne.symm hj)] at this
  unfold adj at h
  omega

theorem flip_of_ne {a b : Bool} (h : a ≠ b) : b = !a := by cases a <;> cases b <;> simp_all

theorem cs_step (e1 e2 L1 L2 a b1 b2 : ℕ) (h1 : e1 ^ 2 ≤ L1 * a * b1) (h2 : e2 ^ 2 ≤ L2 * a * b2) :
    (e1 + e2) ^ 2 ≤ (L1 + L2) * a * (b1 + b2) := by
  have hpq : 4 * (L1 * b2) * (L2 * b1) ≤ (L1 * b2 + L2 * b1) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((L1 * b2 : ℤ) - L2 * b1)]
  have hsq : (2 * e1 * e2) ^ 2 ≤ ((L1 * b2 + L2 * b1) * a) ^ 2 := by
    calc (2 * e1 * e2) ^ 2 = 4 * e1 ^ 2 * e2 ^ 2 := by ring
      _ ≤ 4 * (L1 * a * b1) * (L2 * a * b2) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
      _ = 4 * (L1 * b2) * (L2 * b1) * a ^ 2 := by ring
      _ ≤ (L1 * b2 + L2 * b1) ^ 2 * a ^ 2 := Nat.mul_le_mul_right _ hpq
      _ = ((L1 * b2 + L2 * b1) * a) ^ 2 := by ring
  have hmid : 2 * e1 * e2 ≤ (L1 * b2 + L2 * b1) * a := by
    by_contra hlt
    have hgt : (L1 * b2 + L2 * b1) * a < 2 * e1 * e2 := by omega
    have : ((L1 * b2 + L2 * b1) * a) ^ 2 < (2 * e1 * e2) ^ 2 := Nat.pow_lt_pow_left hgt (by omega)
    omega
  nlinarith

theorem edges_split_right {n : ℕ} (A B : Finset (Fin n → Bool)) (q : (Fin n → Bool) → Prop) [DecidablePred q] :
    (edges A B).card = (edges A (B.filter q)).card + (edges A (B.filter fun y => ¬ q y)).card := by
  rw [← Finset.card_filter_add_card_filter_not (fun p : (Fin n → Bool) × (Fin n → Bool) => q p.2)]
  congr 2
  · ext ⟨x, y⟩; simp [edges, Finset.mem_product]; tauto
  · ext ⟨x, y⟩; simp [edges, Finset.mem_product]; tauto

theorem edges_split_left {n : ℕ} (A B : Finset (Fin n → Bool)) (q : (Fin n → Bool) → Prop) [DecidablePred q] :
    (edges A B).card = (edges (A.filter q) B).card + (edges (A.filter fun y => ¬ q y) B).card := by
  rw [← Finset.card_filter_add_card_filter_not (fun p : (Fin n → Bool) × (Fin n → Bool) => q p.1)]
  congr 2
  · ext ⟨x, y⟩; simp [edges, Finset.mem_product]; tauto
  · ext ⟨x, y⟩; simp [edges, Finset.mem_product]; tauto

theorem khr {n : ℕ} (φ : DMFormula n) : ∀ A B : Finset (Fin n → Bool),
    (∀ x ∈ A, φ.eval x = true) → (∀ y ∈ B, φ.eval y = false) →
    (edges A B).card ^ 2 ≤ φ.leaves * A.card * B.card := by
  induction φ with
  | lit i c =>
    intro A B hA hB
    have hd : ∀ p ∈ edges A B, p.1 i ≠ p.2 i := by
      intro p hp heq
      obtain ⟨hpAB, -⟩ := Finset.mem_filter.1 hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hpAB
      have e1 := hA _ h1
      have e2 := hB _ h2
      simp only [DMFormula.eval] at e1 e2
      rw [heq] at e1; rw [e1] at e2; exact Bool.false_ne_true e2.symm
    have hdet : ∀ p ∈ edges A B, p.2 = Function.update p.1 i (!p.1 i) := by
      intro p hp
      have hadj := (Finset.mem_filter.1 hp).2
      funext j
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact flip_of_ne (hd p hp)
      · rw [Function.update_of_ne hj]; exact (adj_other hadj (hd p hp) j hj).symm
    have hdet' : ∀ p ∈ edges A B, p.1 = Function.update p.2 i (!p.2 i) := by
      intro p hp
      have hadj := (Finset.mem_filter.1 hp).2
      funext j
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact flip_of_ne (Ne.symm (hd p hp))
      · rw [Function.update_of_ne hj]; exact adj_other hadj (hd p hp) j hj
    have hleA : (edges A B).card ≤ A.card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro p hp; exact (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1
      · intro p hp q hq e
        have e' : p.1 = q.1 := e
        exact Prod.ext e' (by rw [hdet p hp, hdet q hq, e'])
    have hleB : (edges A B).card ≤ B.card := by
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro p hp; exact (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).2
      · intro p hp q hq e
        have e' : p.2 = q.2 := e
        exact Prod.ext (by rw [hdet' p hp, hdet' q hq, e']) e'
    simp only [DMFormula.leaves, one_mul]
    rw [sq]
    exact Nat.mul_le_mul hleA hleB
  | and φ ψ ih1 ih2 =>
    intro A B hA hB
    rw [edges_split_right A B (fun y => φ.eval y = false)]
    have hb := Finset.card_filter_add_card_filter_not (s := B) (fun y => φ.eval y = false)
    have i1 := ih1 A (B.filter fun y => φ.eval y = false)
      (fun x hx => by have := hA x hx; simp only [DMFormula.eval, Bool.and_eq_true] at this; exact this.1)
      (fun y hy => (Finset.mem_filter.1 hy).2)
    have i2 := ih2 A (B.filter fun y => ¬ φ.eval y = false)
      (fun x hx => by have := hA x hx; simp only [DMFormula.eval, Bool.and_eq_true] at this; exact this.2)
      (fun y hy => by
        obtain ⟨hyB, hy1⟩ := Finset.mem_filter.1 hy
        have := hB y hyB
        simp only [DMFormula.eval] at this
        have h1 : φ.eval y = true := by simpa using hy1
        rw [h1] at this; simpa using this)
    simp only [DMFormula.leaves]
    rw [← hb]
    exact cs_step _ _ _ _ _ _ _ i1 i2
  | or φ ψ ih1 ih2 =>
    intro A B hA hB
    rw [edges_split_left A B (fun x => φ.eval x = true)]
    have ha := Finset.card_filter_add_card_filter_not (s := A) (fun x => φ.eval x = true)
    have i1 := ih1 (A.filter fun x => φ.eval x = true) B
      (fun x hx => (Finset.mem_filter.1 hx).2)
      (fun y hy => by have := hB y hy; simp only [DMFormula.eval, Bool.or_eq_false_iff] at this; exact this.1)
    have i2 := ih2 (A.filter fun x => ¬ φ.eval x = true) B
      (fun x hx => by
        obtain ⟨hxA, hx1⟩ := Finset.mem_filter.1 hx
        have := hA x hxA
        simp only [DMFormula.eval] at this
        have h1 : φ.eval x = false := by simpa using hx1
        rw [h1] at this; simpa using this)
      (fun y hy => by have := hB y hy; simp only [DMFormula.eval, Bool.or_eq_false_iff] at this; exact this.2)
    simp only [DMFormula.leaves]
    rw [← ha]
    have := cs_step _ _ _ _ _ _ _ (by rw [mul_right_comm] at i1; exact i1) (by rw [mul_right_comm] at i2; exact i2)
    rw [mul_right_comm]; exact this

theorem edges_card_left {n : ℕ} (A B : Finset (Fin n → Bool)) :
    (edges A B).card = ∑ x ∈ A, (B.filter fun y => adj x y).card := by
  unfold edges
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.card_filter]

theorem edges_card_right {n : ℕ} (A B : Finset (Fin n → Bool)) :
    (edges A B).card = ∑ y ∈ B, (A.filter fun x => adj x y).card := by
  unfold edges
  rw [Finset.card_filter, Finset.sum_product_right]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.card_filter]

theorem khr_deg {n s a b : ℕ} {f : (Fin n → Bool) → Bool} {A B : Finset (Fin n → Bool)}
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hA : ∀ x ∈ A, f x = true) (hB : ∀ y ∈ B, f y = false)
    (ha : ∀ x ∈ A, a ≤ (B.filter fun y => adj x y).card) (hb : ∀ y ∈ B, b ≤ (A.filter fun x => adj x y).card)
    (h : HasLeafSize n f s) : a * b ≤ s := by
  obtain ⟨φ, hφs, hφ⟩ := h
  have hk := khr φ A B (fun x hx => (hφ x).trans (hA x hx)) (fun y hy => (hφ y).trans (hB y hy))
  have e1 : a * A.card ≤ (edges A B).card := by
    rw [edges_card_left]
    calc a * A.card = ∑ _x ∈ A, a := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum ha
  have e2 : b * B.card ≤ (edges A B).card := by
    rw [edges_card_right]
    calc b * B.card = ∑ _y ∈ B, b := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum hb
  have hApos := hAne.card_pos
  have hBpos := hBne.card_pos
  have hmul : a * b * (A.card * B.card) ≤ φ.leaves * (A.card * B.card) := by
    calc a * b * (A.card * B.card) = (a * A.card) * (b * B.card) := by ring
      _ ≤ (edges A B).card * (edges A B).card := Nat.mul_le_mul e1 e2
      _ = (edges A B).card ^ 2 := by ring
      _ ≤ φ.leaves * A.card * B.card := hk
      _ = φ.leaves * (A.card * B.card) := by ring
  exact le_trans (Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hApos hBpos)) hφs

theorem adj_flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) : adj x (Function.update x i (!x i)) := by
  unfold adj
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  by_cases hj : j = i
  · subst hj; simp
  · rw [Function.update_of_ne hj]; simp [hj]

def tri (v : ℕ) : ℕ := v * (v - 1) / 2

theorem tri_succ (v : ℕ) : tri (v + 1) = tri v + v := by
  unfold tri
  cases v with
  | zero => rfl
  | succ w =>
    simp only [Nat.add_sub_cancel]
    have : (w + 1 + 1) * (w + 1) = (w + 1) * w + 2 * (w + 1) := by ring
    rw [this, Nat.add_mul_div_left _ _ (by norm_num)]

theorem tri_mono {v w : ℕ} (h : v ≤ w) : tri v ≤ tri w :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem idx_lt {u v n : ℕ} (h1 : u < v) (h2 : v < n) : tri v + u < tri n := by
  have := tri_succ v
  have := tri_mono (show v + 1 ≤ n by omega)
  omega

theorem idx_inj {u v u' v' : ℕ} (h1 : u < v) (h2 : u' < v') (h : tri v + u = tri v' + u') :
    u = u' ∧ v = v' := by
  rcases Nat.lt_trichotomy v v' with hlt | heq | hgt
  · have := tri_succ v
    have := tri_mono (show v + 1 ≤ v' by omega)
    omega
  · subst heq; omega
  · have := tri_succ v'
    have := tri_mono (show v' + 1 ≤ v by omega)
    omega

def g {n : ℕ} (x : Fin (tri n) → Bool) (u v : ℕ) : Bool :=
  (List.ofFn x).getD (tri v + u) false

theorem g_eq {n : ℕ} (x : Fin (tri n) → Bool) (u v : ℕ) (h : tri v + u < tri n) :
    g x u v = x ⟨tri v + u, h⟩ := by
  simp [g, List.getD_eq_getElem?_getD, h]

def Ms {n : ℕ} (x : Fin (tri n) → Bool) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ g x p.1.val p.2.val = false

def dis {n : ℕ} (p q : Fin n × Fin n) : Prop :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

def isM {n : ℕ} (k : ℕ) (x : Fin (tri n) → Bool) : Prop :=
  (Ms x).card = k ∧ ∀ p ∈ Ms x, ∀ q ∈ Ms x, p ≠ q → dis p q

instance {n k : ℕ} : DecidablePred (@isM n k) := fun x => by
  unfold isM dis; infer_instance

def ix {n : ℕ} (p : Fin n × Fin n) (h : p.1 < p.2) : Fin (tri n) :=
  ⟨tri p.2.val + p.1.val, idx_lt h p.2.isLt⟩

theorem ix_inj {n : ℕ} {p q : Fin n × Fin n} (hp : p.1 < p.2) (hq : q.1 < q.2)
    (h : ix p hp = ix q hq) : p = q := by
  have := idx_inj hp hq (Fin.mk.inj h)
  exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)

theorem g_ix {n : ℕ} (x : Fin (tri n) → Bool) (p : Fin n × Fin n) (h : p.1 < p.2) :
    g x p.1.val p.2.val = x (ix p h) := g_eq x _ _ _

theorem g_upd {n : ℕ} (x : Fin (tri n) → Bool) (p : Fin n × Fin n) (h : p.1 < p.2) (b : Bool)
    (q : Fin n × Fin n) (hq : q.1 < q.2) :
    g (Function.update x (ix p h) b) q.1.val q.2.val = if q = p then b else g x q.1.val q.2.val := by
  rw [g_ix _ q hq, g_ix x q hq]
  by_cases e : q = p
  · subst e; simp
  · rw [if_neg e, Function.update_of_ne]
    intro he
    exact e (ix_inj hq h he)

theorem Ms_true {n : ℕ} (x : Fin (tri n) → Bool) (p : Fin n × Fin n) (h : p.1 < p.2) :
    Ms (Function.update x (ix p h) true) = (Ms x).erase p := by
  ext q
  simp only [Ms, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨hq, hg⟩
    rw [g_upd x p h true q hq] at hg
    by_cases e : q = p
    · rw [if_pos e] at hg; exact absurd hg (by simp)
    · rw [if_neg e] at hg; exact ⟨e, hq, hg⟩
  · rintro ⟨e, hq, hg⟩
    refine ⟨hq, ?_⟩
    rw [g_upd x p h true q hq, if_neg e]; exact hg

theorem Ms_false {n : ℕ} (x : Fin (tri n) → Bool) (p : Fin n × Fin n) (h : p.1 < p.2) :
    Ms (Function.update x (ix p h) false) = insert p (Ms x) := by
  ext q
  simp only [Ms, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨hq, hg⟩
    rw [g_upd x p h false q hq] at hg
    by_cases e : q = p
    · exact Or.inl e
    · rw [if_neg e] at hg; exact Or.inr ⟨hq, hg⟩
  · rintro (e | ⟨hq, hg⟩)
    · subst e
      refine ⟨h, ?_⟩
      rw [g_upd x q h false q h, if_pos rfl]
    · refine ⟨hq, ?_⟩
      rw [g_upd x p h false q hq]
      split_ifs <;> simp [hg]

theorem adj_upd {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) (h : x i ≠ b) :
    adj x (Function.update x i b) := by
  have : b = !x i := by cases b <;> cases hx : x i <;> simp_all
  rw [this]; exact adj_flip x i

theorem adj_symm' {n : ℕ} {x y : Fin n → Bool} (h : adj x y) : adj y x := by
  unfold adj at h ⊢
  have e : (Finset.univ.filter fun i => y i ≠ x i) = Finset.univ.filter fun i => x i ≠ y i := by
    apply Finset.filter_congr; intro i _; exact ne_comm
  rw [e]; exact h

def Fr {n : ℕ} (x : Fin (tri n) → Bool) : Finset (Fin n) :=
  Finset.univ \ ((Ms x).image Prod.fst ∪ (Ms x).image Prod.snd)

def Pa {n : ℕ} (x : Fin (tri n) → Bool) : Finset (Fin n × Fin n) :=
  (Fr x ×ˢ Fr x).filter fun p => p.1 < p.2

theorem pairs_card {n : ℕ} (F : Finset (Fin n)) :
    ((F ×ˢ F).filter fun p => p.1 < p.2).card = F.card.choose 2 := by
  have hsw : ((F ×ˢ F).filter fun p => p.2 < p.1).card = ((F ×ˢ F).filter fun p => p.1 < p.2).card := by
    apply Finset.card_nbij' Prod.swap Prod.swap
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _; rfl
    · intro p _; rfl
  have hoff : F.offDiag = ((F ×ˢ F).filter fun p => p.1 < p.2) ∪ ((F ×ˢ F).filter fun p => p.2 < p.1) := by
    ext p
    simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases lt_or_gt_of_ne h3 with h | h
      · exact Or.inl ⟨⟨h1, h2⟩, h⟩
      · exact Or.inr ⟨⟨h1, h2⟩, h⟩
    · rintro (⟨⟨h1, h2⟩, h⟩ | ⟨⟨h1, h2⟩, h⟩)
      · exact ⟨h1, h2, ne_of_lt h⟩
      · exact ⟨h1, h2, ne_of_gt h⟩
  have hdisj : Disjoint ((F ×ˢ F).filter fun p => p.1 < p.2) ((F ×ˢ F).filter fun p => p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact lt_asymm (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2
  have hc := congrArg Finset.card hoff
  rw [Finset.card_union_of_disjoint hdisj, hsw, Finset.offDiag_card] at hc
  rw [Nat.choose_two_right]
  have : F.card * F.card - F.card = F.card * (F.card - 1) := by
    rw [Nat.mul_sub, Nat.mul_one]
  omega

theorem Fr_card {n k : ℕ} (x : Fin (tri n) → Bool) (hx : isM k x) : n - 2 * k ≤ (Fr x).card := by
  unfold Fr
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have h1 := Finset.card_union_le ((Ms x).image Prod.fst) ((Ms x).image Prod.snd)
  have h2 := Finset.card_image_le (s := Ms x) (f := Prod.fst)
  have h3 := Finset.card_image_le (s := Ms x) (f := Prod.snd)
  have := hx.1
  omega

theorem Pa_card {n k : ℕ} (x : Fin (tri n) → Bool) (hx : isM k x) :
    (n - 2 * k).choose 2 ≤ (Pa x).card := by
  unfold Pa
  rw [pairs_card]
  exact Nat.choose_le_choose 2 (Fr_card x hx)

theorem Pa_spec {n : ℕ} {x : Fin (tri n) → Bool} {p : Fin n × Fin n} (hp : p ∈ Pa x) :
    p.1 < p.2 ∧ p ∉ Ms x ∧ ∀ q ∈ Ms x, dis p q := by
  simp only [Pa, Fr, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
    true_and, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hp
  obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hlt⟩ := hp
  refine ⟨hlt, fun hm => h1 p hm rfl, fun q hq => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun e => h1 q hq e.symm
  · exact fun e => h2 q hq e.symm
  · exact fun e => h3 q hq e.symm
  · exact fun e => h4 q hq e.symm

theorem dis_symm {n : ℕ} {p q : Fin n × Fin n} (h : dis p q) : dis q p :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

theorem up {n k : ℕ} {x : Fin (tri n) → Bool} (hx : isM k x) {p : Fin n × Fin n} (hp : p ∈ Pa x) :
    isM (k + 1) (Function.update x (ix p (Pa_spec hp).1) false) ∧
    adj x (Function.update x (ix p (Pa_spec hp).1) false) := by
  obtain ⟨hlt, hnot, hdis⟩ := Pa_spec hp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Ms_false, Finset.card_insert_of_notMem hnot, hx.1]
  · rw [Ms_false]
    intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with ea | ha' <;> rcases Finset.mem_insert.1 hb with eb | hb'
    · exact absurd (ea.trans eb.symm) hab
    · rw [ea]; exact hdis b hb'
    · rw [eb]; exact dis_symm (hdis a ha')
    · exact hx.2 a ha' b hb' hab
  · apply adj_upd
    rw [← g_ix x p hlt]
    intro hf
    exact hnot (by simp [Ms, hlt, hf])

theorem down {n k : ℕ} {x : Fin (tri n) → Bool} (hx : isM (k + 1) x) {p : Fin n × Fin n}
    (hp : p ∈ Ms x) (hlt : p.1 < p.2) :
    isM k (Function.update x (ix p hlt) true) ∧
    adj (Function.update x (ix p hlt) true) x := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Ms_true, Finset.card_erase_of_mem hp, hx.1]; rfl
  · rw [Ms_true]
    intro a ha b hb hab
    exact hx.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
  · apply adj_symm'
    apply adj_upd
    rw [← g_ix x p hlt]
    have := (Finset.mem_filter.1 hp).2.2
    rw [this]; simp

theorem Ms_lt {n : ℕ} {x : Fin (tri n) → Bool} {p : Fin n × Fin n} (hp : p ∈ Ms x) : p.1 < p.2 :=
  (Finset.mem_filter.1 hp).2.1

theorem exists_isM {n : ℕ} : ∀ k : ℕ, 2 * k ≤ n → ∃ x : Fin (tri n) → Bool, isM k x := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => true, ?_, ?_⟩
    · rw [Finset.card_eq_zero]
      ext p
      simp only [Ms, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hp
      rw [g_ix _ p hp]; simp
    · intro p hp
      exfalso
      have hlt := Ms_lt hp
      have := (Finset.mem_filter.1 hp).2.2
      rw [g_ix _ p hlt] at this
      simp at this
  | succ k ih =>
    intro hk
    obtain ⟨x, hx⟩ := ih (by omega)
    have hc := Pa_card x hx
    have h2 : 1 ≤ (n - 2 * k).choose 2 := Nat.choose_pos (by omega)
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (lt_of_lt_of_le h2 hc)
    exact ⟨_, (up hx hp).1⟩

theorem yes {n μ : ℕ} (hμ : μ ≤ n) {x : Fin (tri n) → Bool} (hx : isM μ x) :
    ∃ S : Finset (Fin n), S.card = n - μ ∧
      ∀ i ∈ S, ∀ j ∈ S, i.val < j.val → g x i.val j.val = true := by
  refine ⟨Finset.univ \ (Ms x).image Prod.fst, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injOn, hx.1]
    intro p hp q hq e
    by_contra hne
    exact (hx.2 p hp q hq hne).1 e
  · intro i hi j _ hij
    by_contra hf
    have hf' : g x i.val j.val = false := by simpa using hf
    have hm : (i, j) ∈ Ms x := by
      unfold Ms
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lt_def.2 hij, hf'⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, not_exists, not_and] at hi
    exact hi (i, j) hm rfl

theorem no {n μ : ℕ} (hμ : μ ≤ n) {x : Fin (tri n) → Bool} (hx : isM (μ + 1) x) :
    ¬ ∃ S : Finset (Fin n), S.card = n - μ ∧
      ∀ i ∈ S, ∀ j ∈ S, i.val < j.val → g x i.val j.val = true := by
  rintro ⟨S, hS, hcl⟩
  have key : ∀ p ∈ Ms x, p.1 ∉ S ∨ p.2 ∉ S := by
    intro p hp
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    have := hcl p.1 hc.1 p.2 hc.2 (Ms_lt hp)
    rw [(Finset.mem_filter.1 hp).2.2] at this
    exact Bool.false_ne_true this
  have hle : (Ms x).card ≤ (Finset.univ \ S).card := by
    apply Finset.card_le_card_of_injOn (fun p => if p.1 ∉ S then p.1 else p.2)
    · intro p hp
      simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_diff, Set.mem_univ, true_and, Finset.mem_coe]
      rcases key p hp with h | h
      · rw [if_pos h]; exact h
      · by_cases h1 : p.1 ∉ S
        · rw [if_pos h1]; exact h1
        · rw [if_neg h1]; exact h
    · intro p hp q hq e
      by_contra hne
      have hd := hx.2 p hp q hq hne
      simp only at e
      split_ifs at e
      · exact hd.2.2.2 e
      · exact hd.2.2.1 e
      · exact hd.2.1 e
      · exact hd.1 e
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS, hx.1] at hle
  omega

theorem main (n μ s : ℕ) (hn : 2 * μ + 2 ≤ n)
    (h : HasLeafSize (tri n) (fun x : Fin (tri n) → Bool => decide (∃ S : Finset (Fin n),
      S.card = n - μ ∧ ∀ i ∈ S, ∀ j ∈ S, i.val < j.val → g x i.val j.val = true)) s) :
    (μ + 1) * (n - 2 * μ).choose 2 ≤ s := by
  rw [mul_comm]
  obtain ⟨x0, hx0⟩ := exists_isM (n := n) μ (by omega)
  obtain ⟨y0, hy0⟩ := exists_isM (n := n) (μ + 1) (by omega)
  refine khr_deg (A := Finset.univ.filter (isM μ)) (B := Finset.univ.filter (isM (μ + 1)))
    ⟨x0, by simp [hx0]⟩ ⟨y0, by simp [hy0]⟩ ?_ ?_ ?_ ?_ h
  · intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    exact decide_eq_true (yes (by omega) hx')
  · intro y hy
    have hy' := (Finset.mem_filter.1 hy).2
    exact decide_eq_false (no (by omega) hy')
  · intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    refine le_trans (Pa_card x hx') ?_
    apply Finset.card_le_card_of_injOn
      (fun p => if hp : p ∈ Pa x then Function.update x (ix p (Pa_spec hp).1) false else x)
    · intro p hp
      have hp' : p ∈ Pa x := hp
      simp only [dif_pos hp', Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq]
      exact up hx' hp'
    · intro p hp q hq e
      have hp' : p ∈ Pa x := hp
      have hq' : q ∈ Pa x := hq
      simp only [dif_pos hp', dif_pos hq'] at e
      by_contra hne
      have h1 := congrFun e (ix p (Pa_spec hp').1)
      rw [Function.update_self, Function.update_of_ne (fun he => hne (ix_inj _ _ he)),
        ← g_ix x p (Pa_spec hp').1] at h1
      exact (Pa_spec hp').2.1 (by simp [Ms, (Pa_spec hp').1, h1.symm])
  · intro y hy
    have hy' := (Finset.mem_filter.1 hy).2
    rw [← hy'.1]
    apply Finset.card_le_card_of_injOn
      (fun p => if hp : p ∈ Ms y then Function.update y (ix p (Ms_lt hp)) true else y)
    · intro p hp
      have hp' : p ∈ Ms y := hp
      simp only [dif_pos hp', Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq]
      exact down hy' hp' (Ms_lt hp')
    · intro p hp q hq e
      have hp' : p ∈ Ms y := hp
      have hq' : q ∈ Ms y := hq
      simp only [dif_pos hp', dif_pos hq'] at e
      by_contra hne
      have h1 := congrFun e (ix p (Ms_lt hp'))
      rw [Function.update_self, Function.update_of_ne (fun he => hne (ix_inj _ _ he)),
        ← g_ix y p (Ms_lt hp'), (Finset.mem_filter.1 hp').2.2] at h1
      exact Bool.false_ne_true h1.symm

end PEqualNP.Outside.L_meta_171479

theorem PEqualNP.Outside.L_meta_171479 : (
  ∀ (n μ s : ℕ), 2 * μ + 2 ≤ n →
    PEqualNP.MetaComplexity.HasLeafSize (n * (n - 1) / 2) (fun x : Fin (n * (n - 1) / 2) → Bool => decide (∃ S : Finset (Fin n), S.card = (n - μ) ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) s →
    (μ + 1) * (n - 2 * μ).choose 2 ≤ s
  ) := by
  intro n μ s hn h
  exact PEqualNP.Outside.L_meta_171479.main n μ s hn h
