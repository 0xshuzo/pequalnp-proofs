import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_489

open PEqualNP.MetaComplexity

/-- `x` and `y` differ in exactly one input. -/
def adj {n : ℕ} (x y : Fin n → Bool) : Prop := (Finset.univ.filter fun i => x i ≠ y i).card = 1

instance {n : ℕ} : DecidableRel (@adj n) := fun x y => by unfold adj; infer_instance

/-- The edges of the cube between `A` and `B`. -/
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

/-- Natural-number Cauchy–Schwarz step. -/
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

/-- Khrapchenko's bound. -/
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

/-- Khrapchenko's bound, degree form. -/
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

/-! Parity. -/

def par (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)

theorem dec_odd_succ (b : ℕ) : decide ((b + 1) % 2 = 1) = !decide (b % 2 = 1) := by
  by_cases h : b % 2 = 1
  · have : ¬ (b + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (b + 1) % 2 = 1 := by omega
    simp [h, this]

theorem card_filter_split {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (j : Fin n) :
    (Finset.univ.filter p).card = ((Finset.univ.erase j).filter p).card + (if p j then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  omega

theorem par_flip {n : ℕ} (x : Fin n → Bool) (j : Fin n) :
    par n (Function.update x j (!x j)) = !par n x := by
  unfold par
  have e : ((Finset.univ.erase j).filter fun i => Function.update x j (!x j) i = true) =
      ((Finset.univ.erase j).filter fun i => x i = true) := by
    apply Finset.filter_congr
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [card_filter_split (fun i => Function.update x j (!x j) i = true) j,
    card_filter_split (fun i => x i = true) j, e]
  simp only [Function.update_self]
  cases x j
  · simp [dec_odd_succ]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [dec_odd_succ]; simp

theorem adj_flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) : adj x (Function.update x i (!x i)) := by
  unfold adj
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  by_cases hj : j = i
  · subst hj; simp
  · rw [Function.update_of_ne hj]; simp [hj]

theorem flip_inj {n : ℕ} (x : Fin n → Bool) :
    Function.Injective fun i : Fin n => Function.update x i (!x i) := by
  intro i j e
  by_contra hne
  have := congrFun e i
  simp only [Function.update_self, Function.update_of_ne hne] at this
  cases x i <;> simp at this

/-- Each point has its `n` neighbours on the other side of parity. -/
theorem nbr_card {n : ℕ} (x : Fin n → Bool) (C : Finset (Fin n → Bool))
    (hC : ∀ i, Function.update x i (!x i) ∈ C) :
    n ≤ (C.filter fun y => adj x y).card := by
  have hsub : (Finset.univ.image fun i : Fin n => Function.update x i (!x i)) ⊆ C.filter fun y => adj x y := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_filter.2 ⟨hC i, adj_flip x i⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ (flip_inj x), Finset.card_univ, Fintype.card_fin] at this

theorem adj_symm {n : ℕ} {x y : Fin n → Bool} (h : adj x y) : adj y x := by
  unfold adj at h ⊢
  have e : (Finset.univ.filter fun i => y i ≠ x i) = Finset.univ.filter fun i => x i ≠ y i := by
    apply Finset.filter_congr; intro i _; exact ne_comm
  rw [e]; exact h

theorem par_lower (n s : ℕ) (h : HasLeafSize n (par n) s) : n ^ 2 ≤ s := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  let A := Finset.univ.filter fun x : Fin n → Bool => par n x = true
  let B := Finset.univ.filter fun x : Fin n → Bool => par n x = false
  have hAne : A.Nonempty := by
    refine ⟨Function.update (fun _ => false) ⟨0, hn⟩ true, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have := par_flip (fun _ : Fin n => false) ⟨0, hn⟩
    simp only [Bool.not_false] at this
    rw [this]; simp [par]
  have hBne : B.Nonempty := ⟨fun _ => false, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [par]⟩⟩
  have ha : ∀ x ∈ A, n ≤ (B.filter fun y => adj x y).card := by
    intro x hx
    apply nbr_card
    intro i
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [par_flip, (Finset.mem_filter.1 hx).2]; rfl
  have hb : ∀ y ∈ B, n ≤ (A.filter fun x => adj x y).card := by
    intro y hy
    have e : (A.filter fun x => adj x y) = A.filter fun x => adj y x := by
      apply Finset.filter_congr; intro x _; exact ⟨adj_symm, adj_symm⟩
    rw [e]
    apply nbr_card
    intro i
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [par_flip, (Finset.mem_filter.1 hy).2]; rfl
  have := khr_deg hAne hBne (fun x hx => (Finset.mem_filter.1 hx).2) (fun y hy => (Finset.mem_filter.1 hy).2)
    ha hb h
  rw [sq]; exact this

/-- Rewrite the finset-cardinality parity function as the mod-2 sum of bits. -/
theorem par_eq_sum (n : ℕ) :
    (fun x : Fin n → Bool => (∑ i : Fin n, (x i).toNat) % 2 == 1) = par n := by
  funext x
  unfold par
  have hsum : (∑ i : Fin n, (x i).toNat) = (Finset.univ.filter fun i : Fin n => x i = true).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    cases x i <;> rfl
  rw [hsum]
  have hlt : (Finset.univ.filter fun i : Fin n => x i = true).card % 2 < 2 := Nat.mod_lt _ (by decide)
  have h01 : (Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 0 ∨
      (Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1 := by omega
  rcases h01 with h | h <;> rw [h] <;> rfl

end PEqualNP.Outside.L_clb_489

open PEqualNP.Outside.L_clb_489 in
/-- Every de Morgan formula for parity of `n` bits has at least `n ^ 2` leaves. -/
theorem PEqualNP.Outside.L_clb_489 :
    ∀ n r : ℕ, PEqualNP.MetaComplexity.HasLeafSize n (fun x : Fin n → Bool => (∑ i : Fin n, (x i).toNat) % 2 == 1) r → n ^ 2 ≤ r := by
  intro n r h
  rw [par_eq_sum n] at h
  exact par_lower n r h
