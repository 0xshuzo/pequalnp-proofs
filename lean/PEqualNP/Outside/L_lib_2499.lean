import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2499

theorem compat_iff {α β : Type*} (B : β → α → Option Bool) (a b : β) :
    (∃ x : α → Bool, (∀ v, B a v = none ∨ B a v = some (x v)) ∧
      (∀ v, B b v = none ∨ B b v = some (x v)))
    ↔ ∀ v, B a v = none ∨ B b v = none ∨ B a v = B b v := by
  constructor
  · rintro ⟨x, h1, h2⟩ v
    rcases h1 v with h | h <;> rcases h2 v with h' | h' <;> simp_all
  · intro h
    refine ⟨fun v => (B a v).getD ((B b v).getD false), fun v => ?_, fun v => ?_⟩
    · dsimp only; cases hA : B a v <;> simp
    · dsimp only; rcases h v with h | h | h <;> cases hb : B b v <;> simp_all

theorem sub_iff {α β : Type*} (B : β → α → Option Bool) (a b : β) :
    (∀ x : α → Bool, (∀ v, B a v = none ∨ B a v = some (x v)) →
      (∀ v, B b v = none ∨ B b v = some (x v)))
    ↔ ∀ v, B b v = none ∨ B b v = B a v := by
  constructor
  · intro h v
    have := h (fun u => (B a u).getD (!((B b u).getD false))) (fun u => by cases B a u <;> simp) v
    cases hb : B b v with
    | none => simp
    | some t => cases ha : B a v <;> simp_all
  · intro h x hx v
    rcases h v with h | h
    · simp [h]
    · rw [h]; exact hx v

theorem perm_eq_iff {w : ℕ} (o : Equiv.Perm (Fin w)) (i j : Fin w) :
    (¬ o i < o j ∧ ¬ o j < o i) ↔ i = j := by
  constructor
  · rintro ⟨h1, h2⟩; exact o.injective (le_antisymm (not_lt.1 h2) (not_lt.1 h1))
  · rintro rfl; simp

theorem sum_pred {w : ℕ} (o : Equiv.Perm (Fin w)) :
    ∑ i, (Finset.univ.filter (fun j => o j < o i)).card = Nat.choose w 2 := by
  have h1 : ∀ i, (Finset.univ.filter (fun j => o j < o i)).card = (o i).val := by
    intro i
    rw [← Fin.card_Iio]
    refine Finset.card_bij (fun j _ => o j) ?_ ?_ ?_
    · intro j hj; simpa using hj
    · intro a _ b _ h; exact o.injective h
    · intro b hb; exact ⟨o.symm b, by simpa using hb, by simp⟩
  simp_rw [h1]
  rw [Equiv.sum_comp o (fun k : Fin w => k.val), Fin.sum_univ_eq_sum_range (fun k => k),
    Finset.sum_range_id, Nat.choose_two_right]

end PEqualNP.Outside.L_lib_2499

theorem PEqualNP.Outside.L_lib_2499 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ w : Nat, 0 < w → ∀ p q : Equiv.Perm (Fin w),
    let I := Bool × Fin w
    let J := Bool × Option (Fin w)
    let ord := fun s : Bool => if s then p else q
    let B := fun (j : J) (v : I) =>
      j.2.elim (if v.1 then some true else none) (fun i =>
        if !v.1 then some true else if v.2 = i then some false
        else if ord j.1 v.2 < ord j.1 i then some true else none)
    let fits := fun (j : J) (x : I → Bool) => ∀ v, B j v = none ∨ B j v = some (x v)
    let pins := fun j : J => ((Finset.univ : Finset I).filter (fun v => B j v ≠ none)).card
    let E := (Finset.univ : Finset (J × J)).filter (fun e =>
      e.1 ≠ e.2 ∧ ∃ x, fits e.1 x ∧ fits e.2 x)
    let sub := fun i j : J => ∀ x, fits i x → fits j x
    let K := E.filter (fun e => sub e.1 e.2 ∨ sub e.2 e.1)
    let pred := fun (o : Equiv.Perm (Fin w)) (i : Fin w) =>
      (Finset.univ : Finset (Fin w)).filter (fun j => o j < o i)
    let inv := ((Finset.univ : Finset (Fin w × Fin w)).filter (fun z =>
      p z.1 < p z.2 ∧ q z.2 < q z.1)).card
    let middle := (Finset.univ : Finset (Fin w)).filter (fun i =>
      ¬ (pred p i ⊆ pred q i) ∧ ¬ (pred q i ⊆ pred p i))
    let price := w*w+3*w+1+Nat.choose w 2 + 2*inv +
      ∑ i ∈ middle, (w+1+(pred p i ∩ pred q i).card)
    2*(∑ j, pins j) + E.card = 2*price + ∑ e ∈ K, min (pins e.1) (pins e.2)  := by
  intro w hw p q I J ord B fits pins E sub K pred inv middle price
  letI instC : ∀ p : Prop, Decidable p := Classical.propDecidable
  have hC : ∀ a b : J, (∃ x, fits a x ∧ fits b x) ↔
      ∀ v, B a v = none ∨ B b v = none ∨ B a v = B b v :=
    fun a b => PEqualNP.Outside.L_lib_2499.compat_iff B a b
  have hS : ∀ a b : J, sub a b ↔ ∀ v, B b v = none ∨ B b v = B a v :=
    fun a b => PEqualNP.Outside.L_lib_2499.sub_iff B a b
  have hoT : ord true = p := if_pos rfl
  have hoF : ord false = q := if_neg (by simp)
  have hpN : ∀ s, pins (s, none) = w := by
    intro s
    simp only [pins, B]
    rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    simp
  have hpS : ∀ s i, pins (s, some i) = w + 1 + (pred (ord s) i).card := by
    intro s i
    simp only [pins, B, pred]
    rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, Finset.card_filter]
    simp
    rw [Finset.sum_congr rfl (g := fun x => (if x = i then 1 else 0) +
      (if (ord s) x < (ord s) i then 1 else 0)) ?_]
    · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.card_filter]; simp; ring
    · intro x _
      by_cases h : x = i
      · subst h; simp
      · by_cases h' : (ord s) x < (ord s) i <;> simp [h, h']
  have cNN : ∀ s t, ∃ x, fits (s, none) x ∧ fits (t, none) x := by
    intro s t; rw [hC]; intro v; right; right; rfl
  have cNS : ∀ s t i, ¬ ∃ x, fits (s, none) x ∧ fits (t, some i) x := by
    intro s t i; rw [hC]; intro h
    have := h (true, i); simp [B] at this
  have cSN : ∀ s t i, ¬ ∃ x, fits (t, some i) x ∧ fits (s, none) x := by
    intro s t i; rw [hC]; intro h
    have := h (true, i); simp [B] at this
  have cSS : ∀ s t i j, (∃ x, fits (s, some i) x ∧ fits (t, some j) x) ↔
      (¬ ord t i < ord t j ∧ ¬ ord s j < ord s i) := by
    intro s t i j; rw [hC]; constructor
    · intro h
      have h1 := h (true, i); have h2 := h (true, j)
      constructor
      · intro hlt
        have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ hlt
        simp [B, hne, hlt] at h1
      · intro hlt
        have hne : j ≠ i := by rintro rfl; exact lt_irrefl _ hlt
        simp [B, hne, hlt] at h2
    · rintro ⟨h1, h2⟩ ⟨b, k⟩
      rcases b with _ | _
      · simp [B]
      · by_cases hki : k = i
        · subst hki
          by_cases hkj : k = j
          · subst hkj; simp [B]
          · simp [B, hkj, h1]
        · by_cases hkj : k = j
          · subst hkj; simp [B, hki, h2]
          · by_cases ha : ord s k < ord s i <;> by_cases hb : ord t k < ord t j <;>
              simp [B, hki, hkj, ha, hb]
  have sNS : ∀ s t i, ¬ sub (s, none) (t, some i) := by
    intro s t i; rw [hS]; intro h
    have := h (false, i); simp [B] at this
  have sSN : ∀ s t i, ¬ sub (s, some i) (t, none) := by
    intro s t i; rw [hS]; intro h
    have := h (true, i); simp [B] at this
  have sNN : ∀ s t, sub (s, none) (t, none) := by
    intro s t; rw [hS]; intro v; right; rfl
  have sSS : ∀ s t i j, sub (s, some i) (t, some j) ↔
      (i = j ∧ ∀ k, ord t k < ord t i → ord s k < ord s i) := by
    intro s t i j; rw [hS]; constructor
    · intro h
      have hji : j = i := by
        by_contra hne
        have := h (true, j)
        by_cases hlt : ord s j < ord s i <;> simp [B, hne, hlt] at this
      subst hji
      refine ⟨rfl, fun k hk => ?_⟩
      have hne : k ≠ j := by rintro rfl; exact lt_irrefl _ hk
      have := h (true, k)
      by_contra hlt
      simp [B, hne, hlt, hk] at this
    · rintro ⟨rfl, hk⟩ ⟨b, k⟩
      rcases b with _ | _
      · simp [B]
      · by_cases hki : k = i
        · subst hki; simp [B]
        · by_cases hlt : ord t k < ord t i
          · simp [B, hki, hlt, hk k hlt]
          · simp [B, hki, hlt]
  have hL : ∀ a b : Equiv.Perm (Fin w),
      ∑ x, (Finset.univ.filter (fun y => b y ≤ b x ∧ a x ≤ a y)).card =
        w + (Finset.univ.filter (fun z : Fin w × Fin w => a z.1 < a z.2 ∧ b z.2 < b z.1)).card := by
    intro a b
    have key : ∀ x y, (if b y ≤ b x ∧ a x ≤ a y then 1 else 0) =
        (if x = y then 1 else 0) + (if a x < a y ∧ b y < b x then 1 else 0) := by
      intro x y
      by_cases h : x = y
      · subst h; simp
      · have h1 : a x ≠ a y := fun e => h (a.injective e)
        have h2 : b y ≠ b x := fun e => h (b.injective e).symm
        simp [h, h1.le_iff_lt, h2.le_iff_lt, and_comm]
    simp only [Finset.card_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hinv : (Finset.univ.filter (fun z : Fin w × Fin w => q z.1 < q z.2 ∧ p z.2 < p z.1)).card
      = inv := by
    simp only [inv]
    refine Finset.card_bij (fun z _ => z.swap) ?_ ?_ ?_
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact ⟨hz.2, hz.1⟩
    · intro a _ b _ h; simpa using h
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact ⟨z.swap, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hz.2, hz.1⟩,
        by simp⟩
  have h0 : ∀ (a : Equiv.Perm (Fin w)) (x : Fin w),
      (Finset.univ.filter (fun y => ¬ x = y ∧ a y ≤ a x ∧ a x ≤ a y)).card = 0 := by
    intro a x
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro y _ ⟨h, h1, h2⟩
    exact h (a.injective (le_antisymm h2 h1))
  have hEc : E.card = 2 + 2 * (w + inv) := by
    have : E.card = ∑ a : Bool × Option (Fin w), ∑ b : Bool × Option (Fin w),
        (if a ≠ b ∧ ∃ x, fits a x ∧ fits b x then 1 else 0) := by
      simp only [E]; rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    rw [this]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option]
    simp [cNN, cNS, cSN, cSS, hoT, hoF]
    simp only [h0, zero_add, add_zero, hL, hinv]
    simp only [inv]; ring
  have hP : ∀ o : Equiv.Perm (Fin w), ∑ i, (pred o i).card = Nat.choose w 2 := by
    intro o
    have h1 : ∀ i, (pred o i).card = (o i).val := by
      intro i
      rw [← Fin.card_Iio]
      refine Finset.card_bij (fun j _ => o j) ?_ ?_ ?_
      · intro j hj; simpa [pred] using hj
      · intro a _ b _ h; exact o.injective h
      · intro b hb; exact ⟨o.symm b, by simpa [pred] using hb, by simp⟩
    simp_rw [h1]
    rw [Equiv.sum_comp o (fun k : Fin w => k.val), Fin.sum_univ_eq_sum_range (fun k => k),
      Finset.sum_range_id, Nat.choose_two_right]
  have hX : ∑ i, (pred p i ∩ pred q i).card + inv = Nat.choose w 2 := by
    rw [← hP p]
    have key : ∀ i j, (if p j < p i then (1 : ℕ) else 0) = (if p j < p i ∧ q j < q i then 1 else 0) +
        (if p j < p i ∧ q i < q j then 1 else 0) := by
      intro i j
      by_cases h : p j < p i
      · have hne : q j ≠ q i := fun e => (ne_of_lt h) (congrArg p (q.injective e))
        rcases lt_or_gt_of_ne hne with h' | h'
        · simp [h, h', not_lt_of_gt h']
        · simp [h, h', not_lt_of_gt h']
      · simp [h]
    simp only [pred, inv, ← Finset.filter_and, Finset.card_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp only [key, Finset.sum_add_distrib]
    congr 1
    · congr!
    · rw [Finset.sum_comm]
  have hZ : ∀ (a : Equiv.Perm (Fin w)) (x : Fin w) (f : Fin w → ℕ),
      ∑ y, (if ¬x = y ∧ a y ≤ a x ∧ a x ≤ a y then f y else 0) = 0 := by
    intro a x f
    apply Finset.sum_eq_zero
    intro y _
    rw [if_neg]
    rintro ⟨h, h1, h2⟩
    exact h (a.injective (le_antisymm h2 h1))
  have hR : ∀ (a b : Equiv.Perm (Fin w)) (x : Fin w),
      (∑ y, (if b y ≤ b x ∧ a x ≤ a y then
        (if (x = y ∧ ∀ k, b k < b x → a k < a x) ∨ (y = x ∧ ∀ k, a k < a y → b k < b y) then
          w + 1 + min (pred a x).card (pred b y).card else 0) else 0)) =
      if (pred b x ⊆ pred a x ∨ pred a x ⊆ pred b x) then
        w + 1 + (pred a x ∩ pred b x).card else 0 := by
    intro a b x
    rw [Finset.sum_eq_single x]
    · have e1 : pred b x ⊆ pred a x ↔ ∀ k, b k < b x → a k < a x := by
        simp [pred, Finset.subset_iff]
      have e2 : pred a x ⊆ pred b x ↔ ∀ k, a k < a x → b k < b x := by
        simp [pred, Finset.subset_iff]
      rw [if_pos ⟨le_refl _, le_refl _⟩]
      by_cases h1 : pred b x ⊆ pred a x
      · rw [if_pos (Or.inl ⟨rfl, e1.1 h1⟩), if_pos (Or.inl h1), Finset.inter_eq_right.mpr h1,
          min_eq_right (Finset.card_le_card h1)]
      · by_cases h2 : pred a x ⊆ pred b x
        · rw [if_pos (Or.inr ⟨rfl, e2.1 h2⟩), if_pos (Or.inr h2), Finset.inter_eq_left.mpr h2,
            min_eq_left (Finset.card_le_card h2)]
        · rw [if_neg, if_neg]
          · tauto
          · rintro (⟨_, h⟩ | ⟨_, h⟩)
            · exact h1 (e1.2 h)
            · exact h2 (e2.2 h)
    · intro y _ hy
      simp [hy, Ne.symm hy]
    · simp
  have hKs : ∑ e ∈ K, min (pins e.1) (pins e.2) = 2 * w + 2 * ∑ x,
      (if pred q x ⊆ pred p x ∨ pred p x ⊆ pred q x then w + 1 + (pred p x ∩ pred q x).card
        else 0) := by
    have : ∑ e ∈ K, min (pins e.1) (pins e.2) = ∑ a : Bool × Option (Fin w),
        ∑ b : Bool × Option (Fin w), (if a ≠ b ∧ ∃ x, fits a x ∧ fits b x then
          (if sub a b ∨ sub b a then min (pins a) (pins b) else 0) else 0) := by
      simp only [K, E]; rw [Finset.sum_filter, Finset.sum_filter, ← Finset.univ_product_univ,
        Finset.sum_product]
    rw [this]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option]
    simp [cNN, cNS, cSN, cSS, sNN, sSS, hoT, hoF, hpN, hpS]
    simp only [hZ, hR]
    have hsym : ∀ x, (if pred p x ⊆ pred q x ∨ pred q x ⊆ pred p x then
        w + 1 + (pred q x ∩ pred p x).card else 0) =
        (if pred q x ⊆ pred p x ∨ pred p x ⊆ pred q x then
        w + 1 + (pred p x ∩ pred q x).card else 0) := by
      intro x; rw [Finset.inter_comm]
      by_cases h : (pred q x ⊆ pred p x ∨ pred p x ⊆ pred q x)
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    simp only [zero_add, add_zero, hsym]; ring
  have hSP : ∑ j, pins j = 2 * w + 2 * (w * (w + 1)) + 2 * Nat.choose w 2 := by
    show ∑ j : Bool × Option (Fin w), pins j = _
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option, hpN, hpS, hoT, hoF,
      Finset.sum_add_distrib, hP, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Fintype.card_bool]
    ring
  have hMN : ∑ i ∈ middle, (w + 1 + (pred p i ∩ pred q i).card) + ∑ x,
      (if pred q x ⊆ pred p x ∨ pred p x ⊆ pred q x then w + 1 + (pred p x ∩ pred q x).card
        else 0) = w * (w + 1) + ∑ i, (pred p i ∩ pred q i).card := by
    simp only [middle]
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (g := fun i => w + 1 + (pred p i ∩ pred q i).card) ?_]
    · rw [Finset.sum_add_distrib]; simp
    · intro i _
      by_cases h : pred q i ⊆ pred p i ∨ pred p i ⊆ pred q i
      · rw [if_neg (by tauto), if_pos h]; simp
      · rw [if_pos (by tauto), if_neg h]; simp
  rw [hSP, hEc, hKs]
  simp only [price]
  linarith [hMN, hX]
