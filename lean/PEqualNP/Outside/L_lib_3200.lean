import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3200

section BWDefs

open Classical

abbrev Half (n t : ℕ) : Type := Fin (n + 1) → Fin t → Bool

abbrev Edge (n : ℕ) : Type := Fin (n + 1) × Fin (n + 1)

variable {n t : ℕ}

noncomputable def Coll (x : Half n t) : Finset (Edge n) :=
  Finset.univ.filter fun p => p.1 ≠ p.2 ∧ x p.1 = x p.2

def CovLE (B : Set (Half n t)) (x : Half n t) (d : ℕ) : Prop :=
  ∃ S ⊆ Coll x, S.card ≤ d ∧ ∀ y ∈ B, ∃ p ∈ S, y p.1 = y p.2

def Sat (E : List (Edge n)) (x : Half n t) : Prop :=
  ∀ p ∈ E, x p.1 = x p.2

def Implied (E : List (Edge n)) (p : Edge n) : Prop :=
  Relation.EqvGen (fun a b => (a, b) ∈ E) p.1 p.2

noncomputable def rank : List (Edge n) → ℕ
  | [] => 0
  | e :: E => rank E + if Implied E e then 0 else 1

inductive ADag (n t : ℕ) : List (Set (Half n t) × Set (Half n t)) → Prop
  | nil : ADag n t []
  | sink {ρ} {A B : Set (Half n t)} (i j : Fin (n + 1)) :
      ADag n t ρ → i ≠ j → (∀ x ∈ A, x i = x j) → (∀ y ∈ B, y i = y j) →
      ADag n t ((A, B) :: ρ)
  | split {ρ} {A B A₁ B₁ A₂ B₂ : Set (Half n t)} :
      ADag n t ρ → (A₁, B₁) ∈ ρ → (A₂, B₂) ∈ ρ → A ×ˢ B ⊆ A₁ ×ˢ B₁ ∪ A₂ ×ˢ B₂ →
      ADag n t ((A, B) :: ρ)

def ADagFor (n t : ℕ) (σ : List (Set (Half n t) × Set (Half n t))) : Prop :=
  ADag n t σ ∧ ((Set.univ : Set (Half n t)), (Set.univ : Set (Half n t))) ∈ σ

end BWDefs

section BWCount

open Classical

variable {n t : ℕ}

theorem sat_eqvGen {E : List (Edge n)} {x : Half n t} (hx : Sat E x) {a b : Fin (n + 1)}
    (h : Relation.EqvGen (fun a b => (a, b) ∈ E) a b) : x a = x b := by
  induction h with
  | rel a b hab => exact hx (a, b) hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

noncomputable def flipOn (C : Fin (n + 1) → Prop) (d : Fin t → Bool) (x : Half n t) : Half n t :=
  fun k => if C k then fun b => xor (x k b) (d b) else x k

theorem flipOn_flipOn (C : Fin (n + 1) → Prop) (d : Fin t → Bool) (x : Half n t) :
    flipOn C d (flipOn C d x) = x := by
  funext k b
  unfold flipOn
  by_cases hk : C k <;> simp [hk]

theorem sat_flipOn {E : List (Edge n)} (i : Fin (n + 1)) (d : Fin t → Bool) {x : Half n t}
    (hx : Sat E x) : Sat E (flipOn (Relation.EqvGen (fun a b => (a, b) ∈ E) i) d x) := by
  intro p hp
  have hr : Relation.EqvGen (fun a b => (a, b) ∈ E) p.1 p.2 := Relation.EqvGen.rel _ _ hp
  have hiff : Relation.EqvGen (fun a b => (a, b) ∈ E) i p.1 ↔
      Relation.EqvGen (fun a b => (a, b) ∈ E) i p.2 :=
    ⟨fun h => h.trans _ _ _ hr, fun h => h.trans _ _ _ (hr.symm _ _)⟩
  have hxp := hx p hp
  unfold flipOn
  by_cases h1 : Relation.EqvGen (fun a b => (a, b) ∈ E) i p.1
  · simp [h1, hiff.mp h1, hxp]
  · simp [h1, mt hiff.mpr h1, hxp]

theorem eqd_step (E : List (Edge n)) (i j : Fin (n + 1)) (h : ¬ Implied E (i, j)) :
    (Finset.univ.filter fun x : Half n t => Sat E x ∧ x i = x j).card * 2 ^ t =
      (Finset.univ.filter fun x : Half n t => Sat E x).card := by
  set C := Relation.EqvGen (fun a b => (a, b) ∈ E) i with hC
  have hi : C i := Relation.EqvGen.refl _
  have hj : ¬ C j := h
  have fi : ∀ (d : Fin t → Bool) (x : Half n t), flipOn C d x i = fun b => xor (x i b) (d b) :=
    fun d x => by simp [flipOn, hi]
  have fj : ∀ (d : Fin t → Bool) (x : Half n t), flipOn C d x j = x j :=
    fun d x => by simp [flipOn, hj]
  let e : {x : Half n t // Sat E x} ≃ {x : Half n t // Sat E x ∧ x i = x j} × (Fin t → Bool) :=
    { toFun := fun x =>
        (⟨flipOn C (fun b => xor (x.1 i b) (x.1 j b)) x.1,
          sat_flipOn i _ x.2, by funext b; rw [fi, fj]; simp⟩,
          fun b => xor (x.1 i b) (x.1 j b))
      invFun := fun yd => ⟨flipOn C yd.2 yd.1.1, sat_flipOn i _ yd.1.2.1⟩
      left_inv := fun x => by
        apply Subtype.ext
        exact flipOn_flipOn _ _ _
      right_inv := fun yd => by
        obtain ⟨⟨y, hy1, hy2⟩, d⟩ := yd
        have hd : (fun b => xor (flipOn C d y i b) (flipOn C d y j b)) = d := by
          funext b; rw [fi, fj, hy2]; dsimp only; cases d b <;> cases y j b <;> rfl
        simp only [hd, Prod.mk.injEq, and_true]
        apply Subtype.ext
        exact flipOn_flipOn _ _ _ }
  have h1 := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_subtype, Fintype.card_subtype] at h1
  exact h1.symm

theorem sat_cons (e : Edge n) (E : List (Edge n)) (x : Half n t) :
    Sat (e :: E) x ↔ Sat E x ∧ x e.1 = x e.2 := by
  simp only [Sat, List.mem_cons, forall_eq_or_imp]
  exact And.comm

theorem eqd_rank (E : List (Edge n)) :
    (Finset.univ.filter fun x : Half n t => Sat E x).card * (2 ^ t) ^ rank E ≤
      Fintype.card (Half n t) := by
  induction E with
  | nil =>
    simp only [rank, pow_zero, mul_one]
    exact (Finset.card_le_univ _)
  | cons e E ih =>
    by_cases hI : Implied E e
    · have hf : (Finset.univ.filter fun x : Half n t => Sat (e :: E) x) =
          Finset.univ.filter fun x : Half n t => Sat E x := by
        apply Finset.filter_congr
        intro x _
        rw [sat_cons]
        exact ⟨fun h => h.1, fun h => ⟨h, sat_eqvGen h hI⟩⟩
      simp only [rank, hI, ite_true, add_zero, hf]
      exact ih
    · have hs := eqd_step (t := t) E e.1 e.2 hI
      have hf : (Finset.univ.filter fun x : Half n t => Sat (e :: E) x) =
          Finset.univ.filter fun x : Half n t => Sat E x ∧ x e.1 = x e.2 := by
        apply Finset.filter_congr
        intro x _
        exact sat_cons e E x
      simp only [rank, hI, ite_false, hf]
      calc _ = (Finset.univ.filter fun x : Half n t => Sat E x ∧ x e.1 = x e.2).card * 2 ^ t *
            (2 ^ t) ^ rank E := by ring
        _ = _ := by rw [hs]
        _ ≤ _ := ih

theorem eqd_pair (i j : Fin (n + 1)) (h : i ≠ j) :
    (Finset.univ.filter fun y : Half n t => y i = y j).card * 2 ^ t =
      Fintype.card (Half n t) := by
  have hI : ¬ Implied ([] : List (Edge n)) (i, j) := by
    intro hI
    have : ∀ a b, Relation.EqvGen (fun a b => (a, b) ∈ ([] : List (Edge n))) a b → a = b := by
      intro a b hab
      induction hab with
      | rel a b hab => simp at hab
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact h (this _ _ hI)
  have hs := eqd_step (t := t) [] i j hI
  simp only [Sat, List.not_mem_nil, false_imp_iff, implies_true, true_and,
    Finset.filter_true] at hs
  rw [hs, Finset.card_univ]

def vt : List (Edge n) → Finset (Fin (n + 1))
  | [] => ∅
  | e :: E => insert e.1 (insert e.2 (vt E))

theorem mem_vt_of_mem {E : List (Edge n)} {p : Edge n} (hp : p ∈ E) :
    p.1 ∈ vt E ∧ p.2 ∈ vt E := by
  induction E with
  | nil => simp at hp
  | cons e E ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [vt]
    · obtain ⟨h1, h2⟩ := ih hp
      simp [vt, h1, h2]

theorem eqvGen_vt {E : List (Edge n)} {a b : Fin (n + 1)}
    (h : Relation.EqvGen (fun a b => (a, b) ∈ E) a b) : a = b ∨ (a ∈ vt E ∧ b ∈ vt E) := by
  induction h with
  | rel a b hab => exact Or.inr (mem_vt_of_mem hab)
  | refl => exact Or.inl rfl
  | symm _ _ _ ih => rcases ih with h | h; exact Or.inl h.symm; exact Or.inr ⟨h.2, h.1⟩
  | trans _ _ _ _ _ ih1 ih2 =>
    rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
    · exact Or.inl (h1.trans h2)
    · subst h1; exact Or.inr h2
    · subst h2; exact Or.inr h1
    · exact Or.inr ⟨h1.1, h2.2⟩

theorem card_vt_le (E : List (Edge n)) (h : ∀ p ∈ E, p.1 ≠ p.2) :
    (vt E).card ≤ 2 * rank E := by
  induction E with
  | nil => simp [vt, rank]
  | cons e E ih =>
    have ih' := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    by_cases hI : Implied E e
    · rcases eqvGen_vt hI with he | ⟨h1, h2⟩
      · exact absurd he (h e (List.mem_cons_self ..))
      · simp only [vt, rank, hI, ite_true, add_zero, Finset.insert_eq_of_mem h2,
          Finset.insert_eq_of_mem h1]
        exact ih'
    · simp only [vt, rank, hI, ite_false]
      calc (insert e.1 (insert e.2 (vt E))).card ≤ (insert e.2 (vt E)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (vt E).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ 2 * (rank E + 1) := by omega

theorem rank_bound (E : List (Edge n)) (hE : E.Nodup) (h : ∀ p ∈ E, p.1 ≠ p.2) :
    E.length ≤ 4 * rank E ^ 2 := by
  have hsub : E.toFinset ⊆ vt E ×ˢ vt E := by
    intro p hp
    rw [List.mem_toFinset] at hp
    obtain ⟨h1, h2⟩ := mem_vt_of_mem hp
    exact Finset.mem_product.mpr ⟨h1, h2⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product, List.toFinset_card_of_nodup hE] at hc
  have hv := card_vt_le E h
  calc E.length ≤ (vt E).card * (vt E).card := hc
    _ ≤ (2 * rank E) * (2 * rank E) := Nat.mul_le_mul hv hv
    _ = 4 * rank E ^ 2 := by ring

end BWCount

section BWCore

open Classical

variable {n t : ℕ}

theorem covLE_mono {B B' : Set (Half n t)} {x : Half n t} {d d' : ℕ} (hB : B' ⊆ B)
    (hd : d ≤ d') (h : CovLE B x d) : CovLE B' x d' := by
  obtain ⟨S, hS, hc, hy⟩ := h
  exact ⟨S, hS, hc.trans hd, fun y hy' => hy y (hB hy')⟩

theorem covLE_union {B B₁ B₂ : Set (Half n t)} {x : Half n t} {d₁ d₂ : ℕ}
    (hB : B ⊆ B₁ ∪ B₂) (h₁ : CovLE B₁ x d₁) (h₂ : CovLE B₂ x d₂) : CovLE B x (d₁ + d₂) := by
  obtain ⟨S₁, hS₁, hc₁, hy₁⟩ := h₁
  obtain ⟨S₂, hS₂, hc₂, hy₂⟩ := h₂
  refine ⟨S₁ ∪ S₂, Finset.union_subset hS₁ hS₂,
    (Finset.card_union_le _ _).trans (Nat.add_le_add hc₁ hc₂), ?_⟩
  intro y hy
  rcases hB hy with h | h
  · obtain ⟨p, hp, e⟩ := hy₁ y h
    exact ⟨p, Finset.mem_union_left _ hp, e⟩
  · obtain ⟨p, hp, e⟩ := hy₂ y h
    exact ⟨p, Finset.mem_union_right _ hp, e⟩

theorem covLE_cond {C : Set (Half n t)} {y : Half n t} {d : ℕ} {P : Prop}
    (h : P → CovLE C y d) : CovLE {x | x ∈ C ∧ P} y d := by
  by_cases hP : P
  · exact covLE_mono (fun x hx => hx.1) le_rfl (h hP)
  · exact ⟨∅, Finset.empty_subset _, Nat.zero_le _, fun z hz => absurd hz.2 hP⟩

theorem mem_coll {x : Half n t} {p : Edge n} : p ∈ Coll x ↔ p.1 ≠ p.2 ∧ x p.1 = x p.2 := by
  simp [Coll]

theorem core_sat_eqvGen {E : List (Edge n)} {x : Half n t} (hx : Sat E x) :
    ∀ a b, Relation.EqvGen (fun a b => (a, b) ∈ E) a b → x a = x b := by
  intro a b h
  induction h with
  | rel a b h => exact hx (a, b) h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sat_implied {E : List (Edge n)} {x : Half n t} (hx : Sat E x) {p : Edge n}
    (hp : Implied E p) : x p.1 = x p.2 :=
  core_sat_eqvGen hx p.1 p.2 hp

noncomputable def Bad (k : ℕ) (A B : Set (Half n t)) (E : List (Edge n)) : Finset (Half n t) :=
  Finset.univ.filter fun x => x ∈ A ∧ Sat E x ∧
    ∀ S ⊆ Coll x, S.card + E.length < k → ¬ ∀ y ∈ B, ∃ p ∈ S, y p.1 = y p.2

theorem mem_bad {k : ℕ} {A B : Set (Half n t)} {E : List (Edge n)} {x : Half n t} :
    x ∈ Bad k A B E ↔ x ∈ A ∧ Sat E x ∧
      ∀ S ⊆ Coll x, S.card + E.length < k → ¬ ∀ y ∈ B, ∃ p ∈ S, y p.1 = y p.2 := by
  simp [Bad]

theorem bad_child {k : ℕ} {A B : Set (Half n t)} {E : List (Edge n)} {x : Half n t}
    (hx : x ∈ Bad k A B E) {p : Edge n} (hp : p.1 ≠ p.2) (hxp : x p.1 = x p.2) :
    x ∈ Bad k A {z | z ∈ B ∧ z p.1 ≠ z p.2} (p :: E) := by
  rw [mem_bad] at hx ⊢
  obtain ⟨hA, hS, hc⟩ := hx
  refine ⟨hA, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hxp
    · exact hS q hq
  · intro S hSc hcard hcov
    apply hc (insert p S) (Finset.insert_subset (mem_coll.2 ⟨hp, hxp⟩) hSc)
    · have := Finset.card_insert_le p S
      simp only [List.length_cons] at hcard
      omega
    · intro z hz
      by_cases hzp : z p.1 = z p.2
      · exact ⟨p, Finset.mem_insert_self _ _, hzp⟩
      · obtain ⟨q, hq, e⟩ := hcov z ⟨hz, hzp⟩
        exact ⟨q, Finset.mem_insert_of_mem hq, e⟩

theorem bad_bound (k r0 : ℕ) (hk : 4 * k ≤ 2 ^ t) (hr : ∀ r, k ≤ 4 * r ^ 2 → r0 ≤ r)
    (A B : Set (Half n t)) (hB : ∀ y ∈ B, CovLE A y (2 * k)) :
    ∀ m (E : List (Edge n)) (B' : Set (Half n t)), B' ⊆ B → k - E.length = m →
      E.length ≤ k → E.Nodup → (∀ p ∈ E, p.1 ≠ p.2) → (∀ y ∈ B', ∀ p ∈ E, y p.1 ≠ y p.2) →
      (Bad k A B' E).card * (2 * k) ^ rank E * 2 ^ r0 ≤ Fintype.card (Half n t) := by
  intro m
  induction m with
  | zero =>
    intro E B' _ hm hle hnd hne _
    have hlen : E.length = k := by omega
    have hrk : r0 ≤ rank E := hr _ (hlen ▸ rank_bound E hnd hne)
    have hsub : Bad k A B' E ⊆ Finset.univ.filter fun x : Half n t => Sat E x := by
      intro x hx
      rw [mem_bad] at hx
      simpa using hx.2.1
    have h1 := Finset.card_le_card hsub
    have h2 := eqd_rank (t := t) E
    have h3 : (2 * k) ^ rank E * 2 ^ r0 ≤ (2 ^ t) ^ rank E := by
      calc (2 * k) ^ rank E * 2 ^ r0 ≤ (2 * k) ^ rank E * 2 ^ rank E :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hrk)
        _ = (2 * k * 2) ^ rank E := (mul_pow _ _ _).symm
        _ ≤ (2 ^ t) ^ rank E := Nat.pow_le_pow_left (by omega) _
    calc (Bad k A B' E).card * (2 * k) ^ rank E * 2 ^ r0
        = (Bad k A B' E).card * ((2 * k) ^ rank E * 2 ^ r0) := by ring
      _ ≤ _ * (2 ^ t) ^ rank E := Nat.mul_le_mul h1 h3
      _ ≤ _ := h2
  | succ m ih =>
    intro E B' hB' hm hle hnd hne hdiff
    have hlt : E.length < k := by omega
    by_cases hy : ∃ y, y ∈ B'
    · obtain ⟨y, hyB⟩ := hy
      obtain ⟨P, hPc, hPcard, hPcov⟩ := hB y (hB' hyB)
      have hPne : ∀ p ∈ P, p.1 ≠ p.2 := fun p hp => (mem_coll.1 (hPc hp)).1
      have hPE : ∀ p ∈ P, p ∉ E := fun p hp hpE =>
        hdiff y hyB p hpE (mem_coll.1 (hPc hp)).2
      have hchild : ∀ p ∈ P, (Bad k A {z | z ∈ B' ∧ z p.1 ≠ z p.2} (p :: E)).card *
          (2 * k) ^ rank (p :: E) * 2 ^ r0 ≤ Fintype.card (Half n t) := by
        intro p hp
        apply ih (p :: E) {z | z ∈ B' ∧ z p.1 ≠ z p.2} (fun z hz => hB' hz.1)
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega
        · exact List.nodup_cons.2 ⟨hPE p hp, hnd⟩
        · intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact hPne _ hp
          · exact hne q hq
        · intro z hz q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact hz.2
          · exact hdiff z hz.1 q hq
      have hin : ∀ x ∈ Bad k A B' E, ∃ p ∈ P, x p.1 = x p.2 := by
        intro x hx
        rw [mem_bad] at hx
        exact hPcov x hx.1
      by_cases himp : ∃ p ∈ P, Implied E p
      · obtain ⟨p, hp, hpi⟩ := himp
        have hsub : Bad k A B' E ⊆ Bad k A {z | z ∈ B' ∧ z p.1 ≠ z p.2} (p :: E) := by
          intro x hx
          have hsat : Sat E x := (mem_bad.1 hx).2.1
          exact bad_child hx (hPne p hp) (sat_implied hsat hpi)
        have hrk : rank (p :: E) = rank E := by simp [rank, hpi]
        have h0 := hchild p hp
        rw [hrk] at h0
        refine le_trans ?_ h0
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Finset.card_le_card hsub))
      · push Not at himp
        have hsub : Bad k A B' E ⊆
            P.biUnion fun p => Bad k A {z | z ∈ B' ∧ z p.1 ≠ z p.2} (p :: E) := by
          intro x hx
          obtain ⟨p, hp, hxp⟩ := hin x hx
          exact Finset.mem_biUnion.2 ⟨p, hp, bad_child hx (hPne p hp) hxp⟩
        have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        have hrk : ∀ p ∈ P, rank (p :: E) = rank E + 1 := fun p hp => by
          simp [rank, himp p hp]
        have h2 : (Bad k A B' E).card * (2 * k) ^ (rank E + 1) * 2 ^ r0 ≤
            P.card * Fintype.card (Half n t) := by
          calc (Bad k A B' E).card * (2 * k) ^ (rank E + 1) * 2 ^ r0
              = (Bad k A B' E).card * ((2 * k) ^ (rank E + 1) * 2 ^ r0) := by ring
            _ ≤ (∑ p ∈ P, (Bad k A {z | z ∈ B' ∧ z p.1 ≠ z p.2} (p :: E)).card) *
                ((2 * k) ^ (rank E + 1) * 2 ^ r0) := Nat.mul_le_mul_right _ h1
            _ = ∑ p ∈ P, (Bad k A {z | z ∈ B' ∧ z p.1 ≠ z p.2} (p :: E)).card *
                (2 * k) ^ rank (p :: E) * 2 ^ r0 := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun p hp => ?_
                rw [hrk p hp]; ring
            _ ≤ ∑ p ∈ P, Fintype.card (Half n t) := Finset.sum_le_sum hchild
            _ = P.card * Fintype.card (Half n t) := by rw [Finset.sum_const, smul_eq_mul]
        have hkpos : 0 < 2 * k := by omega
        refine Nat.le_of_mul_le_mul_right ?_ hkpos
        calc (Bad k A B' E).card * (2 * k) ^ rank E * 2 ^ r0 * (2 * k)
            = (Bad k A B' E).card * (2 * k) ^ (rank E + 1) * 2 ^ r0 := by ring
          _ ≤ P.card * Fintype.card (Half n t) := h2
          _ ≤ (2 * k) * Fintype.card (Half n t) := Nat.mul_le_mul_right _ hPcard
          _ = Fintype.card (Half n t) * (2 * k) := by ring
    · push Not at hy
      have hemp : Bad k A B' E = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        rw [mem_bad] at hx
        exact hx.2.2 ∅ (Finset.empty_subset _) (by simpa using hlt)
          (fun z hz => absurd hz (hy z))
      simp [hemp]

theorem core (k r0 : ℕ) (hk : 4 * k ≤ 2 ^ t) (hr : ∀ r, k ≤ 4 * r ^ 2 → r0 ≤ r)
    (A B : Set (Half n t)) (hB : ∀ y ∈ B, CovLE A y (2 * k)) :
    (Finset.univ.filter fun x : Half n t => x ∈ A ∧ ¬ CovLE B x (k - 1)).card * 2 ^ r0 ≤
      Fintype.card (Half n t) := by
  have h := bad_bound k r0 hk hr A B hB k [] B subset_rfl (by simp) (by simp) List.nodup_nil
    (by simp) (by simp)
  have hsub : (Finset.univ.filter fun x : Half n t => x ∈ A ∧ ¬ CovLE B x (k - 1)) ⊆
      Bad k A B [] := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [mem_bad]
    refine ⟨hx.1, fun p hp => by simp at hp, ?_⟩
    intro S hS hc hcov
    exact hx.2 ⟨S, hS, by simp at hc; omega, hcov⟩
  simp only [rank, pow_zero, mul_one] at h
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans h

abbrev St (n t : ℕ) : Type := Set (Half n t) × Set (Half n t)

def stepX (k : ℕ) (AB st : St n t) : Set (Half n t) :=
  {x | x ∈ st.1 ∧ (x ∈ AB.1 → CovLE (AB.2 ∩ st.2) x (k - 1))}

def step (k : ℕ) (AB st : St n t) : St n t :=
  (stepX k AB st, {y | y ∈ st.2 ∧ (y ∈ AB.2 → CovLE (AB.1 ∩ stepX k AB st) y (k - 1))})

def run (k : ℕ) (σ : List (St n t)) : St n t :=
  σ.foldr (step k) (Set.univ, Set.univ)

theorem mem_step1 {k : ℕ} {AB st : St n t} {x : Half n t} :
    x ∈ (step k AB st).1 ↔ x ∈ st.1 ∧ (x ∈ AB.1 → CovLE (AB.2 ∩ st.2) x (k - 1)) := Iff.rfl

theorem mem_step2 {k : ℕ} {AB st : St n t} {y : Half n t} :
    y ∈ (step k AB st).2 ↔
      y ∈ st.2 ∧ (y ∈ AB.2 → CovLE (AB.1 ∩ (step k AB st).1) y (k - 1)) := Iff.rfl

def Inv (k : ℕ) (ρ : List (St n t)) (st : St n t) : Prop :=
  ∀ AB ∈ ρ, (∀ x ∈ AB.1 ∩ st.1, CovLE (AB.2 ∩ st.2) x (k - 1)) ∧
    (∀ y ∈ AB.2 ∩ st.2, CovLE (AB.1 ∩ st.1) y (k - 1))

theorem inv_run (k : ℕ) : ∀ ρ : List (St n t), Inv k ρ (run k ρ)
  | [] => fun _ h => absurd h (List.not_mem_nil)
  | AB :: ρ => by
    have ih := inv_run k ρ
    have hrun : run k (AB :: ρ) = step k AB (run k ρ) := rfl
    rw [hrun]
    have h1 : (step k AB (run k ρ)).1 ⊆ (run k ρ).1 := fun x hx => (mem_step1.1 hx).1
    have h2 : (step k AB (run k ρ)).2 ⊆ (run k ρ).2 := fun y hy => (mem_step2.1 hy).1
    intro AB' hAB'
    rcases List.mem_cons.1 hAB' with rfl | hAB'
    · refine ⟨fun x hx => ?_, fun y hy => (mem_step2.1 hy.2).2 hy.1⟩
      exact covLE_mono (Set.inter_subset_inter_right _ h2) le_rfl ((mem_step1.1 hx.2).2 hx.1)
    · refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · exact covLE_mono (Set.inter_subset_inter_right _ h2) le_rfl
          ((ih AB' hAB').1 x ⟨hx.1, h1 hx.2⟩)
      · exact covLE_mono (Set.inter_subset_inter_right _ h1) le_rfl
          ((ih AB' hAB').2 y ⟨hy.1, h2 hy.2⟩)

noncomputable def cnt (S : Set (Half n t)) : ℕ := (Finset.univ.filter fun x => x ∈ S).card

theorem node_bound (k r0 : ℕ) (hk : 4 * k ≤ 2 ^ t) (hr : ∀ r, k ≤ 4 * r ^ 2 → r0 ≤ r)
    (AB st : St n t) (hy : ∀ y ∈ AB.2 ∩ st.2, CovLE (AB.1 ∩ st.1) y (2 * k)) :
    cnt st.1 * 2 ^ r0 ≤ cnt (step k AB st).1 * 2 ^ r0 + Fintype.card (Half n t) ∧
    cnt st.2 * 2 ^ r0 ≤ cnt (step k AB st).2 * 2 ^ r0 + Fintype.card (Half n t) := by
  constructor
  · have hc := core k r0 hk hr (AB.1 ∩ st.1) (AB.2 ∩ st.2) hy
    have hsub : (Finset.univ.filter fun x => x ∈ st.1) ⊆
        (Finset.univ.filter fun x => x ∈ (step k AB st).1) ∪
        (Finset.univ.filter fun x : Half n t =>
          x ∈ AB.1 ∩ st.1 ∧ ¬ CovLE (AB.2 ∩ st.2) x (k - 1)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
      by_cases h : x ∈ AB.1 → CovLE (AB.2 ∩ st.2) x (k - 1)
      · exact Or.inl (mem_step1.2 ⟨hx, h⟩)
      · push Not at h
        exact Or.inr ⟨⟨h.1, hx⟩, h.2⟩
    have h0 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    unfold cnt
    calc _ ≤ ((Finset.univ.filter fun x => x ∈ (step k AB st).1).card +
          (Finset.univ.filter fun x : Half n t =>
            x ∈ AB.1 ∩ st.1 ∧ ¬ CovLE (AB.2 ∩ st.2) x (k - 1)).card) * 2 ^ r0 :=
          Nat.mul_le_mul_right _ h0
      _ = _ := add_mul _ _ _
      _ ≤ _ := by convert Nat.add_le_add_left hc _
  · have hx : ∀ x ∈ AB.1 ∩ (step k AB st).1, CovLE (AB.2 ∩ st.2) x (2 * k) := fun x hx =>
      covLE_mono subset_rfl (by omega) ((mem_step1.1 hx.2).2 hx.1)
    have hc := core k r0 hk hr (AB.2 ∩ st.2) (AB.1 ∩ (step k AB st).1) hx
    have hsub : (Finset.univ.filter fun y => y ∈ st.2) ⊆
        (Finset.univ.filter fun y => y ∈ (step k AB st).2) ∪
        (Finset.univ.filter fun y : Half n t =>
          y ∈ AB.2 ∩ st.2 ∧ ¬ CovLE (AB.1 ∩ (step k AB st).1) y (k - 1)) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hy ⊢
      by_cases h : y ∈ AB.2 → CovLE (AB.1 ∩ (step k AB st).1) y (k - 1)
      · exact Or.inl (mem_step2.2 ⟨hy, h⟩)
      · push Not at h
        exact Or.inr ⟨⟨h.1, hy⟩, h.2⟩
    have h0 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    unfold cnt
    calc _ ≤ ((Finset.univ.filter fun y => y ∈ (step k AB st).2).card +
          (Finset.univ.filter fun y : Half n t =>
            y ∈ AB.2 ∩ st.2 ∧ ¬ CovLE (AB.1 ∩ (step k AB st).1) y (k - 1)).card) * 2 ^ r0 :=
          Nat.mul_le_mul_right _ h0
      _ = _ := add_mul _ _ _
      _ ≤ _ := by convert Nat.add_le_add_left hc _

theorem total (k r0 : ℕ) (hk1 : 0 < k) (hk : 4 * k ≤ 2 ^ t)
    (hr : ∀ r, k ≤ 4 * r ^ 2 → r0 ≤ r) {ρ : List (St n t)} (h : ADag n t ρ) :
    Fintype.card (Half n t) * 2 ^ r0 ≤
        cnt (run k ρ).1 * 2 ^ r0 + ρ.length * Fintype.card (Half n t) ∧
      Fintype.card (Half n t) * 2 ^ r0 ≤
        cnt (run k ρ).2 * 2 ^ r0 + ρ.length * Fintype.card (Half n t) := by
  induction h with
  | nil =>
    have hu : cnt (Set.univ : Set (Half n t)) = Fintype.card (Half n t) := by
      simp [cnt]
    have hr0 : run k ([] : List (St n t)) = (Set.univ, Set.univ) := rfl
    rw [hr0]
    simp [hu]
  | @sink ρ A B i j hρ hij hA hB ih =>
    have hy : ∀ y ∈ B ∩ (run k ρ).2, CovLE (A ∩ (run k ρ).1) y (2 * k) := by
      intro y hy
      refine ⟨{(i, j)}, ?_, ?_, ?_⟩
      · rw [Finset.singleton_subset_iff, mem_coll]; exact ⟨hij, hB y hy.1⟩
      · rw [Finset.card_singleton]; omega
      · intro x hx; exact ⟨(i, j), Finset.mem_singleton_self _, hA x hx.1⟩
    obtain ⟨h1, h2⟩ := node_bound k r0 hk hr (A, B) (run k ρ) hy
    obtain ⟨ih1, ih2⟩ := ih
    have hrun : run k ((A, B) :: ρ) = step k (A, B) (run k ρ) := rfl
    rw [hrun, List.length_cons]
    constructor <;> nlinarith
  | @split ρ A B A₁ B₁ A₂ B₂ hρ hm₁ hm₂ hsub ih =>
    have hinv := inv_run k ρ
    have hy : ∀ y ∈ B ∩ (run k ρ).2, CovLE (A ∩ (run k ρ).1) y (2 * k) := by
      intro y hy
      have c1 : CovLE {x | x ∈ A₁ ∩ (run k ρ).1 ∧ y ∈ B₁} y (k - 1) :=
        covLE_cond fun hyB => (hinv _ hm₁).2 y ⟨hyB, hy.2⟩
      have c2 : CovLE {x | x ∈ A₂ ∩ (run k ρ).1 ∧ y ∈ B₂} y (k - 1) :=
        covLE_cond fun hyB => (hinv _ hm₂).2 y ⟨hyB, hy.2⟩
      refine covLE_mono subset_rfl (by omega) (covLE_union ?_ c1 c2)
      intro x hx
      rcases hsub (Set.mk_mem_prod hx.1 hy.1) with h | h
      · exact Or.inl ⟨⟨h.1, hx.2⟩, h.2⟩
      · exact Or.inr ⟨⟨h.1, hx.2⟩, h.2⟩
    obtain ⟨h1, h2⟩ := node_bound k r0 hk hr (A, B) (run k ρ) hy
    obtain ⟨ih1, ih2⟩ := ih
    have hrun : run k ((A, B) :: ρ) = step k (A, B) (run k ρ) := rfl
    rw [hrun, List.length_cons]
    constructor <;> nlinarith

theorem root (k : ℕ) (σ : List (St n t)) (hroot : ((Set.univ, Set.univ) : St n t) ∈ σ) :
    cnt (run k σ).1 = 0 ∨ cnt (run k σ).2 * 2 ^ t ≤ (k - 1) * Fintype.card (Half n t) := by
  by_cases hx : ∃ x, x ∈ (run k σ).1
  · right
    obtain ⟨x, hx⟩ := hx
    obtain ⟨S, hS, hcard, hcov⟩ := (inv_run k σ _ hroot).1 x ⟨trivial, hx⟩
    have hsub : (Finset.univ.filter fun y => y ∈ (run k σ).2) ⊆
        S.biUnion fun p => Finset.univ.filter fun y : Half n t => y p.1 = y p.2 := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨p, hp, e⟩ := hcov y ⟨trivial, hy⟩
      exact Finset.mem_biUnion.2 ⟨p, hp, by simp [e]⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    unfold cnt
    calc _ ≤ (∑ p ∈ S, (Finset.univ.filter fun y : Half n t => y p.1 = y p.2).card) * 2 ^ t :=
          Nat.mul_le_mul_right _ h1
      _ = ∑ p ∈ S, Fintype.card (Half n t) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun p hp => eqd_pair p.1 p.2 (mem_coll.1 (hS hp)).1
      _ = S.card * Fintype.card (Half n t) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hcard
  · left
    push Not at hx
    simp [cnt, hx]

theorem lower (k r0 : ℕ) (hk1 : 0 < k) (hk : 4 * k = 2 ^ t) (hr0 : 1 ≤ r0)
    (hr : ∀ r, k ≤ 4 * r ^ 2 → r0 ≤ r) (σ : List (St n t)) (h : ADagFor n t σ) :
    2 ^ (r0 - 1) ≤ σ.length := by
  obtain ⟨h1, h2⟩ := total k r0 hk1 hk.le hr h.1
  have hN : 0 < Fintype.card (Half n t) := Fintype.card_pos
  have hP : 2 ^ r0 = 2 * 2 ^ (r0 - 1) := by
    rw [← pow_succ']; congr 1; omega
  set N := Fintype.card (Half n t)
  set L := σ.length
  set P := 2 ^ r0
  set Q := 2 ^ (r0 - 1)
  rcases root k σ h.2 with hX | hY
  · rw [hX, zero_mul, zero_add, mul_comm L] at h1
    have := Nat.le_of_mul_le_mul_left h1 hN
    omega
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hY
    rw [← hk] at hY
    set c := cnt (run (k' + 1) σ).2
    have e1 : N * (4 * (k' + 1) * P) ≤ N * (k' * P + 4 * (k' + 1) * L) := by
      calc N * (4 * (k' + 1) * P) = 4 * (k' + 1) * (N * P) := by ring
        _ ≤ 4 * (k' + 1) * (c * P + L * N) := Nat.mul_le_mul_left _ h2
        _ = c * (4 * (k' + 1)) * P + N * (4 * (k' + 1) * L) := by ring
        _ ≤ k' * N * P + N * (4 * (k' + 1) * L) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hY) _
        _ = N * (k' * P + 4 * (k' + 1) * L) := by ring
    have e2 := Nat.le_of_mul_le_mul_left e1 hN
    have e3 : (k' + 1) * (3 * P) ≤ (k' + 1) * (4 * L) := by nlinarith
    have e4 := Nat.le_of_mul_le_mul_left e3 (Nat.succ_pos k')
    omega

theorem adag_lower' (s : ℕ) (σ : List (Set (Half (16 ^ (s + 1)) (2 * s + 2)) ×
    Set (Half (16 ^ (s + 1)) (2 * s + 2)))) (h : ADagFor (16 ^ (s + 1)) (2 * s + 2) σ) :
    2 ^ (2 ^ (s - 1) - 1) ≤ σ.length := by
  rcases s with _ | s
  · simp only [Nat.zero_sub, pow_zero, Nat.sub_self]; exact List.length_pos_of_mem h.2
  · have hk : 4 * 4 ^ (s + 1) = 2 ^ (2 * (s + 1) + 2) := by
      rw [show 2 * (s + 1) + 2 = 2 * (s + 2) by ring, pow_mul]
      norm_num [pow_succ]
      ring
    have hr : ∀ r, 4 ^ (s + 1) ≤ 4 * r ^ 2 → 2 ^ s ≤ r := by
      intro r hr'
      have h4 : (2 ^ s) ^ 2 ≤ r ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
        rw [pow_succ] at hr'
        omega
      by_contra hlt
      push Not at hlt
      have := Nat.pow_lt_pow_left hlt (two_ne_zero)
      omega
    have := lower (4 ^ (s + 1)) (2 ^ s) (by positivity) hk Nat.one_le_two_pow hr σ h
    rw [Nat.add_sub_cancel]
    exact this

end BWCore

section BWBridge

open Classical

section Split

variable {n l t : ℕ}

def xPart (hl : 2 * t = l) (a : Fin (n + 1) × Fin l → Bool) : Half n t :=
  fun i c => a (i, ⟨c.val, by omega⟩)

def yPart (hl : 2 * t = l) (a : Fin (n + 1) × Fin l → Bool) : Half n t :=
  fun i c => a (i, ⟨t + c.val, by omega⟩)

def joinPart (hl : 2 * t = l) (x y : Half n t) : Fin (n + 1) × Fin l → Bool :=
  fun v => if h : v.2.val < t then x v.1 ⟨v.2.val, h⟩ else y v.1 ⟨v.2.val - t, by omega⟩

theorem xPart_join (hl : 2 * t = l) (x y : Half n t) : xPart hl (joinPart hl x y) = x := by
  funext i c
  simp [xPart, joinPart, c.isLt]

theorem yPart_join (hl : 2 * t = l) (x y : Half n t) : yPart hl (joinPart hl x y) = y := by
  funext i c
  simp [yPart, joinPart]

theorem mix_eq_join (hl : 2 * t = l) (a b : Fin (n + 1) × Fin l → Bool) :
    PEqualNP.Search.mix (fun v : Fin (n + 1) × Fin l => decide (2 * v.2.val < l)) a b =
      joinPart hl (xPart hl a) (yPart hl b) := by
  funext v
  obtain ⟨i, c, hc⟩ := v
  simp only [PEqualNP.Search.mix, joinPart, xPart, yPart]
  by_cases h : c < t
  · have : 2 * c < l := by omega
    simp [h, this]
  · have : ¬ 2 * c < l := by omega
    simp only [this, decide_false, h, dite_false]
    simp only [Bool.false_eq_true, ite_false]
    congr 2
    apply Fin.ext
    simp only
    omega

def proj (hl : 2 * t = l) (R : Set (Fin (n + 1) × Fin l → Bool)) :
    Set (Half n t) × Set (Half n t) :=
  (xPart hl '' R, yPart hl '' R)

theorem join_mem_of_mem (hl : 2 * t = l) {R : Set (Fin (n + 1) × Fin l → Bool)}
    (hR : PEqualNP.Search.IsRect (fun v : Fin (n + 1) × Fin l => decide (2 * v.2.val < l)) R)
    {x y : Half n t} (hx : x ∈ xPart hl '' R) (hy : y ∈ yPart hl '' R) :
    joinPart hl x y ∈ R := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [← mix_eq_join hl]
  exact hR a ha b hb

theorem isRect_of_mem {V : Type} {side : V → Bool}
    {F : Set (PEqualNP.ProofComplexity.Clause V)} {ρ : List (Set (V → Bool))}
    (h : PEqualNP.Search.IsRectDag side F ρ) : ∀ R ∈ ρ, PEqualNP.Search.IsRect side R := by
  induction h with
  | nil => simp
  | sink _ hR _ ih =>
    intro R' hR'
    rcases List.mem_cons.1 hR' with rfl | h'
    · exact hR
    · exact ih R' h'
  | split _ hR _ _ _ ih =>
    intro R' hR'
    rcases List.mem_cons.1 hR' with rfl | h'
    · exact hR
    · exact ih R' h'

theorem adag_map (hl : 2 * t = l) {ρ : List (Set (Fin (n + 1) × Fin l → Bool))}
    (h : PEqualNP.Search.IsRectDag (fun v : Fin (n + 1) × Fin l => decide (2 * v.2.val < l))
      (PEqualNP.ProofComplexity.BPHP (n + 1) l) ρ) :
    ADag n t (ρ.map (proj hl)) := by
  induction h with
  | nil => exact ADag.nil
  | @sink ρ R _ _ hC ih =>
    obtain ⟨C, ⟨i, i', α, hii', rfl⟩, hfal⟩ := hC
    have key : ∀ a ∈ R, ∀ b : Fin l, a (i, b) = α b ∧ a (i', b) = α b := by
      intro a ha b
      have hna := hfal a ha
      simp only [PEqualNP.ProofComplexity.ClauseSat, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and] at hna
      have hb : ∀ j, (∃ b', ((j, b'), !α b') = ((j, b), !α b)) → (j = i ∨ j = i') →
          a (j, b) = α b := by
        intro j hj hji
        by_contra hne
        refine hna ⟨((j, b), !α b), ?_, ?_⟩
        · rcases hji with rfl | rfl
          · exact Or.inl hj
          · exact Or.inr hj
        · show a (j, b) = !α b
          revert hne
          generalize a (j, b) = u
          generalize α b = w
          cases u <;> cases w <;> simp
      exact ⟨hb i ⟨b, rfl⟩ (Or.inl rfl), hb i' ⟨b, rfl⟩ (Or.inr rfl)⟩
    refine ADag.sink i i' ih hii' ?_ ?_
    · rintro x ⟨a, ha, rfl⟩
      funext c
      simp only [xPart]
      rw [(key a ha _).1, (key a ha _).2]
    · rintro y ⟨a, ha, rfl⟩
      funext c
      simp only [yPart]
      rw [(key a ha _).1, (key a ha _).2]
  | @split ρ R R₁ R₂ _ hR h₁ h₂ hsub ih =>
    refine ADag.split (A₁ := (proj hl R₁).1) (B₁ := (proj hl R₁).2) (A₂ := (proj hl R₂).1)
      (B₂ := (proj hl R₂).2) ih (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂) ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hj := hsub (join_mem_of_mem hl hR hx hy)
    rcases hj with hj | hj
    · left
      exact ⟨⟨_, hj, xPart_join hl x y⟩, ⟨_, hj, yPart_join hl x y⟩⟩
    · right
      exact ⟨⟨_, hj, xPart_join hl x y⟩, ⟨_, hj, yPart_join hl x y⟩⟩

theorem proj_univ (hl : 2 * t = l) :
    proj hl (Set.univ : Set (Fin (n + 1) × Fin l → Bool)) =
      ((Set.univ : Set (Half n t)), (Set.univ : Set (Half n t))) := by
  simp only [proj, Set.image_univ, Prod.mk.injEq]
  refine ⟨Set.eq_univ_of_forall fun x => ⟨joinPart hl x x, xPart_join hl x x⟩,
    Set.eq_univ_of_forall fun y => ⟨joinPart hl y y, yPart_join hl y y⟩⟩

theorem rectDag_to_adag_gen (hl : 2 * t = l) {ρ : List (Set (Fin (n + 1) × Fin l → Bool))}
    (h : PEqualNP.Search.IsRectDagFor
      (fun v : Fin (n + 1) × Fin l => decide (2 * v.2.val < l))
      (PEqualNP.ProofComplexity.BPHP (n + 1) l) ρ) :
    ∃ σ, ADagFor n t σ ∧ σ.length ≤ ρ.length := by
  refine ⟨ρ.map (proj hl), ⟨adag_map hl h.1, ?_⟩, by simp⟩
  rw [← proj_univ hl]
  exact List.mem_map_of_mem h.2

end Split

theorem two_pow_eq_sixteen_pow (s : ℕ) : 2 ^ (4 * s + 4) = 16 ^ (s + 1) := by
  rw [show 4 * s + 4 = 4 * (s + 1) by ring, pow_mul]
  norm_num

theorem rectDag_to_adag (s : ℕ)
    {ρ : List (Set (Fin (2 ^ (4 * s + 4) + 1) × Fin (4 * s + 4) → Bool))}
    (h : PEqualNP.Search.IsRectDagFor
      (fun v : Fin (2 ^ (4 * s + 4) + 1) × Fin (4 * s + 4) => decide (2 * v.2.val < 4 * s + 4))
      (PEqualNP.ProofComplexity.BPHP (2 ^ (4 * s + 4) + 1) (4 * s + 4)) ρ) :
    ∃ σ, ADagFor (16 ^ (s + 1)) (2 * s + 2) σ ∧ σ.length ≤ ρ.length := by
  have key : ∀ n, n = 16 ^ (s + 1) →
      ∀ ρ : List (Set (Fin (n + 1) × Fin (4 * s + 4) → Bool)),
      PEqualNP.Search.IsRectDagFor
        (fun v : Fin (n + 1) × Fin (4 * s + 4) => decide (2 * v.2.val < 4 * s + 4))
        (PEqualNP.ProofComplexity.BPHP (n + 1) (4 * s + 4)) ρ →
      ∃ σ, ADagFor (16 ^ (s + 1)) (2 * s + 2) σ ∧ σ.length ≤ ρ.length := by
    intro n hn ρ hρ
    subst hn
    exact rectDag_to_adag_gen (by ring) hρ
  exact key _ (two_pow_eq_sixteen_pow s) ρ h

theorem eval_le_sum_mul (p : Polynomial ℕ) {N : ℕ} (hN : 1 ≤ N) :
    p.eval N ≤ (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * N ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right hN (by simp at hi; omega)

theorem two_mul_le_two_pow {A : ℕ} (hA : 1 ≤ A) : 2 * A ≤ 2 ^ A := by
  have h := Nat.lt_two_pow_self (n := A - 1)
  have : 2 ^ A = 2 * 2 ^ (A - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

theorem exists_eval_lt (p : Polynomial ℕ) :
    ∃ s : ℕ, p.eval (16 ^ (s + 1)) < 2 ^ (2 ^ (s - 1) - 1) := by
  set d := p.natDegree
  set C := ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i
  set A := 12 * d + C + 1
  set k := 2 * A
  refine ⟨k + 1, ?_⟩
  have hA : 1 ≤ A := by omega

  have h2A := two_mul_le_two_pow hA
  have hkA : k = 2 * A := rfl
  have hk : 2 ^ k = 2 ^ A * 2 ^ A := by rw [hkA, two_mul, pow_add]
  have hbig : A * k < 2 ^ k := by
    rw [hk]
    have : 2 * A * (2 * A) ≤ 2 ^ A * 2 ^ A := Nat.mul_le_mul h2A h2A
    rw [hkA]
    nlinarith
  have hk1 : 1 ≤ k := by omega
  have hlin : (4 * (k + 1) + 4) * d + C + 1 ≤ A * k := by
    simp only [A]
    nlinarith
  have hexp : C + (4 * (k + 1) + 4) * d < 2 ^ (k + 1 - 1) - 1 := by
    simp only [Nat.add_sub_cancel]
    omega
  calc p.eval (16 ^ (k + 1 + 1)) ≤ C * (16 ^ (k + 1 + 1)) ^ d :=
        eval_le_sum_mul p (Nat.one_le_pow _ _ (by norm_num))
    _ ≤ 2 ^ C * 2 ^ ((4 * (k + 1) + 4) * d) := by
        apply Nat.mul_le_mul (Nat.lt_two_pow_self).le
        rw [← two_pow_eq_sixteen_pow, ← pow_mul]
    _ = 2 ^ (C + (4 * (k + 1) + 4) * d) := by rw [pow_add]
    _ < 2 ^ (2 ^ (k + 1 - 1) - 1) := Nat.pow_lt_pow_right (by norm_num) hexp

theorem bw_superpoly : ∀ p : Polynomial ℕ, ∃ l : ℕ,
    ∀ ρ : List (Set (Fin (2 ^ l + 1) × Fin l → Bool)),
      PEqualNP.Search.IsRectDagFor (fun v : Fin (2 ^ l + 1) × Fin l => decide (2 * v.2.val < l))
        (PEqualNP.ProofComplexity.BPHP (2 ^ l + 1) l) ρ → p.eval (2 ^ l) < ρ.length := by
  intro p
  obtain ⟨s, hs⟩ := exists_eval_lt p
  refine ⟨4 * s + 4, fun ρ hρ => ?_⟩
  obtain ⟨σ, hσ, hlen⟩ := rectDag_to_adag s hρ
  have := adag_lower' s σ hσ
  have e : p.eval (2 ^ (4 * s + 4)) = p.eval (16 ^ (s + 1)) := by
    rw [two_pow_eq_sixteen_pow]
  omega

end BWBridge

section Reduction

open PEqualNP.Search

theorem dag_concat {V : Type} {side : V → Bool} {F : Set (PEqualNP.ProofComplexity.Clause V)}
    {base L : List (Set (V → Bool))} (hL : IsRectDag side F (L ++ base)) :
    ∀ e : List (Set (V → Bool)), IsRectDag side F (e ++ base) →
      IsRectDag side F (e ++ (L ++ base))
  | [], _ => by simpa using hL
  | R :: e, h => by
    cases h with
    | sink h0 hr hc => exact IsRectDag.sink (dag_concat hL e h0) hr hc
    | split h0 hr h1 h2 hs =>
      refine IsRectDag.split (dag_concat hL e h0) hr ?_ ?_ hs
      · rcases List.mem_append.1 h1 with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_append_right _ h)
      · rcases List.mem_append.1 h2 with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_append_right _ h)

theorem harm_gap (u : ℕ) (hu : 0 < u) : ∀ k, k ≤ u →
    (k : ℚ) / u ≤ harmonic u - harmonic (u - k)
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := harm_gap u hu k (by omega)
    have e : u - k = (u - (k + 1)) + 1 := by omega
    rw [e, harmonic_succ] at ih
    have h1 : (1 : ℚ) / u ≤ ((↑(u - (k + 1) + 1 : ℕ)) : ℚ)⁻¹ := by
      rw [one_div]
      apply inv_anti₀
      · have : (1 : ℚ) ≤ ((u - (k + 1) + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega)
        linarith
      · exact_mod_cast (by omega)
    have : ((k + 1 : ℕ) : ℚ) / u = (k : ℚ) / u + 1 / u := by push_cast; ring
    rw [this]
    linarith

theorem harm_add (a : ℕ) : ∀ j, harmonic (a + j) ≤ harmonic a + (j : ℚ) / (a + 1)
  | 0 => by simp
  | j + 1 => by
    have ih := harm_add a j
    rw [← add_assoc, harmonic_succ]
    have h1 : ((↑(a + j + 1 : ℕ)) : ℚ)⁻¹ ≤ 1 / ((a : ℚ) + 1) := by
      rw [one_div]
      apply inv_anti₀
      · positivity
      · push_cast; linarith [(Nat.cast_nonneg j : (0 : ℚ) ≤ j)]
    have : ((j + 1 : ℕ) : ℚ) / ((a : ℚ) + 1) = (j : ℚ) / (a + 1) + 1 / (a + 1) := by
      push_cast; ring
    rw [this]
    linarith

theorem harm_log : ∀ m, 0 < m → harmonic m ≤ 1 + (Nat.log2 m : ℚ)
  | m, hm => by
    rcases Nat.lt_or_ge m 2 with h | h
    · have : m = 1 := by omega
      subst this; simp [harmonic]
    · have hlog : Nat.log2 m = Nat.log2 (m / 2) + 1 := by
        rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
        exact Nat.log_of_one_lt_of_le (by norm_num) h
      have ih := harm_log (m / 2) (by omega)
      have e : m = m / 2 + (m - m / 2) := by omega
      have h2 := harm_add (m / 2) (m - m / 2)
      rw [← e] at h2
      have h3 : ((m - m / 2 : ℕ) : ℚ) / ((m / 2 : ℕ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast (by omega)
      rw [hlog]; push_cast
      linarith
termination_by m => m
decreasing_by omega

theorem yes_rect {V : Type} (side : V → Bool) {n : ℕ} (yes : (V → Bool) → Fin n × Fin n)
    (hmix : ∀ x y, yes (mix side x y) = yes x) (W : Finset (Fin n × Fin n)) :
    IsRect side {z | yes z ∈ W} := by
  intro a ha b _
  simp only [Set.mem_ofPred_eq] at *
  rw [hmix]; exact ha

theorem cover {V : Type} (side : V → Bool) (F : Set (PEqualNP.ProofComplexity.Clause V)) {n : ℕ}
    (yes no : (V → Bool) → Fin n × Fin n) (hmix : ∀ x y, yes (mix side x y) = yes x)
    (base : List (Set (V → Bool))) (I : Finset (Fin n × Fin n))
    (M D : ℕ)
    (hbad : ∀ U : Finset (Fin n × Fin n), U.Nonempty → U ⊆ I →
      ∃ (A B : Finset (Fin n)) (extra : List (Set (V → Bool))),
        (∀ z, ¬ ((no z).1 ∈ A ∧ (no z).2 ∈ B)) ∧
        IsRectDag side F (extra ++ base) ∧
        (∃ R ∈ extra ++ base, ∀ z, (yes z).1 ∈ A → (no z).1 ∉ A → z ∈ R) ∧
        (∃ S ∈ extra ++ base, ∀ z, (yes z).2 ∈ B → (no z).2 ∉ B → z ∈ S) ∧
        M * (extra.length + 2) * U.card < D * (U.filter (fun c => c.1 ∈ A ∧ c.2 ∈ B)).card) :
    ∀ u, ∀ U : Finset (Fin n × Fin n), U.card = u → U.Nonempty → U ⊆ I →
      ∃ L : List (Set (V → Bool)), IsRectDag side F (L ++ base) ∧
        {z | yes z ∈ U} ∈ L ++ base ∧ (M : ℚ) * (L.length + 1) < D * harmonic u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  intro U hU hne hI
  obtain ⟨A, B, extra, h1, h2, ⟨R, hR, hRc⟩, ⟨S, hS, hSc⟩, hlt⟩ := hbad U hne hI
  set P := U.filter (fun c => c.1 ∈ A ∧ c.2 ∈ B) with hP
  set W := U.filter (fun c => ¬ (c.1 ∈ A ∧ c.2 ∈ B)) with hW
  have hcard : P.card + W.card = u := by
    rw [← hU]; exact Finset.card_filter_add_card_filter_not _
  have hu : 0 < u := by rw [← hU]; exact hne.card_pos
  have hk : 0 < P.card := by
    rcases Nat.eq_zero_or_pos P.card with h | h
    · rw [h] at hlt; simp at hlt
    · exact h
  have hq : (M : ℚ) * (extra.length + 2) < D * (harmonic u - harmonic (u - P.card)) := by
    have g := harm_gap u hu P.card (by omega)
    have hlt' : ((M * (extra.length + 2) * u : ℕ) : ℚ) < ((D * P.card : ℕ) : ℚ) := by
      rw [← hU]; exact_mod_cast hlt
    push_cast at hlt'
    have hu' : (0 : ℚ) < u := by exact_mod_cast hu
    have : (M : ℚ) * (extra.length + 2) < D * ((P.card : ℚ) / u) := by
      rw [mul_div_assoc', lt_div_iff₀ hu']; linarith
    calc (M : ℚ) * (extra.length + 2) < D * ((P.card : ℚ) / u) := this
      _ ≤ D * (harmonic u - harmonic (u - P.card)) :=
        mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _)
  have hPRS : ∀ z, yes z ∈ P → z ∈ R ∪ S := by
    intro z hz
    rw [hP, Finset.mem_filter] at hz
    by_cases ha : (no z).1 ∈ A
    · have hb' : (no z).2 ∉ B := fun hb' => h1 z ⟨ha, hb'⟩
      exact Or.inr (hSc z hz.2.2 hb')
    · exact Or.inl (hRc z hz.2.1 ha)
  rcases Nat.eq_zero_or_pos W.card with hw | hw
  ·
    have hWe : W = ∅ := Finset.card_eq_zero.1 hw
    refine ⟨{z | yes z ∈ U} :: extra, ?_, List.mem_cons_self .., ?_⟩
    · refine IsRectDag.split h2 (yes_rect side yes hmix U) hR hS ?_
      intro z hz
      apply hPRS
      rw [hP, Finset.mem_filter]
      refine ⟨hz, ?_⟩
      by_contra hc
      have : yes z ∈ W := by rw [hW, Finset.mem_filter]; exact ⟨hz, hc⟩
      rw [hWe] at this; simp at this
    · have e : u - P.card = 0 := by omega
      rw [e, harmonic_zero, sub_zero] at hq
      simp only [List.length_cons]; push_cast
      linarith
  · have hWlt : W.card < u := by omega
    obtain ⟨L', hL', hmem, hbd⟩ := ih W.card hWlt W rfl (Finset.card_pos.1 hw)
      ((Finset.filter_subset _ _).trans hI)
    have hcat := dag_concat hL' extra h2
    have hsub : ∀ T ∈ extra ++ base, T ∈ extra ++ (L' ++ base) := by
      intro T hT
      rcases List.mem_append.1 hT with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_append_right _ h)
    have hP' : IsRectDag side F ({z | yes z ∈ P} :: (extra ++ (L' ++ base))) :=
      IsRectDag.split hcat (yes_rect side yes hmix P) (hsub R hR) (hsub S hS) hPRS
    refine ⟨{z | yes z ∈ U} :: {z | yes z ∈ P} :: (extra ++ L'), ?_, List.mem_cons_self .., ?_⟩
    · have : ({z | yes z ∈ U} :: {z | yes z ∈ P} :: (extra ++ L')) ++ base =
          {z | yes z ∈ U} :: ({z | yes z ∈ P} :: (extra ++ (L' ++ base))) := by simp
      rw [this]
      refine IsRectDag.split hP' (yes_rect side yes hmix U) (List.mem_cons_self ..)
        (List.mem_cons_of_mem _ (List.mem_append_right _ hmem)) ?_
      intro z hz
      by_cases hc : yes z ∈ P
      · exact Or.inl hc
      · right
        show yes z ∈ W
        rw [hW, Finset.mem_filter]
        refine ⟨hz, fun h => hc ?_⟩
        rw [hP, Finset.mem_filter]; exact ⟨hz, h⟩
    · have e : u - P.card = W.card := by omega
      rw [e] at hq
      simp only [List.length_cons, List.length_append]; push_cast
      nlinarith

end Reduction

end PEqualNP.Outside.L_lib_3200

theorem PEqualNP.Outside.L_lib_3200 :
∀ p : Polynomial ℕ, ∃ l : ℕ,
  let V := Fin (2^l+1) × Fin l
  let X := V → Bool
  let side := fun v : V => decide (2*v.2.val < l)
  let F := PEqualNP.ProofComplexity.BPHP (2^l+1) l
  let K := p.eval (2^l)
  ∀ (n : ℕ) (yes no : X → Fin n × Fin n),
    (∀ x y, yes (PEqualNP.Search.mix side x y) = yes x ∧
      no (PEqualNP.Search.mix side x y) = no y) →
    (∀ z, yes z ≠ no z) →
    ∀ imageCells : Finset (Fin n × Fin n),
      (∀ c, c ∈ imageCells ↔ ∃ z, yes z = c) →
      ∀ base : List (Set X), PEqualNP.Search.IsRectDag side F base → base.length < K →
        ∃ U : Finset (Fin n × Fin n), U.Nonempty ∧ U ⊆ imageCells ∧
          ∀ (A B : Finset (Fin n)) (extra : List (Set X)),
            (∀ z, ¬ ((no z).1 ∈ A ∧ (no z).2 ∈ B)) →
            PEqualNP.Search.IsRectDag side F (extra ++ base) →
            (∃ R ∈ extra ++ base, ∀ z, (yes z).1 ∈ A → (no z).1 ∉ A → z ∈ R) →
            (∃ S ∈ extra ++ base, ∀ z, (yes z).2 ∈ B → (no z).2 ∉ B → z ∈ S) →
            (K-base.length) * (U.filter (fun c => c.1 ∈ A ∧ c.2 ∈ B)).card ≤
              (1 + Nat.log2 imageCells.card) * (extra.length+2) * U.card := by
  intro p
  obtain ⟨l, hl⟩ := PEqualNP.Outside.L_lib_3200.bw_superpoly p
  refine ⟨l, ?_⟩
  intro V X side F K n yes no hmix hne img himg base hbase hblen
  by_contra hcon
  have hbad : ∀ U : Finset (Fin n × Fin n), U.Nonempty → U ⊆ img →
      ∃ (A B : Finset (Fin n)) (extra : List (Set X)),
        (∀ z, ¬ ((no z).1 ∈ A ∧ (no z).2 ∈ B)) ∧
        PEqualNP.Search.IsRectDag side F (extra ++ base) ∧
        (∃ R ∈ extra ++ base, ∀ z, (yes z).1 ∈ A → (no z).1 ∉ A → z ∈ R) ∧
        (∃ S ∈ extra ++ base, ∀ z, (yes z).2 ∈ B → (no z).2 ∉ B → z ∈ S) ∧
        (1 + Nat.log2 img.card) * (extra.length + 2) * U.card <
          (K - base.length) * (U.filter (fun c => c.1 ∈ A ∧ c.2 ∈ B)).card := by
    intro U h1 h2
    by_contra hc
    apply hcon
    refine ⟨U, h1, h2, fun A B extra a b c d => ?_⟩
    by_contra h
    exact hc ⟨A, B, extra, a, b, c, d, by omega⟩
  have hin : ∀ z, yes z ∈ img := fun z => (himg _).2 ⟨z, rfl⟩
  have hne' : img.Nonempty := ⟨_, hin (fun _ => false)⟩
  obtain ⟨L, hL, hmem, hbd⟩ := PEqualNP.Outside.L_lib_3200.cover side F yes no
    (fun x y => (hmix x y).1) base img (1 + Nat.log2 img.card) (K - base.length) hbad
    img.card img rfl hne' subset_rfl
  have huniv : {z | yes z ∈ img} = (Set.univ : Set X) := by
    ext z; simp [hin z]
  rw [huniv] at hmem
  have hK := hl (L ++ base) ⟨hL, hmem⟩
  have hH := PEqualNP.Outside.L_lib_3200.harm_log img.card hne'.card_pos
  have hM : (0 : ℚ) < ((1 + Nat.log2 img.card : ℕ) : ℚ) := by positivity
  have hD : (0 : ℚ) ≤ ((K - base.length : ℕ) : ℚ) := Nat.cast_nonneg _
  have h3 : ((1 + Nat.log2 img.card : ℕ) : ℚ) * (L.length + 1) <
      ((1 + Nat.log2 img.card : ℕ) : ℚ) * ((K - base.length : ℕ) : ℚ) := by
    calc _ < _ := hbd
      _ ≤ ((K - base.length : ℕ) : ℚ) * (1 + (Nat.log2 img.card : ℚ)) :=
        mul_le_mul_of_nonneg_left hH hD
      _ = _ := by push_cast; ring
  have h4 : ((L.length + 1 : ℕ) : ℚ) < ((K - base.length : ℕ) : ℚ) := by
    push_cast; exact lt_of_mul_lt_mul_left h3 hM.le
  have h5 : L.length + 1 < K - base.length := by exact_mod_cast h4
  rw [List.length_append] at hK
  omega
