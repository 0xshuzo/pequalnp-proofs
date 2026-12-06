import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_833_aux

abbrev Q (b c : ℕ) := Fin b × Bool × (Fin c → Bool)
abbrev V (b c : ℕ) := Bool ⊕ Q b c

def par {c : ℕ} (u v : Fin c → Bool) : Bool :=
  decide (Odd (Finset.univ.filter (fun t => u t = true ∧ v t = true)).card)

def blk {b c : ℕ} (x : Fin (b * c) → Bool) (i : Fin b) : Fin c → Bool :=
  fun t => x (finProdFinEquiv (i, t))

def aok {b c : ℕ} (x : Fin (b * c) → Bool) (q : Q b c) : Prop :=
  blk x q.1 = q.2.2 ∧ (q.1.val = 0 → q.2.1 = false)

def eok {b c : ℕ} (y : Fin (b * c) → Bool) (q : Q b c) : Prop :=
  q.1.val + 1 = b → xor q.2.1 (par q.2.2 (blk y q.1)) = true

def link {b c : ℕ} (y : Fin (b * c) → Bool) (q r : Q b c) : Prop :=
  (r.1.val = q.1.val + 1 ∧ r.2.1 = xor q.2.1 (par q.2.2 (blk y q.1))) ∨
  (q.1.val = r.1.val + 1 ∧ q.2.1 = xor r.2.1 (par r.2.2 (blk y r.1))) ∨
  q.1.val + 2 ≤ r.1.val ∨ r.1.val + 2 ≤ q.1.val

def Adj {b c : ℕ} (x y : Fin (b * c) → Bool) : V b c → V b c → Prop
  | .inl a, .inl a' => a ≠ a'
  | .inl false, .inr q => aok x q
  | .inr q, .inl false => aok x q
  | .inl true, .inr q => eok y q
  | .inr q, .inl true => eok y q
  | .inr q, .inr r => link y q r

lemma adj_symm {b c : ℕ} (x y : Fin (b * c) → Bool) (v w : V b c) :
    Adj x y v w → Adj x y w v := by
  rcases v with (_ | _) | q <;> rcases w with (_ | _) | r <;> simp only [Adj] <;> intro h <;>
    first
    | exact h
    | exact Ne.symm h
    | (unfold link at *; tauto)

lemma adj_indep {b c : ℕ} (v w : V b c) :
    (∀ x x' y : Fin (b * c) → Bool, Adj x y v w ↔ Adj x' y v w) ∨
    (∀ x y y' : Fin (b * c) → Bool, Adj x y v w ↔ Adj x y' v w) := by
  rcases v with (_ | _) | q <;> rcases w with (_ | _) | r <;>
    first
    | (left; intros; exact Iff.rfl)
    | (right; intros; exact Iff.rfl)

lemma tri_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

lemma tri_lt {i j M : ℕ} (h : i < j) (hM : j < M) :
    j * (j - 1) / 2 + i < M * (M - 1) / 2 := by
  have h1 := Nat.triangle_succ j
  have h2 := tri_mono (show j + 1 ≤ M by omega)
  omega

lemma tri_inj {i j i' j' : ℕ} (h : i < j) (h' : i' < j')
    (he : j * (j - 1) / 2 + i = j' * (j' - 1) / 2 + i') : j = j' ∧ i = i' := by
  rcases Nat.lt_trichotomy j j' with hl | hl | hl
  · have h1 := Nat.triangle_succ j
    have h2 := tri_mono (show j + 1 ≤ j' by omega)
    omega
  · subst hl; omega
  · have h1 := Nat.triangle_succ j'
    have h2 := tri_mono (show j' + 1 ≤ j by omega)
    omega

noncomputable def enc {b c N : ℕ} (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) :
    List Bool := by
  classical exact (List.ofFn (fun p : Fin (N.choose 2) => decide (∃ i j : Fin N,
    (i : ℕ) < (j : ℕ) ∧ (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) = p.val ∧ Adj x y (σ i) (σ j))))

lemma enc_length {b c N : ℕ} (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) :
    (enc σ x y).length = N.choose 2 := by simp [enc]

lemma enc_getD_lt {b c N : ℕ} (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) (p : ℕ)
    (hp : p < N.choose 2) : (enc σ x y).getD p false = true ↔
      ∃ i j : Fin N, (i : ℕ) < (j : ℕ) ∧
        (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) = p ∧ Adj x y (σ i) (σ j) := by
  simp [enc, List.getD_eq_getElem?_getD, hp]

lemma enc_getD {b c N : ℕ} (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) (i j : Fin N)
    (h : (i : ℕ) < (j : ℕ)) :
    (enc σ x y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true ↔
      Adj x y (σ i) (σ j) := by
  rw [enc_getD_lt σ x y _ (by rw [Nat.choose_two_right]; exact tri_lt h j.isLt)]
  constructor
  · rintro ⟨i', j', h', he, ha⟩
    obtain ⟨hj, hi⟩ := tri_inj h' h he
    rw [Fin.ext hj, Fin.ext hi] at ha
    exact ha
  · intro ha
    exact ⟨i, j, h, rfl, ha⟩

lemma enc_indep {b c N : ℕ} (σ : Fin N ≃ V b c) (p : ℕ) :
    (∀ x x' y : Fin (b * c) → Bool, (enc σ x y).getD p false = (enc σ x' y).getD p false) ∨
    (∀ x y y' : Fin (b * c) → Bool, (enc σ x y).getD p false = (enc σ x y').getD p false) := by
  by_cases hp : p < N.choose 2
  · by_cases hex : ∃ i j : Fin N, (i : ℕ) < (j : ℕ) ∧
        (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) = p
    · obtain ⟨i, j, hij, rfl⟩ := hex
      rcases adj_indep (σ i) (σ j) with h | h
      · left; intro x x' y
        apply Bool.eq_iff_iff.2
        rw [enc_getD σ _ _ _ _ hij, enc_getD σ _ _ _ _ hij]
        exact h x x' y
      · right; intro x y y'
        apply Bool.eq_iff_iff.2
        rw [enc_getD σ _ _ _ _ hij, enc_getD σ _ _ _ _ hij]
        exact h x y y'
    · left; intro x x' y
      apply Bool.eq_iff_iff.2
      rw [enc_getD_lt σ _ _ _ hp, enc_getD_lt σ _ _ _ hp]
      constructor <;> rintro ⟨i, j, h1, h2, -⟩ <;> exact absurd ⟨i, j, h1, h2⟩ hex
  · left; intro x x' y
    rw [List.getD_eq_default _ _ (by rw [enc_length]; omega),
      List.getD_eq_default _ _ (by rw [enc_length]; omega)]

lemma clique_transfer {b c N : ℕ} (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) (k : ℕ) :
    (∃ S : Finset (Fin N), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (enc σ x y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
    (∃ T : Finset (V b c), T.card = k ∧ ∀ p ∈ T, ∀ q ∈ T, p ≠ q → Adj x y p q) := by
  constructor
  · rintro ⟨S, hS, hadj⟩
    refine ⟨S.map σ.toEmbedding, by simp [hS], ?_⟩
    intro p hp q hq hpq
    rw [Finset.mem_map_equiv] at hp hq
    have hne : σ.symm p ≠ σ.symm q := fun h => hpq (σ.symm.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · have := hadj _ hp _ hq h
      rw [enc_getD σ x y _ _ h] at this; simpa using this
    · have := hadj _ hq _ hp h
      rw [enc_getD σ x y _ _ h] at this; simp at this; exact adj_symm _ _ _ _ this
  · rintro ⟨T, hT, hadj⟩
    refine ⟨T.map σ.symm.toEmbedding, by simp [hT], ?_⟩
    intro u hu v hv huv
    rw [Finset.mem_map_equiv] at hu hv
    simp only [Equiv.symm_symm] at hu hv
    rw [enc_getD σ x y _ _ huv]
    exact hadj _ hu _ hv (fun h => (Fin.ne_of_lt huv) (σ.injective h))

lemma card_V (b c : ℕ) : Fintype.card (V b c) = 2 + b * 2 ^ (c + 1) := by
  simp only [V, Q, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, pow_succ]
  ring

section core
variable {b c : ℕ} (x y : Fin (b * c) → Bool)

def nb (i : Fin b) : ℕ := (Finset.univ.filter (fun t => blk x i t = true ∧ blk y i t = true)).card

def nb' (k : ℕ) : ℕ := if h : k < b then nb x y ⟨k, h⟩ else 0

def P (k : ℕ) : Bool := decide (Odd (∑ k' ∈ Finset.range k, nb' x y k'))

lemma total_eq : (Finset.univ.filter (fun k : Fin (b * c) => x k = true ∧ y k = true)).card =
    ∑ k ∈ Finset.range b, nb' x y k := by
  rw [← Fin.sum_univ_eq_sum_range, Finset.card_filter, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [nb', i.isLt, ↓reduceDIte, Fin.eta, nb]
  rw [Finset.card_filter]
  rfl

lemma P_zero : P x y 0 = false := by simp [P]

lemma P_succ (i : Fin b) :
    P x y (i.val + 1) = xor (P x y i.val) (par (blk x i) (blk y i)) := by
  unfold P
  have hj : nb' x y i.val = nb x y i := by
    simp only [nb', i.isLt, ↓reduceDIte, Fin.eta]
  have hp : par (blk x i) (blk y i) = decide (Odd (nb x y i)) := rfl
  rw [hp, Finset.sum_range_succ, hj]
  by_cases h1 : Odd (∑ k ∈ Finset.range i.val, nb' x y k) <;>
    by_cases h2 : Odd (nb x y i) <;> simp [h1, h2, Nat.odd_add, ← Nat.not_odd_iff_even]

lemma P_last : P x y b =
    decide (Odd (Finset.univ.filter (fun k : Fin (b * c) => x k = true ∧ y k = true)).card) := by
  unfold P; rw [total_eq]

lemma core (hb : 0 < b) :
    (∃ T : Finset (V b c), T.card = b + 2 ∧ ∀ p ∈ T, ∀ q ∈ T, p ≠ q → Adj x y p q) ↔
    Odd (Finset.univ.filter (fun k : Fin (b * c) => x k = true ∧ y k = true)).card := by
  constructor
  · rintro ⟨T, hT, hadj⟩
    have hsum := Finset.card_toLeft_add_card_toRight (u := T)
    have hL : T.toLeft.card ≤ 2 := by simpa using Finset.card_le_univ T.toLeft
    have hinj : Set.InjOn (fun q : Q b c => q.1) T.toRight := by
      intro q hq r hr hqr
      by_contra hne
      rw [Finset.mem_coe, Finset.mem_toRight] at hq hr
      have := hadj _ hq _ hr (fun h => hne (Sum.inr_injective h))
      simp only [Adj, link] at this
      have : q.1.val = r.1.val := congrArg Fin.val hqr
      omega
    have hR : T.toRight.card ≤ b := by
      simpa using Finset.card_le_card_of_injOn (fun q : Q b c => q.1)
        (t := (Finset.univ : Finset (Fin b))) (fun _ _ => Finset.mem_univ _) hinj
    have hL2 : T.toLeft = Finset.univ := Finset.eq_univ_of_card _ (by simp; omega)
    have hR2 : T.toRight.image (fun q : Q b c => q.1) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj]; simp; omega)
    have hA : Sum.inl false ∈ T := by
      rw [← Finset.mem_toLeft, hL2]; exact Finset.mem_univ _
    have hB : Sum.inl true ∈ T := by
      rw [← Finset.mem_toLeft, hL2]; exact Finset.mem_univ _
    have hg : ∀ i : Fin b, ∃ q : Q b c, Sum.inr q ∈ T ∧ q.1 = i := by
      intro i
      have : i ∈ T.toRight.image (fun q : Q b c => q.1) := by rw [hR2]; exact Finset.mem_univ _
      obtain ⟨q, hq, hqi⟩ := Finset.mem_image.1 this
      exact ⟨q, Finset.mem_toRight.1 hq, hqi⟩
    choose g hgT hgi using hg
    have hgA : ∀ i, blk x i = (g i).2.2 ∧ (i.val = 0 → (g i).2.1 = false) := by
      intro i
      have := hadj _ hA _ (hgT i) (by simp)
      simp only [Adj, aok] at this
      rw [hgi] at this; exact this
    have hgB : ∀ i, (i.val + 1 = b → xor (g i).2.1 (par (g i).2.2 (blk y i)) = true) := by
      intro i
      have := hadj _ hB _ (hgT i) (by simp)
      simp only [Adj, eok] at this
      rw [hgi] at this; exact this
    have hs : ∀ k (hk : k < b), (g ⟨k, hk⟩).2.1 = P x y k := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [P_zero]
        exact (hgA _).2 rfl
      | succ k ih =>
        intro hk
        have hl := hadj _ (hgT ⟨k, by omega⟩) _ (hgT ⟨k + 1, hk⟩) (by
          intro h; have := congrArg (fun q => Fin.val q.1) (Sum.inr_injective h)
          simp only [hgi] at this; omega)
        simp only [Adj, link, hgi] at hl
        rcases hl with ⟨-, hl⟩ | ⟨h, -⟩ | h | h
        · rw [hl, ih, ← (hgA _).1]
          exact (P_succ x y ⟨k, by omega⟩).symm
        · omega
        · omega
        · omega
    have hlast := hgB ⟨b - 1, by omega⟩ (by simp; omega)
    have hps := P_succ x y ⟨b - 1, by omega⟩
    change P x y (b - 1 + 1) = _ at hps
    have e : b - 1 + 1 = b := by omega
    rw [e] at hps
    rw [hs, ← (hgA _).1, ← hps, P_last] at hlast
    simpa using hlast
  · intro hodd
    let f : Fin b → Q b c := fun i => (i, P x y i.val, blk x i)
    have finj : Function.Injective f := fun i j h => congrArg Prod.fst h
    refine ⟨(Finset.univ : Finset Bool).disjSum (Finset.univ.map ⟨f, finj⟩), ?_, ?_⟩
    · rw [Finset.card_disjSum]; simp; omega
    · have hA : ∀ i, aok x (f i) := by
        intro i
        refine ⟨rfl, fun h0 => ?_⟩
        show P x y i.val = false
        rw [h0, P_zero]
      have hE : ∀ i, eok y (f i) := by
        intro i hl
        show xor (P x y i.val) (par (blk x i) (blk y i)) = true
        rw [← P_succ, hl, P_last]; simpa using hodd
      intro p hp q hq hpq
      rcases p with a | p <;> rcases q with a' | q
      · exact fun h => hpq (congrArg _ h)
      · rw [Finset.inr_mem_disjSum, Finset.mem_map] at hq
        obtain ⟨i, -, rfl⟩ := hq
        cases a
        · exact hA i
        · exact hE i
      · rw [Finset.inr_mem_disjSum, Finset.mem_map] at hp
        obtain ⟨i, -, rfl⟩ := hp
        cases a'
        · exact hA i
        · exact hE i
      · rw [Finset.inr_mem_disjSum, Finset.mem_map] at hp hq
        obtain ⟨i, -, rfl⟩ := hp
        obtain ⟨j, -, rfl⟩ := hq
        have hij : i.val ≠ j.val := fun h => hpq (by rw [Fin.ext h])
        show link y (f i) (f j)
        unfold link
        simp only [f]
        rcases Nat.lt_trichotomy (j.val) (i.val + 1) with h | h | h
        · rcases Nat.lt_trichotomy (i.val) (j.val + 1) with h' | h' | h'
          · omega
          · refine Or.inr (Or.inl ⟨h', ?_⟩)
            rw [h']; exact P_succ x y j
          · omega
        · refine Or.inl ⟨h, ?_⟩
          rw [h]; exact P_succ x y i
        · omega

end core

end PEqualNP.Outside.L_clb_833_aux

open PEqualNP.Outside.L_clb_833_aux in
theorem PEqualNP.Outside.L_clb_833 : (
  ∀ b c : ℕ, 1 ≤ b → 1 ≤ c → ∃ e : (Fin (b * c) → Bool) → (Fin (b * c) → Bool) → List Bool,
    (∀ (x y : Fin (b * c) → Bool), (e x y).length = Nat.choose (2 + b * 2 ^ (c + 1)) 2) ∧
    (∀ p : ℕ, (∀ (x x' y : Fin (b * c) → Bool), (e x y).getD p false = (e x' y).getD p false) ∨
      (∀ (x y y' : Fin (b * c) → Bool), (e x y).getD p false = (e x y').getD p false)) ∧
    ∀ (x y : Fin (b * c) → Bool),
      ((∃ S : Finset (Fin (2 + b * 2 ^ (c + 1))), S.card = b + 2 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          (e x y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
        Odd (Finset.univ.filter (fun i : Fin (b * c) => x i = true ∧ y i = true)).card)
  ) := by
  intro b c hb _
  let σ : Fin (2 + b * 2 ^ (c + 1)) ≃ V b c := (Fintype.equivFinOfCardEq (card_V b c)).symm
  refine ⟨enc σ, fun x y => enc_length σ x y, enc_indep σ, fun x y => ?_⟩
  rw [clique_transfer σ x y (b + 2)]
  exact core x y (by omega)
