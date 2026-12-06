import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1818

open Finset
open scoped symmDiff
open Classical
variable {p : ℕ}
abbrev Edge (p : ℕ) := Fin p × Fin p

def spin (X : Finset (Fin p)) (i : Fin p) : ℤ := if i ∈ X then 1 else -1
def bond (X : Finset (Fin p)) (e : Edge p) := spin X e.1 * spin X e.2
def charF (D : Finset (Edge p)) (X : Finset (Fin p)) := ∏ e ∈ D, bond X e
def degree (D : Finset (Edge p)) (i : Fin p) := (D.filter (fun e => e.1 = i ∨ e.2 = i)).card
def legal (D : Finset (Edge p)) := ∀ e ∈ D, e.1 < e.2
def acyc (F : Finset (Edge p)) := ∀ D ⊆ F, D.Nonempty → ∃ i, degree D i % 2 = 1
def trivialC (D : Finset (Edge p)) := ∀ X, charF D X = 1

lemma squareS (X : Finset (Fin p)) (i : Fin p) : spin X i * spin X i = 1 := by
  simp [spin]; split <;> decide

lemma squareC (D : Finset (Edge p)) (X) : charF D X * charF D X = 1 := by
  unfold charF
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro e _
  unfold bond
  calc
    _ = (spin X e.1 * spin X e.1) * (spin X e.2 * spin X e.2) := by ring
    _ = _ := by simp [squareS]

def toggle (i : Fin p) (X : Finset (Fin p)) := if i ∈ X then X.erase i else insert i X

lemma toggle_inv (i : Fin p) : Function.Involutive (toggle i) := by
  intro X
  by_cases h : i ∈ X <;> simp [toggle, h]

lemma spin_toggle (i j : Fin p) (X) :
    spin (toggle i X) j = (if i = j then -1 else 1) * spin X j := by
  by_cases h : i = j
  · subst j; by_cases m : i ∈ X <;> simp [spin, toggle, m]
  · by_cases m : i ∈ X <;> simp [spin, toggle, m, h, Ne.symm h]

lemma char_toggle (D : Finset (Edge p)) (hd : legal D) (i : Fin p) (X) :
    charF D (toggle i X) = (-1 : ℤ) ^ degree D i * charF D X := by
  unfold charF degree
  calc
    _ = ∏ e ∈ D, ((if e.1 = i ∨ e.2 = i then (-1 : ℤ) else 1) * bond X e) := by
      apply prod_congr rfl
      intro e he
      have hn := (hd e he).ne
      unfold bond
      rw [spin_toggle, spin_toggle]
      by_cases a : e.1 = i <;> by_cases b : e.2 = i <;>
        simp_all [eq_comm]
    _ = _ := by rw [prod_mul_distrib, ← prod_filter]; simp

lemma char_empty_mask (D : Finset (Edge p)) : charF D ∅ = 1 := by simp [charF, bond, spin]

lemma trivial_iff (D : Finset (Edge p)) (hd : legal D) :
    trivialC D ↔ ¬ ∃ i, degree D i % 2 = 1 := by
  constructor
  · rintro h ⟨i, hi⟩
    have ht := char_toggle D hd i ∅
    rw [h, h, Odd.neg_one_pow (by exact Nat.odd_iff.mpr hi), neg_one_mul] at ht
    omega
  · intro h X
    induction X using Finset.induction_on with
    | empty => exact char_empty_mask D
    | @insert i X hi ih =>
      have he : Even (degree D i) := Nat.even_iff.mpr (by
        have hn : degree D i % 2 ≠ 1 := fun hh => h ⟨i, hh⟩
        omega)
      simpa [toggle, hi, he.neg_one_pow, ih] using char_toggle D hd i X

lemma orth (D : Finset (Edge p)) (hd : legal D) :
    ∑ X, charF D X = if trivialC D then (2 : ℤ)^p else 0 := by
  classical
  split_ifs with h
  · simp [show ∀ X, charF D X = 1 from h, Fintype.card_finset]
  · rw [trivial_iff D hd, not_not] at h
    obtain ⟨i, hi⟩ := h
    have ht := Fintype.sum_bijective (toggle i) (toggle_inv i).bijective
      (fun X => - charF D X) (charF D) (fun X => by
        rw [char_toggle D hd, (Nat.odd_iff.mpr hi).neg_one_pow, neg_one_mul])
    rw [Finset.sum_neg_distrib] at ht
    omega

lemma char_diff (A B : Finset (Edge p)) (X) :
    charF (A ∆ B) X = charF A X * charF B X := by
  have hd : Disjoint (A \ B) (B \ A) := disjoint_left.mpr (by simp_all)
  have ha : charF (A ∩ B) X * charF (A \ B) X = charF A X :=
    prod_inter_mul_prod_sdiff A B _
  have hb : charF (A ∩ B) X * charF (B \ A) X = charF B X := by
    rw [inter_comm]; exact prod_inter_mul_prod_sdiff B A _
  rw [← ha, ← hb, Finset.symmDiff_def]
  change (∏ e ∈ (A \ B) ∪ (B \ A), bond X e) = _
  rw [prod_union hd]
  change charF (A \ B) X * charF (B \ A) X = _
  calc
    _ = (charF (A ∩ B) X * charF (A ∩ B) X) * (charF (A \ B) X * charF (B \ A) X) := by rw [squareC, one_mul]
    _ = _ := by ring

lemma trivial_diff (A B : Finset (Edge p)) :
    trivialC (A ∆ B) ↔ charF A = charF B := by
  constructor
  · intro h
    funext X
    have hh := h X
    rw [char_diff] at hh
    calc
      _ = charF A X * (charF B X * charF B X) := by rw [squareC, mul_one]
      _ = _ := by rw [← mul_assoc, hh, one_mul]
  · intro h X
    rw [char_diff, h, squareC]

lemma indep {F : Finset (Edge p)} (hf : legal F) (ha : acyc F)
    {A B} (hA : A ⊆ F) (hB : B ⊆ F) (h : charF A = charF B) : A = B := by
  have hs : A ∆ B ⊆ F := symmDiff_subset_union.trans (union_subset hA hB)
  have hl : legal (A ∆ B) := fun e he => hf e (hs he)
  by_contra hn
  exact (trivial_iff _ hl).mp ((trivial_diff _ _).mpr h)
    (ha _ hs (nonempty_iff_ne_empty.mpr (fun hh => hn (symmDiff_eq_empty.mp hh))))

def weight (n : ℕ) (F : Finset (Edge p)) (X : Finset (Fin p)) : ℕ :=
  3^(n-F.card) * F.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then 4 else 2)

lemma expandW (n : ℕ) (F : Finset (Edge p)) (hn : F.card ≤ n) (X) :
    (weight n F X : ℤ) = ∑ D ∈ F.powerset, (3 : ℤ)^(n-D.card) * charF D X := by
  classical
  unfold weight
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod]
  have he (e : Edge p) : ((if (e.1 ∈ X ↔ e.2 ∈ X) then 4 else 2 : ℕ) : ℤ) = bond X e + 3 := by
    by_cases h : e.1 ∈ X <;> by_cases k : e.2 ∈ X <;> simp [bond, spin, h, k]
  simp_rw [he]
  rw [prod_add, mul_sum]
  apply sum_congr rfl
  intro D hD
  have hs := mem_powerset.mp hD
  have hc := card_le_card hs
  simp only [prod_const, card_sdiff_of_subset hs]
  rw [show n - D.card = (n - F.card) + (F.card - D.card) by omega, pow_add]
  unfold charF
  ring

def hits (F T : Finset (Edge p)) := F.powerset.filter (fun D => charF D = charF T)

lemma moment (n : ℕ) (F T : Finset (Edge p)) (hn : F.card ≤ n) (hf : legal F) (ht : legal T) :
    ∑ X, (weight n F X : ℤ) * charF T X =
      (2 : ℤ)^p * ∑ D ∈ hits F T, (3 : ℤ)^(n-D.card) := by
  classical
  simp_rw [expandW n F hn, sum_mul]
  rw [sum_comm]
  unfold hits
  rw [sum_filter, mul_sum]
  apply sum_congr rfl
  intro D hD
  have hl : legal (D ∆ T) := by
    intro e he
    rcases mem_union.mp (symmDiff_subset_union he) with h | h
    · exact hf e (mem_powerset.mp hD h)
    · exact ht e h
  simp_rw [mul_assoc, ← char_diff, ← mul_sum]
  rw [orth _ hl]
  by_cases h : charF D = charF T <;> simp [trivial_diff, h, mul_comm]

lemma emptyHit (F : Finset (Edge p)) : ∅ ∈ hits F ∅ := by simp [hits]

lemma total (n : ℕ) (F : Finset (Edge p)) (hn : F.card ≤ n) (hf : legal F) :
    (2 : ℤ)^p * 3^n ≤ ∑ X, (weight n F X : ℤ) ∧
    ((∑ X, (weight n F X : ℤ)) = (2 : ℤ)^p * 3^n ↔ acyc F) := by
  classical
  have hm := moment n F ∅ hn hf (by simp [legal])
  simp only [charF, prod_empty, mul_one] at hm
  let R := (hits F ∅).erase ∅
  let z := ∑ D ∈ R, (3 : ℤ)^(n-D.card)
  have hz : 0 ≤ z := sum_nonneg (fun _ _ => by positivity)
  have splitSum := sum_erase_add (hits F ∅) (fun D => (3 : ℤ)^(n-D.card)) (emptyHit F)
  change z + _ = _ at splitSum
  rw [← splitSum] at hm
  simp only [card_empty, Nat.sub_zero, mul_add] at hm
  have hp : 0 < (2 : ℤ)^p := by positivity
  constructor
  · nlinarith [mul_nonneg hp.le hz]
  constructor
  · intro ht D hd hne
    by_contra h
    have htr := (trivial_iff D (fun e he => hf e (hd he))).mpr h
    have hmD : D ∈ R := mem_erase.mpr ⟨hne.ne_empty, mem_filter.mpr
      ⟨mem_powerset.mpr hd, funext (fun X => by simpa [charF] using htr X)⟩⟩
    have hle : (3 : ℤ)^(n-D.card) ≤ z := single_le_sum (f := fun D : Finset (Edge p) => (3 : ℤ)^(n-D.card))
      (fun _ _ => by positivity) hmD
    have hpos : 0 < (3 : ℤ)^(n-D.card) := by positivity
    nlinarith [mul_pos hp (lt_of_lt_of_le hpos hle)]
  · intro ha
    have hr : R = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro D hmD
      obtain ⟨hne, hh⟩ := mem_erase.mp hmD
      obtain ⟨hd, he⟩ := mem_filter.mp hh
      exact hne (indep hf ha (mem_powerset.mp hd) (empty_subset _) he))
    have : z = 0 := by simp [z, hr]
    simpa [this] using hm

lemma spin_compl (X : Finset (Fin p)) (i : Fin p) : spin Xᶜ i = -spin X i := by
  by_cases h : i ∈ X <;> simp [spin, h]

lemma weight_compl (n : ℕ) (F : Finset (Edge p)) (X) : weight n F Xᶜ = weight n F X := by
  simp [weight, not_iff_not]

lemma oddMoment (n : ℕ) (F : Finset (Edge p)) (i : Fin p) :
    ∑ X, (weight n F X : ℤ) * spin X i = 0 := by
  have ht := Fintype.sum_bijective (fun X : Finset (Fin p) => Xᶜ) compl_involutive.bijective
    (fun X => -((weight n F X : ℤ) * spin X i)) (fun X => (weight n F X : ℤ) * spin X i)
    (fun X => by rw [weight_compl, spin_compl, mul_neg])
  rw [sum_neg_distrib] at ht
  omega

lemma pairMoment (n : ℕ) (F : Finset (Edge p)) (e : Edge p) :
    4 * (∑ X ∈ univ.filter (fun X => ({e.1,e.2} : Finset _) ⊆ X), (weight n F X : ℤ)) =
    (∑ X, (weight n F X : ℤ)) + ∑ X, (weight n F X : ℤ) * charF {e} X := by
  classical
  rw [sum_filter, mul_sum]
  have he (X : Finset (Fin p)) :
      4 * (if {e.1,e.2} ⊆ X then (weight n F X : ℤ) else 0) =
      (weight n F X : ℤ) + weight n F X * spin X e.1 + weight n F X * spin X e.2 +
      weight n F X * charF {e} X := by
    by_cases h : e.1 ∈ X <;> by_cases k : e.2 ∈ X <;>
      simp [charF, spin, bond, insert_subset_iff, h, k]; ring
  simp_rw [he, sum_add_distrib]
  simp [oddMoment]

def ends (e : Edge p) : Finset (Fin p) := {e.1,e.2}

lemma ends_inj {e f : Edge p} (he : e.1 < e.2) (hf : f.1 < f.2)
    (h : ends e = ends f) : e = f := by
  have hm (i : Fin p) := Finset.ext_iff.mp h i
  simp only [ends, mem_insert, mem_singleton] at hm
  have h1 := (hm e.1).mp (Or.inl rfl)
  have h2 := (hm e.2).mp (Or.inr rfl)
  apply Prod.ext <;> grind

lemma singleton_inj {e f : Edge p} (he : e.1 < e.2) (hf : f.1 < f.2)
    (h : charF {e} = charF {f}) : e = f := by
  apply ends_inj he hf
  ext i
  have hh := congrFun h {i}
  simp only [charF, prod_singleton, bond, spin, mem_singleton] at hh
  simp only [ends, mem_insert, mem_singleton]
  split_ifs at hh <;> grind

lemma hit_unique {F : Finset (Edge p)} (hf : legal F) (ha : acyc F) {T D}
    (hd : D ∈ hits F T) : hits F T = {D} := by
  classical
  ext B
  constructor
  · intro hb
    obtain ⟨hs, he⟩ := mem_filter.mp hb
    obtain ⟨ks, ke⟩ := mem_filter.mp hd
    exact mem_singleton.mpr (indep hf ha (mem_powerset.mp hs) (mem_powerset.mp ks) (he.trans ke.symm))
  · rintro h
    rwa [mem_singleton.mp h]

lemma recover (n : ℕ) (F : Finset (Edge p)) (hn : F.card ≤ n) (hf : legal F)
    (ha : acyc F) (e : Edge p) (he : e.1 < e.2) :
    e ∈ F ↔ 3 * (∑ X ∈ univ.filter (fun X => ends e ⊆ X), (weight n F X : ℤ)) =
      (2 : ℤ)^p * 3^n := by
  classical
  have hm := moment n F {e} hn hf (by simpa [legal] using he)
  have hh := pairMoment n F e
  change 4 * (∑ X ∈ univ.filter (fun X => ends e ⊆ X), (weight n F X : ℤ)) = _ at hh
  rw [(total n F hn hf).2.mpr ha, hm] at hh
  have hp : 0 < (2 : ℤ)^p := by positivity
  constructor
  · intro hem
    have hd : {e} ∈ hits F {e} := by simp [hits, hem]
    rw [hit_unique hf ha hd] at hh
    simp only [sum_singleton, card_singleton] at hh
    have hc := card_pos.mpr ⟨e, hem⟩
    have hn' : n = n-1+1 := by omega
    have hw : (3 : ℤ)^n = 3^(n-1) * 3 := by conv_lhs => rw [hn', pow_succ]
    rw [hw] at hh ⊢
    linarith
  · intro eq
    by_cases hx : (hits F {e}).Nonempty
    · obtain ⟨D, hd⟩ := hx
      rw [hit_unique hf ha hd, sum_singleton] at hh
      have hc : (3 : ℤ)^(n-D.card+1) = 3^n := by
        apply mul_left_cancel₀ hp.ne'
        rw [pow_succ]
        linarith
      have hdF := mem_powerset.mp (mem_filter.mp hd).1
      have hle := card_le_card hdF
      have hi : n-D.card+1 = n := (pow_right_injective₀ (by decide : (0 : ℤ) < 3) (by decide)) hc
      obtain ⟨f, rfl⟩ := card_eq_one.mp (show D.card = 1 by omega)
      have hfF : f ∈ F := hdF (mem_singleton_self _)
      rwa [← singleton_inj (hf _ hfF) he (mem_filter.mp hd).2]
    · rw [not_nonempty_iff_eq_empty.mp hx, sum_empty, mul_zero, add_zero] at hh
      have hb : 0 < (2 : ℤ)^p * 3^n := by positivity
      omega

abbrev Probe (p : ℕ) := Finset (Fin p) × Finset (Fin p)
def good (q : Probe p) (X : Finset (Fin p)) := q.1 ⊆ X ∧ Disjoint q.2 X

lemma good_pos (A : Finset (Fin p)) : good (A, ∅) = fun X => A ⊆ X := by
  funext X
  simp [good]

lemma good_toggle {q : Probe p} {i : Fin p} (hi : i ∉ q.1 ∪ q.2) (X) :
    good q (toggle i X) ↔ good q X := by
  have hm (j : Fin p) (hj : j ≠ i) : j ∈ toggle i X ↔ j ∈ X := by
    by_cases hx : i ∈ X <;> simp [toggle, hx, hj]
  simp only [mem_union, not_or] at hi
  unfold good
  simp only [disjoint_left]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor
  · intro j hj; exact (hm j (fun h => hi.1 (h ▸ hj))).mp (ha hj)
  · intro j hj hx; exact hb hj ((hm j (fun h => hi.2 (h ▸ hj))).mpr hx)
  · intro j hj; exact (hm j (fun h => hi.1 (h ▸ hj))).mpr (ha hj)
  · intro j hj hx; exact hb hj ((hm j (fun h => hi.2 (h ▸ hj))).mp hx)

lemma blind (n : ℕ) (hn : 0 < n) (e : Edge p) (he : e.1 < e.2) (q : Probe p)
    (h : ¬ ends e ⊆ q.1 ∪ q.2) :
    ∑ X ∈ univ.filter (good q), weight n {e} X = ∑ X ∈ univ.filter (good q), weight n ∅ X := by
  classical
  obtain ⟨i, hei, hi⟩ := Finset.not_subset.mp h
  have hdeg : degree {e} i = 1 := by
    have : e.1 = i ∨ e.2 = i := by simpa [ends, eq_comm] using hei
    simp [degree, filter_singleton, this]
  have ht (X) : charF {e} (toggle i X) = -charF {e} X := by
    simpa [hdeg] using char_toggle {e} (by simpa [legal] using he) i X
  have hh := Fintype.sum_bijective (toggle i) (toggle_inv i).bijective
    (fun X => -(if good q X then charF {e} X else 0)) (fun X => if good q X then charF {e} X else 0)
    (fun X => by simp only [good_toggle hi X, ht]; split_ifs <;> simp)
  rw [sum_neg_distrib] at hh
  have hz : ∑ X ∈ univ.filter (good q), charF {e} X = 0 := by rw [sum_filter]; omega
  have hw (X) : (weight n {e} X : ℤ) = (weight n ∅ X : ℤ) + 3^(n-1) * charF {e} X := by
    have heq : (3 : ℤ)^n = 3^(n-1)*3 := by
      conv_lhs => rw [show n = n-1+1 by omega, pow_succ]
    by_cases ha : e.1 ∈ X <;> by_cases hb : e.2 ∈ X <;>
      simp [weight, charF, bond, spin, ha, hb, heq] <;> ring
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_sum, hw, sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero]

lemma lowerBound (M : Finset (Edge p)) (hm : legal M) (Q : Finset (Probe p))
    (hq : ∀ q ∈ Q, (q.1 ∪ q.2).card ≤ 2) (hc : Q.card < M.card) :
    ∃ e ∈ M, ∀ q ∈ Q, ∑ X ∈ univ.filter (good q), weight M.card {e} X =
      ∑ X ∈ univ.filter (good q), weight M.card ∅ X := by
  classical
  have hk : (M.image ends).card = M.card := card_image_of_injOn
    (fun e he f hf => ends_inj (hm e he) (hm f hf))
  have hns : ¬ M.image ends ⊆ Q.image (fun q => q.1 ∪ q.2) := by
    intro hs
    have := card_le_card hs
    have := card_image_le (s := Q) (f := fun q => q.1 ∪ q.2)
    omega
  obtain ⟨_, ha, hb⟩ := Finset.not_subset.mp hns
  obtain ⟨e, he, rfl⟩ := mem_image.mp ha
  refine ⟨e, he, fun q hmem => blind _ (by omega) e (hm e he) q ?_⟩
  intro hs
  have h2 : (ends e).card = 2 := by simp [ends, (hm e he).ne]
  have heq := eq_of_subset_of_card_le hs (by rw [h2]; exact hq q hmem)
  exact hb (mem_image.mpr ⟨q, hmem, heq.symm⟩)

end PEqualNP.Outside.L_lib_1818

open PEqualNP.Outside.L_lib_1818

theorem PEqualNP.Outside.L_lib_1818 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p : Nat),
let V := Fin p
let Mask := Finset V
let Edge := V × V
let Probe := Mask × Mask
let E := (Finset.univ : Finset Edge).filter (fun e => e.1 < e.2)
∀ M : Finset Edge, M ⊆ E →
let base := 2^p * 3^M.card
let mass := fun (F : Finset Edge) (X : Mask) =>
  3^(M.card-F.card) * F.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then 4 else 2)
let ans := fun (F : Finset Edge) (q : Probe) =>
  (Finset.univ.filter (fun X => q.1 ⊆ X ∧ Disjoint q.2 X)).sum (mass F)
let forest := fun (F : Finset Edge) => ∀ D ⊆ F, D.Nonempty →
  ∃ i : V, (D.filter (fun e => e.1 = i ∨ e.2 = i)).card % 2 = 1
(∀ F ⊆ M, base ≤ ans F (∅,∅) ∧ (ans F (∅,∅) = base ↔ forest F) ∧
  (forest F → ∀ e ∈ M, (e ∈ F ↔ 3 * ans F ({e.1,e.2},∅) = base))) ∧
(∀ Q : Finset Probe,
  (∀ q ∈ Q, Disjoint q.1 q.2 ∧ (q.1 ∪ q.2).card ≤ 2) → Q.card < M.card →
  ∃ e ∈ M, ∀ q ∈ Q, ans {e} q = ans ∅ q)) := by
  classical
  intro p V Mask Edge Probe E M hM base mass ans forest
  have hm : legal M := by
    intro e he
    have h := hM he
    simpa only [E, Finset.mem_filter, Finset.mem_univ, true_and] using h
  have hmass : mass = weight M.card := by
    funext F X
    dsimp only [mass, weight]
    congr!
  have hans (F : Finset Edge) (q : Probe) : ans F q =
      (Finset.univ.filter (good q)).sum (weight M.card F) := by
    dsimp only [ans]
    rw [hmass]
    congr 1
  have hforest : forest = acyc := by
    funext F
    dsimp only [forest, acyc, degree]
    congr!
  simp only [hans, hforest]
  dsimp only [Probe, Mask, Edge, V] at *
  constructor
  · intro F hs
    have hf : legal F := fun e he => hm e (hs he)
    have ht := total M.card F (Finset.card_le_card hs) hf
    simp only [good_pos, Finset.empty_subset, Finset.filter_true, base]
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · exact_mod_cast ht.1
    · intro hh
      apply ht.2.mp
      exact_mod_cast hh
    · intro ha
      exact_mod_cast ht.2.mpr ha
    · intro ha e he
      have hr := recover M.card F (Finset.card_le_card hs) hf ha e (hm e he)
      have hr' : e ∈ F ↔ 3 * (Finset.univ.filter (fun X => ends e ⊆ X)).sum (weight M.card F)
          = 2^p * 3^M.card := by exact_mod_cast hr
      unfold ends at hr'
      convert! hr' using 1; congr!
  · intro Q hQ hc
    exact lowerBound M hm Q (fun q hq => by convert! (hQ q hq).2 using 1; congr!) hc
