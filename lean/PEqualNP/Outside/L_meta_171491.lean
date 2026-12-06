import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171491

section

open Finset
open Classical

def cnt {α : Type} [DecidableEq α] (F : Finset (Finset α)) (S : Finset α) : ℕ :=
  (F.filter (fun K => K ⊆ S)).card

theorem cnt_insert {α : Type} [DecidableEq α] (F : Finset (Finset α)) (a : α) (S : Finset α)
    (ha : a ∉ S) :
    cnt F (insert a S) =
      cnt F S + cnt ((F.filter (fun K => a ∈ K)).image (fun K => K.erase a)) S := by
  unfold cnt
  have h1 : F.filter (fun K => K ⊆ insert a S) =
      F.filter (fun K => K ⊆ S) ∪ F.filter (fun K => a ∈ K ∧ K.erase a ⊆ S) := by
    ext K
    simp only [mem_filter, mem_union, subset_insert_iff]
    constructor
    · rintro ⟨hK, hs⟩
      by_cases hm : a ∈ K
      · exact Or.inr ⟨hK, hm, hs⟩
      · exact Or.inl ⟨hK, by rwa [erase_eq_of_notMem hm] at hs⟩
    · rintro (⟨hK, hs⟩ | ⟨hK, -, hs⟩)
      · exact ⟨hK, (erase_subset a K).trans hs⟩
      · exact ⟨hK, hs⟩
  have h2 : Disjoint (F.filter (fun K => K ⊆ S)) (F.filter (fun K => a ∈ K ∧ K.erase a ⊆ S)) := by
    rw [disjoint_left]
    intro K hK1 hK2
    exact ha ((mem_filter.mp hK1).2 (mem_filter.mp hK2).2.1)
  have h3 : ((F.filter (fun K => a ∈ K)).image (fun K => K.erase a)).filter (fun K => K ⊆ S) =
      (F.filter (fun K => a ∈ K ∧ K.erase a ⊆ S)).image (fun K => K.erase a) := by
    ext K
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨K', ⟨hK', hm⟩, rfl⟩, hs⟩
      exact ⟨K', ⟨hK', hm, hs⟩, rfl⟩
    · rintro ⟨K', ⟨hK', hm, hs⟩, rfl⟩
      exact ⟨⟨K', ⟨hK', hm⟩, rfl⟩, hs⟩
  have h4 : ((F.filter (fun K => a ∈ K ∧ K.erase a ⊆ S)).image (fun K => K.erase a)).card =
      (F.filter (fun K => a ∈ K ∧ K.erase a ⊆ S)).card := by
    apply card_image_of_injOn
    intro K1 h1' K2 h2' he
    have m1 : a ∈ K1 := (mem_filter.mp (mem_coe.mp h1')).2.1
    have m2 : a ∈ K2 := (mem_filter.mp (mem_coe.mp h2')).2.1
    have e : K1.erase a = K2.erase a := he
    rw [← insert_erase m1, ← insert_erase m2, e]
  rw [h1, card_union_of_disjoint h2, h3, h4]

theorem nonzero_count (p : ℕ) [Fact p.Prime] {α : Type} [DecidableEq α] :
    ∀ (k : ℕ) (U : Finset α) (F : Finset (Finset α)),
      (∀ K ∈ F, K ⊆ U ∧ K.card = k) → F.Nonempty →
      2 ^ U.card ≤ 2 ^ k *
        (U.powerset.filter (fun S => ((cnt F S : ℕ) : ZMod p) ≠ 0)).card := by
  intro k
  induction k with
  | zero =>
    intro U F hF hne
    have hF' : F = {∅} := by
      obtain ⟨K0, hK0⟩ := hne
      ext K
      simp only [mem_singleton]
      constructor
      · intro hK
        exact card_eq_zero.mp (hF K hK).2
      · rintro rfl
        have : K0 = ∅ := card_eq_zero.mp (hF K0 hK0).2
        rwa [this] at hK0
    have hall : U.powerset.filter (fun S => ((cnt F S : ℕ) : ZMod p) ≠ 0) = U.powerset := by
      apply filter_true_of_mem
      intro S _
      have hfil : F.filter (fun K => K ⊆ S) = F := by
        apply filter_true_of_mem
        intro K hK
        rw [hF'] at hK
        rw [mem_singleton.mp hK]
        exact empty_subset S
      have h1 : cnt F S = 1 := by
        unfold cnt
        rw [hfil, hF']
        exact card_singleton ∅
      rw [h1, Nat.cast_one]
      exact one_ne_zero
    rw [hall, card_powerset]
    simp
  | succ k ih =>
    intro U F hF hne
    obtain ⟨K0, hK0⟩ := hne
    have hc0 : K0.card = k + 1 := (hF K0 hK0).2
    have hK0ne : K0.Nonempty := by
      rw [← card_pos, hc0]
      exact Nat.succ_pos k
    obtain ⟨a, ha⟩ := hK0ne
    have haU : a ∈ U := (hF K0 hK0).1 ha
    let F' := (F.filter (fun K => a ∈ K)).image (fun K => K.erase a)
    have hF' : ∀ K ∈ F', K ⊆ U.erase a ∧ K.card = k := by
      intro K hK
      obtain ⟨K1, hK1, rfl⟩ := mem_image.mp hK
      obtain ⟨hK1F, hm⟩ := mem_filter.mp hK1
      refine ⟨erase_subset_erase a (hF K1 hK1F).1, ?_⟩
      rw [card_erase_of_mem hm, (hF K1 hK1F).2]
      rfl
    have hne' : F'.Nonempty :=
      ⟨K0.erase a, mem_image.mpr ⟨K0, mem_filter.mpr ⟨hK0, ha⟩, rfl⟩⟩
    have key := ih (U.erase a) F' hF' hne'
    have hcard : U.card = (U.erase a).card + 1 := by
      rw [card_erase_of_mem haU]
      have : 0 < U.card := card_pos.mpr ⟨a, haU⟩
      omega
    have hinj : ((U.erase a).powerset.filter (fun S => ((cnt F' S : ℕ) : ZMod p) ≠ 0)).card ≤
        (U.powerset.filter (fun S => ((cnt F S : ℕ) : ZMod p) ≠ 0)).card := by
      apply card_le_card_of_injOn
        (fun S => if ((cnt F S : ℕ) : ZMod p) ≠ 0 then S else insert a S)
      · intro S hS
        obtain ⟨hSU, hw⟩ := mem_filter.mp (mem_coe.mp hS)
        have hSU' : S ⊆ U.erase a := mem_powerset.mp hSU
        have haS : a ∉ S := fun h => (mem_erase.mp (hSU' h)).1 rfl
        have hSU2 : S ⊆ U := hSU'.trans (erase_subset a U)
        show (if ((cnt F S : ℕ) : ZMod p) ≠ 0 then S else insert a S) ∈
          (↑(U.powerset.filter (fun S => ((cnt F S : ℕ) : ZMod p) ≠ 0)) : Set (Finset α))
        by_cases hg : ((cnt F S : ℕ) : ZMod p) ≠ 0
        · rw [if_pos hg]
          exact mem_coe.mpr (mem_filter.mpr ⟨mem_powerset.mpr hSU2, hg⟩)
        · rw [if_neg hg]
          refine mem_coe.mpr (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset haU hSU2), ?_⟩)
          rw [cnt_insert F a S haS]
          push_cast
          rw [not_not] at hg
          rw [hg, zero_add]
          exact hw
      · intro S1 h1 S2 h2 he
        have e1 : ∀ S : Finset α, S ∈ (↑((U.erase a).powerset.filter
            (fun S => ((cnt F' S : ℕ) : ZMod p) ≠ 0)) : Set (Finset α)) →
            (if ((cnt F S : ℕ) : ZMod p) ≠ 0 then S else insert a S).erase a = S := by
          intro S hS
          have hSU' : S ⊆ U.erase a := mem_powerset.mp (mem_filter.mp (mem_coe.mp hS)).1
          have haS : a ∉ S := fun h => (mem_erase.mp (hSU' h)).1 rfl
          by_cases hg : ((cnt F S : ℕ) : ZMod p) ≠ 0
          · rw [if_pos hg, erase_eq_of_notMem haS]
          · rw [if_neg hg, erase_insert haS]
        have := congrArg (fun T => T.erase a) he
        simp only at this
        rw [e1 S1 h1, e1 S2 h2] at this
        exact this
    calc 2 ^ U.card = 2 * 2 ^ (U.erase a).card := by rw [hcard, pow_succ]; ring
      _ ≤ 2 * (2 ^ k * ((U.erase a).powerset.filter
            (fun S => ((cnt F' S : ℕ) : ZMod p) ≠ 0)).card) := Nat.mul_le_mul_left 2 key
      _ ≤ 2 * (2 ^ k * (U.powerset.filter (fun S => ((cnt F S : ℕ) : ZMod p) ≠ 0)).card) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hinj)
      _ = 2 ^ (k + 1) * (U.powerset.filter (fun S => ((cnt F S : ℕ) : ZMod p) ≠ 0)).card := by
          rw [pow_succ]; ring


variable (p n : ℕ)

noncomputable def edgeP (a b : ℕ) : MvPolynomial (Fin (n * (n - 1) / 2)) (ZMod p) :=
  if h : b * (b - 1) / 2 + a < n * (n - 1) / 2 then MvPolynomial.X ⟨b * (b - 1) / 2 + a, h⟩ else 0

def ev (x : Fin (n * (n - 1) / 2) → Bool) : Fin (n * (n - 1) / 2) → ZMod p :=
  fun i => if x i = true then 1 else 0

theorem eval_edgeP (x : Fin (n * (n - 1) / 2) → Bool) (a b : ℕ) :
    MvPolynomial.eval (ev p n x) (edgeP p n a b) =
      if (List.ofFn x).getD (b * (b - 1) / 2 + a) false = true then 1 else 0 := by
  unfold edgeP
  by_cases h : b * (b - 1) / 2 + a < n * (n - 1) / 2
  · rw [dif_pos h, MvPolynomial.eval_X]
    have hx : (List.ofFn x).getD (b * (b - 1) / 2 + a) false = x ⟨b * (b - 1) / 2 + a, h⟩ := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h]
    rw [hx]
    rfl
  · rw [dif_neg h, map_zero]
    have hx : (List.ofFn x).getD (b * (b - 1) / 2 + a) false = false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h]
    rw [hx]
    simp

def IsCl (x : Fin (n * (n - 1) / 2) → Bool) (K : Finset (Fin n)) : Prop :=
  ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
    (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true

noncomputable def cliqueP (K : Finset (Fin n)) : MvPolynomial (Fin (n * (n - 1) / 2)) (ZMod p) :=
  ∏ q ∈ (K ×ˢ K).filter (fun q => q.1 < q.2), edgeP p n (q.1 : ℕ) (q.2 : ℕ)

theorem eval_cliqueP (x : Fin (n * (n - 1) / 2) → Bool) (K : Finset (Fin n)) :
    MvPolynomial.eval (ev p n x) (cliqueP p n K) = if IsCl n x K then 1 else 0 := by
  unfold cliqueP
  rw [map_prod]
  simp only [eval_edgeP]
  rw [Finset.prod_ite_zero]
  simp only [Finset.prod_const_one]
  have hiff : (∀ q ∈ (K ×ˢ K).filter (fun q => q.1 < q.2),
      (List.ofFn x).getD ((q.2 : ℕ) * ((q.2 : ℕ) - 1) / 2 + (q.1 : ℕ)) false = true) ↔ IsCl n x K := by
    constructor
    · intro h i hi j hj hij
      exact h (i, j) (mem_filter.mpr ⟨mem_product.mpr ⟨hi, hj⟩, Fin.lt_def.mpr hij⟩)
    · intro h q hq
      obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
      exact h q.1 (mem_product.mp hq1).1 q.2 (mem_product.mp hq1).2 (Fin.lt_def.mp hq2)
  by_cases hc : IsCl n x K
  · rw [if_pos hc, if_pos (hiff.mpr hc)]
  · rw [if_neg hc, if_neg (fun h => hc (hiff.mp h))]

noncomputable def cS (k : ℕ) (S : Finset (Fin n)) : MvPolynomial (Fin (n * (n - 1) / 2)) (ZMod p) :=
  ∑ K ∈ S.powersetCard k, cliqueP p n K

noncomputable def clF (k : ℕ) (x : Fin (n * (n - 1) / 2) → Bool) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard k).filter (fun K => IsCl n x K)

theorem eval_cS (k : ℕ) (x : Fin (n * (n - 1) / 2) → Bool) (S : Finset (Fin n)) :
    MvPolynomial.eval (ev p n x) (cS p n k S) = ((cnt (clF n k x) S : ℕ) : ZMod p) := by
  unfold cS
  rw [map_sum]
  simp only [eval_cliqueP]
  rw [Finset.sum_boole]
  have hset : (S.powersetCard k).filter (fun K => IsCl n x K) =
      (clF n k x).filter (fun K => K ⊆ S) := by
    ext K
    unfold clF
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hs, hc⟩, hcl⟩
      exact ⟨⟨⟨subset_univ K, hc⟩, hcl⟩, hs⟩
    · rintro ⟨⟨⟨-, hc⟩, hcl⟩, hs⟩
      exact ⟨⟨hs, hc⟩, hcl⟩
  unfold cnt
  rw [hset]

noncomputable def Qp (k l : ℕ) (Ss : Fin l → Finset (Fin n)) :
    MvPolynomial (Fin (n * (n - 1) / 2)) (ZMod p) :=
  1 - ∏ t : Fin l, (1 - cS p n k (Ss t) ^ (p - 1))

theorem eval_Qp (k l : ℕ) (Ss : Fin l → Finset (Fin n)) (x : Fin (n * (n - 1) / 2) → Bool) :
    MvPolynomial.eval (ev p n x) (Qp p n k l Ss) =
      1 - ∏ t : Fin l, (1 - ((cnt (clF n k x) (Ss t) : ℕ) : ZMod p) ^ (p - 1)) := by
  unfold Qp
  rw [map_sub, map_one, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  rw [map_sub, map_one, map_pow, eval_cS]

theorem eval_Qp_good [Fact p.Prime] (k l : ℕ) (Ss : Fin l → Finset (Fin n))
    (x : Fin (n * (n - 1) / 2) → Bool)
    (h : ∃ t, ((cnt (clF n k x) (Ss t) : ℕ) : ZMod p) ≠ 0) :
    MvPolynomial.eval (ev p n x) (Qp p n k l Ss) = 1 := by
  rw [eval_Qp]
  obtain ⟨t, ht⟩ := h
  have hz : ∏ t : Fin l, (1 - ((cnt (clF n k x) (Ss t) : ℕ) : ZMod p) ^ (p - 1)) = 0 := by
    apply Finset.prod_eq_zero (mem_univ t)
    rw [ZMod.pow_card_sub_one_eq_one ht, sub_self]
  rw [hz, sub_zero]

theorem eval_Qp_none [Fact p.Prime] (k l : ℕ) (Ss : Fin l → Finset (Fin n))
    (x : Fin (n * (n - 1) / 2) → Bool) (h : clF n k x = ∅) :
    MvPolynomial.eval (ev p n x) (Qp p n k l Ss) = 0 := by
  rw [eval_Qp]
  have hp1 : p - 1 ≠ 0 := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hz : ∏ t : Fin l, (1 - ((cnt (clF n k x) (Ss t) : ℕ) : ZMod p) ^ (p - 1)) = 1 := by
    apply Finset.prod_eq_one
    intro t _
    have : cnt (clF n k x) (Ss t) = 0 := by
      unfold cnt
      rw [h]
      rfl
    rw [this, Nat.cast_zero, zero_pow hp1, sub_zero]
  rw [hz, sub_self]

theorem deg_edgeP [Fact p.Prime] (a b : ℕ) : (edgeP p n a b).totalDegree ≤ 1 := by
  unfold edgeP
  split_ifs
  · rw [MvPolynomial.totalDegree_X]
  · simp

theorem card_pairs (K : Finset (Fin n)) :
    ((K ×ˢ K).filter (fun q => q.1 < q.2)).card ≤ K.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 K]
  apply Finset.card_le_card_of_injOn (fun q => ({q.1, q.2} : Finset (Fin n)))
  · intro q hq
    obtain ⟨hq1, hq2⟩ := mem_filter.mp (mem_coe.mp hq)
    obtain ⟨h1, h2⟩ := mem_product.mp hq1
    refine mem_coe.mpr (mem_powersetCard.mpr ⟨?_, card_pair (ne_of_lt hq2)⟩)
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact h1
    · rw [mem_singleton.mp hz]
      exact h2
  · intro q1 h1 q2 h2 he
    have l1 : q1.1 < q1.2 := (mem_filter.mp (mem_coe.mp h1)).2
    have l2 : q2.1 < q2.2 := (mem_filter.mp (mem_coe.mp h2)).2
    have he' : ({q1.1, q1.2} : Finset (Fin n)) = {q2.1, q2.2} := he
    have a1 : q1.1 = q2.1 ∨ q1.1 = q2.2 := by
      have hm : q1.1 ∈ ({q1.1, q1.2} : Finset (Fin n)) := mem_insert_self _ _
      rw [he'] at hm
      rcases mem_insert.mp hm with h | h
      · exact Or.inl h
      · exact Or.inr (mem_singleton.mp h)
    have a2 : q1.2 = q2.1 ∨ q1.2 = q2.2 := by
      have hm : q1.2 ∈ ({q1.1, q1.2} : Finset (Fin n)) :=
        mem_insert_of_mem (mem_singleton_self _)
      rw [he'] at hm
      rcases mem_insert.mp hm with h | h
      · exact Or.inl h
      · exact Or.inr (mem_singleton.mp h)
    rcases a1 with a1 | a1
    · rcases a2 with a2 | a2
      · rw [a1, a2] at l1
        exact absurd l1 (lt_irrefl _)
      · exact Prod.ext a1 a2
    · rcases a2 with a2 | a2
      · rw [a1, a2] at l1
        exact absurd l1 (lt_asymm l2)
      · rw [a1, a2] at l1
        exact absurd l1 (lt_irrefl _)

theorem deg_cliqueP [Fact p.Prime] (K : Finset (Fin n)) :
    (cliqueP p n K).totalDegree ≤ K.card.choose 2 := by
  unfold cliqueP
  calc (∏ q ∈ (K ×ˢ K).filter (fun q => q.1 < q.2), edgeP p n (q.1 : ℕ) (q.2 : ℕ)).totalDegree
      ≤ ∑ q ∈ (K ×ˢ K).filter (fun q => q.1 < q.2), (edgeP p n (q.1 : ℕ) (q.2 : ℕ)).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _q ∈ (K ×ˢ K).filter (fun q => q.1 < q.2), 1 :=
        Finset.sum_le_sum (fun q _ => deg_edgeP p n _ _)
    _ = ((K ×ˢ K).filter (fun q => q.1 < q.2)).card := by simp
    _ ≤ K.card.choose 2 := card_pairs n K

theorem deg_cS [Fact p.Prime] (k : ℕ) (S : Finset (Fin n)) :
    (cS p n k S).totalDegree ≤ k.choose 2 := by
  unfold cS
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro K hK
  have h := deg_cliqueP p n K
  rwa [(mem_powersetCard.mp hK).2] at h

theorem deg_Qp [Fact p.Prime] (k l : ℕ) (Ss : Fin l → Finset (Fin n)) :
    (Qp p n k l Ss).totalDegree ≤ l * (p - 1) * k.choose 2 := by
  unfold Qp
  have hfac : ∀ t : Fin l, (1 - cS p n k (Ss t) ^ (p - 1)).totalDegree ≤ (p - 1) * k.choose 2 := by
    intro t
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_one]
    apply max_le (Nat.zero_le _)
    exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (deg_cS p n k (Ss t)))
  refine (MvPolynomial.totalDegree_sub _ _).trans ?_
  rw [MvPolynomial.totalDegree_one]
  apply max_le (Nat.zero_le _)
  calc (∏ t : Fin l, (1 - cS p n k (Ss t) ^ (p - 1))).totalDegree
      ≤ ∑ t : Fin l, (1 - cS p n k (Ss t) ^ (p - 1)).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _t : Fin l, (p - 1) * k.choose 2 := Finset.sum_le_sum (fun t _ => hfac t)
    _ = l * (p - 1) * k.choose 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

noncomputable def Zs (k : ℕ) (x : Fin (n * (n - 1) / 2) → Bool) : Finset (Finset (Fin n)) :=
  univ.filter (fun S : Finset (Fin n) => ((cnt (clF n k x) S : ℕ) : ZMod p) = 0)

noncomputable def Ts (k l : ℕ) (x : Fin (n * (n - 1) / 2) → Bool) :
    Finset (Fin l → Finset (Fin n)) :=
  univ.filter (fun Ss => (clF n k x).Nonempty ∧ ∀ t, Ss t ∈ Zs p n k x)

theorem card_Zs [Fact p.Prime] (k : ℕ) (x : Fin (n * (n - 1) / 2) → Bool)
    (h : (clF n k x).Nonempty) :
    (Zs p n k x).card * 2 ^ k ≤ (2 ^ k - 1) * 2 ^ n := by
  have h1 := nonzero_count p k (univ : Finset (Fin n)) (clF n k x) (by
    intro K hK
    have hK' : K ∈ ((univ : Finset (Fin n)).powersetCard k).filter (fun K => IsCl n x K) := hK
    exact ⟨subset_univ K, (mem_powersetCard.mp (mem_filter.mp hK').1).2⟩) h
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h1
  have h2 : (Zs p n k x).card +
      (univ.filter (fun S : Finset (Fin n) => ((cnt (clF n k x) S : ℕ) : ZMod p) ≠ 0)).card
        = 2 ^ n := by
    unfold Zs
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ k = m + 1 := ⟨2 ^ k - 1, by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega⟩
  rw [hm] at h1 ⊢
  rw [Nat.add_sub_cancel, ← h2] at *
  nlinarith

theorem card_Ts [Fact p.Prime] (k l : ℕ) (x : Fin (n * (n - 1) / 2) → Bool) :
    ((Ts p n k l x).card : ℝ) * 2 ^ (k * l) ≤ ((2 : ℝ) ^ k - 1) ^ l * ((2 : ℝ) ^ n) ^ l := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hnat : (Ts p n k l x).card * 2 ^ (k * l) ≤ (2 ^ k - 1) ^ l * (2 ^ n) ^ l := by
    by_cases h : (clF n k x).Nonempty
    · have hsub : Ts p n k l x ⊆ Fintype.piFinset (fun _ : Fin l => Zs p n k x) := by
        intro Ss hSs
        unfold Ts at hSs
        exact Fintype.mem_piFinset.mpr (fun t => (mem_filter.mp hSs).2.2 t)
      have hc := Finset.card_le_card hsub
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hc
      have hz := card_Zs p n k x h
      calc (Ts p n k l x).card * 2 ^ (k * l)
          ≤ (Zs p n k x).card ^ l * 2 ^ (k * l) := Nat.mul_le_mul_right _ hc
        _ = ((Zs p n k x).card * 2 ^ k) ^ l := by rw [mul_pow, ← pow_mul]
        _ ≤ ((2 ^ k - 1) * 2 ^ n) ^ l := Nat.pow_le_pow_left hz l
        _ = (2 ^ k - 1) ^ l * (2 ^ n) ^ l := mul_pow _ _ _
    · have hemp : Ts p n k l x = ∅ := by
        unfold Ts
        apply Finset.filter_eq_empty_iff.mpr
        intro Ss _ hSs
        exact h hSs.1
      rw [hemp, Finset.card_empty, zero_mul]
      exact Nat.zero_le _
  have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
  push_cast [Nat.cast_sub h1] at hcast
  exact hcast

theorem bad_mem [Fact p.Prime] (k l : ℕ) (Ss : Fin l → Finset (Fin n))
    (x : Fin (n * (n - 1) / 2) → Bool) (c : ZMod p)
    (hc1 : (∃ S : Finset (Fin n), S.card = k ∧ IsCl n x S) → c = 1)
    (hc0 : (¬ ∃ S : Finset (Fin n), S.card = k ∧ IsCl n x S) → c = 0)
    (hne : MvPolynomial.eval (ev p n x) (Qp p n k l Ss) ≠ c) : Ss ∈ Ts p n k l x := by
  unfold Ts
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  by_cases hne' : (clF n k x).Nonempty
  · refine ⟨hne', fun t => ?_⟩
    unfold Zs
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    by_contra hcn
    obtain ⟨K, hK⟩ := hne'
    have hK' : K ∈ ((univ : Finset (Fin n)).powersetCard k).filter (fun K => IsCl n x K) := hK
    have hK2 := mem_filter.mp hK'
    have hc : c = 1 := hc1 ⟨K, (mem_powersetCard.mp hK2.1).2, hK2.2⟩
    exact hne (by rw [hc]; exact eval_Qp_good p n k l Ss x ⟨t, hcn⟩)
  · exfalso
    have hemp : clF n k x = ∅ := not_nonempty_iff_eq_empty.mp hne'
    have hc : c = 0 := hc0 (by
      rintro ⟨S, hS, hcl⟩
      have hS' : S ∈ ((univ : Finset (Fin n)).powersetCard k).filter (fun K => IsCl n x K) :=
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ S, hS⟩, hcl⟩
      exact hne' ⟨S, hS'⟩)
    exact hne (by rw [hc]; exact eval_Qp_none p n k l Ss x hemp)

theorem averaging [Fact p.Prime] (k l : ℕ) (μ : (Fin (n * (n - 1) / 2) → Bool) → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) :
    ∃ Ss : Fin l → Finset (Fin n),
      (∑ x ∈ univ.filter (fun x => Ss ∈ Ts p n k l x), μ x) * 2 ^ (k * l)
        ≤ ((2 : ℝ) ^ k - 1) ^ l * ∑ x, μ x := by
  have e1 : ∀ Ss : Fin l → Finset (Fin n),
      (∑ x ∈ univ.filter (fun x => Ss ∈ Ts p n k l x), μ x) * 2 ^ (k * l) =
        ∑ x, (if Ss ∈ Ts p n k l x then μ x * 2 ^ (k * l) else 0) := by
    intro Ss
    rw [Finset.sum_mul, Finset.sum_filter]
  have e2 : ∀ x : Fin (n * (n - 1) / 2) → Bool,
      ∑ Ss : Fin l → Finset (Fin n), (if Ss ∈ Ts p n k l x then μ x * 2 ^ (k * l) else 0) =
        ((Ts p n k l x).card : ℝ) * (μ x * 2 ^ (k * l)) := by
    intro x
    have hf : univ.filter (fun Ss : Fin l → Finset (Fin n) => Ss ∈ Ts p n k l x) =
        Ts p n k l x := by
      ext Ss
      simp
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hf]
  have hcard : ((Fintype.card (Fin l → Finset (Fin n)) : ℕ) : ℝ) = ((2 : ℝ) ^ n) ^ l := by
    rw [Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rfl
  have hsum : ∑ Ss : Fin l → Finset (Fin n),
      (∑ x ∈ univ.filter (fun x => Ss ∈ Ts p n k l x), μ x) * 2 ^ (k * l)
        ≤ ∑ _Ss : Fin l → Finset (Fin n), ((2 : ℝ) ^ k - 1) ^ l * ∑ x, μ x := by
    simp only [e1]
    rw [Finset.sum_comm]
    simp only [e2]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have hT := card_Ts p n k l x
    calc ((Ts p n k l x).card : ℝ) * (μ x * 2 ^ (k * l))
        = ((Ts p n k l x).card : ℝ) * 2 ^ (k * l) * μ x := by ring
      _ ≤ ((2 : ℝ) ^ k - 1) ^ l * ((2 : ℝ) ^ n) ^ l * μ x :=
          mul_le_mul_of_nonneg_right hT (hμ x)
      _ = ((2 : ℝ) ^ n) ^ l * (((2 : ℝ) ^ k - 1) ^ l * μ x) := by ring
  obtain ⟨Ss, -, h⟩ := Finset.exists_le_of_sum_le univ_nonempty hsum
  exact ⟨Ss, h⟩

end

end PEqualNP.Outside.L_meta_171491

theorem PEqualNP.Outside.L_meta_171491 : (
  ∀ (p n k l : ℕ), p.Prime → ∀ μ : (Fin (n * (n - 1) / 2) → Bool) → ℝ, (∀ x, 0 ≤ μ x) →
    ∃ Q : MvPolynomial (Fin (n * (n - 1) / 2)) (ZMod p), Q.totalDegree ≤ l * (p - 1) * k.choose 2 ∧
      (∑ x ∈ Finset.univ.filter (fun x : Fin (n * (n - 1) / 2) → Bool =>
          MvPolynomial.eval (fun i => if x i = true then (1 : ZMod p) else 0) Q ≠
            (if (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
                (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) then (1 : ZMod p) else 0)), μ x) * 2 ^ (k * l)
        ≤ ((2 : ℝ) ^ k - 1) ^ l * ∑ x, μ x
  ) := by
  intro p n k l hp μ hμ
  have hfact : Fact p.Prime := ⟨hp⟩
  obtain ⟨Ss, hSs⟩ := PEqualNP.Outside.L_meta_171491.averaging p n k l μ hμ
  refine ⟨PEqualNP.Outside.L_meta_171491.Qp p n k l Ss,
    PEqualNP.Outside.L_meta_171491.deg_Qp p n k l Ss, ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hμ x)) (by positivity)) hSs
  intro x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  exact PEqualNP.Outside.L_meta_171491.bad_mem p n k l Ss x _ (fun h => if_pos h)
    (fun h => if_neg h) (Finset.mem_filter.mp hx).2
