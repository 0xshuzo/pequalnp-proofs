import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_171465

private def pIdx (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

private lemma pIdx_lt {i j m : ℕ} (hij : i < j) (hjm : j < m) :
    pIdx i j < m * (m - 1) / 2 := by
  unfold pIdx
  have h1 : j * (j - 1) / 2 + j = (j + 1) * j / 2 := by
    have h2 : j * (j - 1) + 2 * j = (j + 1) * j := by
      cases j with
      | zero => omega
      | succ k => simp [Nat.mul_add, Nat.add_mul]; ring
    omega
  have h2 : (j + 1) * j / 2 ≤ m * (m - 1) / 2 := by
    apply Nat.div_le_div_right
    have hm1 : j ≤ m - 1 := by omega
    have hm2 : j + 1 ≤ m := by omega
    exact Nat.mul_le_mul hm2 hm1
  omega

private lemma pIdx_inj {i1 j1 i2 j2 : ℕ} (h1 : i1 < j1) (h2 : i2 < j2)
    (heq : pIdx i1 j1 = pIdx i2 j2) : i1 = i2 ∧ j1 = j2 := by
  have hlt : ∀ a b c d : ℕ, a < b → b < d → pIdx a b < pIdx c d := by
    intro a b c d hab hbd
    have h := pIdx_lt hab hbd
    unfold pIdx at *
    omega
  by_cases hj : j1 = j2
  · subst hj; unfold pIdx at heq; exact ⟨by omega, rfl⟩
  · rcases lt_or_gt_of_ne hj with hlt12 | hgt12
    · exact absurd heq (ne_of_lt (hlt i1 j1 i2 j2 h1 hlt12))
    · exact absurd heq.symm (ne_of_lt (hlt i2 j2 i1 j1 h2 hgt12))

private lemma pIdx_surj {m e : ℕ} (he : e < m * (m - 1) / 2) :
    ∃ u v : Fin m, u.val < v.val ∧ pIdx u.val v.val = e := by
  let S := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1.val < p.2.val)
  have hsub : S.image (fun p => pIdx p.1.val p.2.val) ⊆ Finset.range (m * (m - 1) / 2) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
    exact Finset.mem_range.mpr (pIdx_lt hlt p.2.isLt)
  have hinj : Set.InjOn (fun p : Fin m × Fin m => pIdx p.1.val p.2.val) (S : Set _) := by
    intro p1 hp1 p2 hp2 heq
    have h1 : p1.1.val < p1.2.val := (Finset.mem_filter.mp hp1).2
    have h2 : p2.1.val < p2.2.val := (Finset.mem_filter.mp hp2).2
    rcases pIdx_inj h1 h2 heq with ⟨ha, hb⟩
    exact Prod.ext (Fin.ext ha) (Fin.ext hb)
  have hcardS : S.card = m * (m - 1) / 2 := by
    have hbij : S.card = (Finset.univ.powersetCard 2 : Finset (Finset (Fin m))).card := by
      refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
        have hne : p.1 ≠ p.2 := fun h => by rw [h] at hlt; omega
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩
      · intro p1 hp1 p2 hp2 heq
        have h1 : p1.1.val < p1.2.val := (Finset.mem_filter.mp hp1).2
        have h2 : p2.1.val < p2.2.val := (Finset.mem_filter.mp hp2).2
        have h1a : p1.1 ∈ ({p2.1, p2.2} : Finset (Fin m)) := by rw [← heq]; simp
        have h1b : p1.2 ∈ ({p2.1, p2.2} : Finset (Fin m)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1a h1b
        rcases h1a with ha | ha <;> rcases h1b with hb | hb
        · rw [ha, hb] at h1; omega
        · exact Prod.ext ha hb
        · rw [ha, hb] at h1; omega
        · rw [ha, hb] at h1; omega
      · intro s hs
        rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2 with ⟨a, b, hab, rfl⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
  have heq_img : S.image (fun p => pIdx p.1.val p.2.val) = Finset.range (m * (m - 1) / 2) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, hcardS]
  have hmem : e ∈ S.image (fun p => pIdx p.1.val p.2.val) := by
    rw [heq_img]; exact Finset.mem_range.mpr he
  rcases Finset.mem_image.mp hmem with ⟨⟨u, v⟩, hp, hpe⟩
  exact ⟨u, v, (Finset.mem_filter.mp hp).2, hpe⟩

private def stepEdges : List (Fin 22 × Fin 22) :=
  [ (7, 6), (7, 2),
    (8, 3), (9, 7), (8, 9), (8, 10), (9, 10), (10, 2),
    (11, 10), (11, 2),
    (12, 10), (12, 1),
    (13, 4), (13, 1), (14, 5), (14, 2), (15, 13), (15, 14), (15, 10),
    (16, 4), (16, 2), (17, 5), (17, 0), (18, 16), (18, 17), (18, 11),
    (19, 4), (19, 0), (20, 5), (20, 1), (21, 19), (21, 20), (21, 12) ]

private def stepEval (s_in a b s_out : Fin 3) (f : Fin 15 → Fin 3) : Fin 22 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => s_in
  | ⟨4, _⟩ => a
  | ⟨5, _⟩ => b
  | ⟨6, _⟩ => s_out
  | ⟨k + 7, h⟩ => f ⟨k, by omega⟩

private def stepValid (s_in a b s_out : Fin 3) (f : Fin 15 → Fin 3) : Bool :=
  stepEdges.all (fun e => decide (stepEval s_in a b s_out f e.1 ≠ stepEval s_in a b s_out f e.2))

private def stepWitness (s_in a b s_out : Fin 3) : Fin 15 → Fin 3 :=
  match s_in, a, b, s_out with
  | 0, 0, 0, 0 => ![1, 2, 0, 1, 0, 0, 2, 1, 0, 1, 1, 2, 2, 2, 1]
  | 0, 0, 1, 0 => ![1, 1, 2, 0, 1, 2, 2, 0, 1, 1, 2, 0, 1, 2, 0]
  | 0, 0, 2, 0 => ![1, 1, 2, 0, 1, 2, 2, 0, 1, 1, 1, 0, 2, 0, 1]
  | 0, 1, 0, 0 => ![1, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 2, 2, 0]
  | 0, 1, 1, 0 => ![1, 2, 0, 1, 0, 0, 0, 0, 2, 0, 2, 1, 2, 0, 1]
  | 0, 1, 2, 0 => ![1, 1, 2, 0, 1, 2, 0, 0, 1, 0, 1, 2, 2, 0, 1]
  | 0, 2, 0, 0 => ![1, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 1, 2, 0]
  | 0, 2, 1, 0 => ![1, 1, 2, 0, 1, 2, 0, 0, 1, 1, 2, 0, 1, 2, 0]
  | 0, 2, 2, 0 => ![1, 2, 0, 1, 0, 0, 0, 0, 2, 0, 1, 2, 1, 0, 2]
  | 0, 0, 1, 1 => ![0, 1, 2, 0, 1, 2, 2, 0, 1, 1, 2, 0, 1, 2, 0]
  | 0, 0, 2, 1 => ![0, 1, 2, 0, 1, 2, 2, 0, 1, 1, 1, 0, 2, 0, 1]
  | 0, 1, 0, 1 => ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 2, 2, 0]
  | 0, 1, 2, 1 => ![0, 1, 2, 0, 1, 2, 0, 0, 1, 0, 1, 2, 2, 0, 1]
  | 0, 2, 0, 1 => ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 1, 2, 0]
  | 0, 2, 1, 1 => ![0, 1, 2, 0, 1, 2, 0, 0, 1, 1, 2, 0, 1, 2, 0]
  | 1, 0, 0, 1 => ![0, 0, 2, 1, 0, 0, 2, 1, 0, 1, 1, 2, 2, 2, 1]
  | 1, 0, 1, 1 => ![0, 2, 1, 0, 1, 2, 2, 0, 1, 1, 2, 0, 1, 2, 0]
  | 1, 0, 2, 1 => ![0, 2, 1, 0, 1, 2, 2, 0, 1, 1, 1, 0, 2, 0, 1]
  | 1, 1, 0, 1 => ![0, 2, 1, 0, 1, 2, 0, 1, 2, 0, 1, 2, 2, 2, 0]
  | 1, 1, 1, 1 => ![0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 2, 1, 2, 0, 1]
  | 1, 1, 2, 1 => ![0, 2, 1, 0, 1, 2, 0, 0, 1, 0, 1, 2, 2, 0, 1]
  | 1, 2, 0, 1 => ![0, 2, 1, 0, 1, 2, 0, 1, 2, 0, 1, 2, 1, 2, 0]
  | 1, 2, 1, 1 => ![0, 2, 1, 0, 1, 2, 0, 0, 1, 1, 2, 0, 1, 2, 0]
  | 1, 2, 2, 1 => ![0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 1, 2, 1, 0, 2]
  | _, _, _, _ => fun _ => 0

private lemma stepWitness_ok :
    ∀ s_in a b s_out : Fin 3,
      ((s_in = 0 ∧ s_out = 0) ∨ (s_in = 1 ∧ s_out = 1) ∨ (s_in = 0 ∧ s_out = 1 ∧ a ≠ b)) →
      stepValid s_in a b s_out (stepWitness s_in a b s_out) = true := by
  decide

private lemma step_forbid_01_eq (a : Fin 3) (f : Fin 15 → Fin 3)
    (h : ∀ e ∈ stepEdges, stepEval 0 a a 1 f e.1 ≠ stepEval 0 a a 1 f e.2) : False := by
  have he : ∀ u v : Fin 22, (u, v) ∈ stepEdges → stepEval 0 a a 1 f u ≠ stepEval 0 a a 1 f v :=
    fun u v hmem => h (u, v) hmem
  have h7_6 := he 7 6 (by decide)
  have h7_2 := he 7 2 (by decide)
  have h7 : f 0 = 0 := by
    simp only [stepEval] at h7_6 h7_2
    generalize hf0 : f 0 = v0 at *; fin_cases v0 <;> simp_all
  have h8_3 := he 8 3 (by decide)
  have h9_7 := he 9 7 (by decide)
  have h8_9 := he 8 9 (by decide)
  have h8_10 := he 8 10 (by decide)
  have h9_10 := he 9 10 (by decide)
  have h10_2 := he 10 2 (by decide)
  have h10 : f 3 = 0 := by
    simp only [stepEval, h7] at h8_3 h9_7 h8_9 h8_10 h9_10 h10_2
    generalize hf1 : f 1 = v1 at *; generalize hf2 : f 2 = v2 at *; generalize hf3 : f 3 = v3 at *
    fin_cases v1 <;> fin_cases v2 <;> fin_cases v3 <;> simp_all
  have h11_10 := he 11 10 (by decide)
  have h11_2 := he 11 2 (by decide)
  have h11 : f 4 = 1 := by
    simp only [stepEval, h10] at h11_10 h11_2
    generalize hf4 : f 4 = v4 at *; fin_cases v4 <;> simp_all
  have h12_10 := he 12 10 (by decide)
  have h12_1 := he 12 1 (by decide)
  have h12 : f 5 = 2 := by
    simp only [stepEval, h10] at h12_10 h12_1
    generalize hf5 : f 5 = v5 at *; fin_cases v5 <;> simp_all
  fin_cases a
  · have h1 := he 13 4 (by decide); have h2 := he 13 1 (by decide)
    have h3 := he 14 5 (by decide); have h4 := he 14 2 (by decide)
    have h5 := he 15 13 (by decide); have h6 := he 15 14 (by decide); have h7' := he 15 10 (by decide)
    simp only [stepEval, h10] at h1 h2 h3 h4 h5 h6 h7'
    generalize hu : f 6 = u at *; generalize hv : f 7 = v at *; generalize hw : f 8 = w at *
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all
  · have h1 := he 16 4 (by decide); have h2 := he 16 2 (by decide)
    have h3 := he 17 5 (by decide); have h4 := he 17 0 (by decide)
    have h5 := he 18 16 (by decide); have h6 := he 18 17 (by decide); have h7' := he 18 11 (by decide)
    simp only [stepEval, h11] at h1 h2 h3 h4 h5 h6 h7'
    generalize hu : f 9 = u at *; generalize hv : f 10 = v at *; generalize hw : f 11 = w at *
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all
  · have h1 := he 19 4 (by decide); have h2 := he 19 0 (by decide)
    have h3 := he 20 5 (by decide); have h4 := he 20 1 (by decide)
    have h5 := he 21 19 (by decide); have h6 := he 21 20 (by decide); have h7' := he 21 12 (by decide)
    simp only [stepEval, h12] at h1 h2 h3 h4 h5 h6 h7'
    generalize hu : f 12 = u at *; generalize hv : f 13 = v at *; generalize hw : f 14 = w at *
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all

private def vNode (t : ℕ) (u r : ℕ) : ℕ := u * t + r
private def palNode (q t c : ℕ) : ℕ := q * t + c
private def blkBase (q t e r : ℕ) : ℕ := q * t + 3 + (e * t + r) * 16
private def sNode (q t e r : ℕ) : ℕ :=
  if r = 0 then palNode q t 0
  else if r = t then palNode q t 1
  else blkBase q t e (r - 1)
private def intNode (q t e r k : ℕ) : ℕ := blkBase q t e r + 1 + k

private def stepVertex (q t u v e r : ℕ) : Fin 22 → ℕ
  | ⟨0, _⟩ => palNode q t 0
  | ⟨1, _⟩ => palNode q t 1
  | ⟨2, _⟩ => palNode q t 2
  | ⟨3, _⟩ => sNode q t e r
  | ⟨4, _⟩ => vNode t u r
  | ⟨5, _⟩ => vNode t v r
  | ⟨6, _⟩ => sNode q t e (r + 1)
  | ⟨k + 7, _⟩ => intNode q t e r k

private lemma stepVertex_lt (t q N : ℕ) (ht : 1 ≤ t) (hq : 4 ≤ q)
    (hN : q * t + q * (q - 1) / 2 * t * 17 ≤ N)
    {u v r : ℕ} (hu : u < q) (hv : v < q) (huv : u < v) (hr : r < t) (m : Fin 22) :
    stepVertex q t u v (pIdx u v) r m < N := by
  have he : pIdx u v < q * (q - 1) / 2 := pIdx_lt huv hv
  have hq2 : 6 ≤ q * (q - 1) / 2 := by
    have h1 : 3 ≤ q - 1 := by omega
    have h2 : 12 ≤ q * (q - 1) := by nlinarith
    omega
  have hbudget : q * t + 3 + q * (q - 1) / 2 * t * 16 ≤ N := by
    have hmul : q * (q - 1) / 2 * t * 17 = q * (q - 1) / 2 * t * 16 + q * (q - 1) / 2 * t := by ring
    have hge3 : 3 ≤ q * (q - 1) / 2 * t := by nlinarith
    omega
  have her : pIdx u v * t + r + 1 ≤ q * (q - 1) / 2 * t := by
    have : (pIdx u v + 1) * t ≤ q * (q - 1) / 2 * t := Nat.mul_le_mul_right t (by omega)
    nlinarith
  have hut : u * t + r < q * t := by nlinarith
  have hvt : v * t + r < q * t := by nlinarith
  match m with
  | ⟨0, _⟩ => dsimp [stepVertex, palNode]; omega
  | ⟨1, _⟩ => dsimp [stepVertex, palNode]; omega
  | ⟨2, _⟩ => dsimp [stepVertex, palNode]; omega
  | ⟨3, _⟩ =>
      dsimp [stepVertex, sNode]
      split_ifs <;> dsimp [palNode, blkBase] <;> omega
  | ⟨4, _⟩ => dsimp [stepVertex, vNode]; omega
  | ⟨5, _⟩ => dsimp [stepVertex, vNode]; omega
  | ⟨6, _⟩ =>
      dsimp [stepVertex, sNode]
      split_ifs <;> dsimp [palNode, blkBase] <;> omega
  | ⟨k + 7, hk⟩ =>
      dsimp [stepVertex, intNode, blkBase]
      omega

private noncomputable def pIdxDecode {m e : ℕ} (he : e < m * (m - 1) / 2) : Fin m × Fin m :=
  (Classical.choose (pIdx_surj he), Classical.choose (Classical.choose_spec (pIdx_surj he)))

private lemma pIdxDecode_spec {m e : ℕ} (he : e < m * (m - 1) / 2) :
    (pIdxDecode he).1.val < (pIdxDecode he).2.val ∧
    pIdx (pIdxDecode he).1.val (pIdxDecode he).2.val = e :=
  Classical.choose_spec (Classical.choose_spec (pIdx_surj he))

private lemma pIdxDecode_eq {m : ℕ} {u v : Fin m} (huv : u.val < v.val)
    (he : pIdx u.val v.val < m * (m - 1) / 2) :
    pIdxDecode he = (u, v) := by
  have hspec := pIdxDecode_spec he
  rcases pIdx_inj hspec.1 huv hspec.2 with ⟨h1, h2⟩
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

open Classical in
private noncomputable def edgeClass (t q : ℕ) (i j : ℕ) : Option (Option (Fin q × Fin q)) :=
  if i < j ∧ q * t ≤ i ∧ j < q * t + 3 then some none
  else if _h1 : i < j ∧ q * t + 3 ≤ j ∧ j < q * t + 3 + (q * (q - 1) / 2) * t * 16 ∧ 1 ≤ t then
    let idx := (j - (q * t + 3)) / 16
    let e := idx / t
    let r := idx % t
    if he : e < q * (q - 1) / 2 then
      let pr := pIdxDecode he
      if (r + 1 < t ∧ i = palNode q t 2 ∧ j = blkBase q t e r) ∨
         stepEdges.any (fun p =>
           let a := stepVertex q t pr.1.val pr.2.val e r p.1
           let b := stepVertex q t pr.1.val pr.2.val e r p.2
           decide ((a = i ∧ b = j) ∨ (a = j ∧ b = i)))
      then some (some pr)
      else none
    else none
  else none

private lemma stepVertex_pair_max_in_blk {t q u v e r : ℕ} (hu : u < q) (hv : v < q) (hr : r < t)
    {p : Fin 22 × Fin 22} (hp : p ∈ stepEdges) :
    let a := stepVertex q t u v e r p.1
    let b := stepVertex q t u v e r p.2
    a ≠ b ∧ blkBase q t e r ≤ max a b ∧ max a b < blkBase q t e r + 16 := by
  have huv_lt : u * t + r < q * t ∧ v * t + r < q * t := ⟨by nlinarith, by nlinarith⟩
  simp only [stepEdges, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp [stepVertex, palNode, vNode, sNode, intNode, blkBase]
    try split_ifs
    all_goals try dsimp [palNode, blkBase]
    all_goals refine ⟨by omega, by omega, by omega⟩

private lemma edgeClass_step_eq (t q : ℕ) (ht : 1 ≤ t) {u v : Fin q} (huv : u.val < v.val)
    {r : ℕ} (hr : r < t) {p : Fin 22 × Fin 22} (hp : p ∈ stepEdges) :
    let a := stepVertex q t u.val v.val (pIdx u.val v.val) r p.1
    let b := stepVertex q t u.val v.val (pIdx u.val v.val) r p.2
    edgeClass t q (min a b) (max a b) = some (some (u, v)) := by
  classical
  dsimp only
  set e := pIdx u.val v.val
  have he : e < q * (q - 1) / 2 := pIdx_lt huv v.isLt
  rcases stepVertex_pair_max_in_blk u.isLt v.isLt hr hp with ⟨hne, hlo, hhi⟩
  set a := stepVertex q t u.val v.val e r p.1
  set b := stepVertex q t u.val v.val e r p.2
  have hmin_lt : min a b < max a b := by omega
  have hmax_lt_bound : max a b < q * t + 3 + (q * (q - 1) / 2) * t * 16 := by
    unfold blkBase at hhi
    have : (e * t + r + 1) * 16 ≤ q * (q - 1) / 2 * t * 16 := by
      have : e * t + r + 1 ≤ q * (q - 1) / 2 * t := by
        have : (e + 1) * t ≤ q * (q - 1) / 2 * t := Nat.mul_le_mul_right t (by omega)
        nlinarith
      omega
    omega
  have hidx : (max a b - (q * t + 3)) / 16 = e * t + r := by
    unfold blkBase at hlo hhi; omega
  have he_eq : (e * t + r) / t = e := by
    rw [mul_comm e t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt hr, Nat.add_zero]
  have hr_eq : (e * t + r) % t = r := by
    rw [mul_comm e t, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  unfold edgeClass
  have hnotpal : ¬ (min a b < max a b ∧ q * t ≤ min a b ∧ max a b < q * t + 3) := by
    unfold blkBase at hlo; omega
  rw [if_neg hnotpal]
  have hcond1 : min a b < max a b ∧ q * t + 3 ≤ max a b ∧
      max a b < q * t + 3 + q * (q - 1) / 2 * t * 16 ∧ 1 ≤ t :=
    ⟨hmin_lt, by unfold blkBase at hlo; omega, hmax_lt_bound, ht⟩
  rw [dif_pos hcond1]
  simp only [hidx, he_eq, hr_eq, dif_pos he, pIdxDecode_eq huv he]
  have hany : stepEdges.any (fun q' =>
      let a' := stepVertex q t u.val v.val e r q'.1
      let b' := stepVertex q t u.val v.val e r q'.2
      decide ((a' = min a b ∧ b' = max a b) ∨ (a' = max a b ∧ b' = min a b))) = true := by
    rw [List.any_eq_true]
    refine ⟨p, hp, ?_⟩
    simp only [decide_eq_true_eq]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left; exact ⟨(min_eq_left (le_of_lt hlt)).symm, (max_eq_right (le_of_lt hlt)).symm⟩
    · right; exact ⟨(max_eq_left (le_of_lt hgt)).symm, (min_eq_right (le_of_lt hgt)).symm⟩
  simp only [hany, or_true, ↓reduceIte]

private lemma edgeClass_sNode_pal2 (t q : ℕ) (ht : 1 ≤ t) {u v : Fin q} (huv : u.val < v.val)
    {r : ℕ} (hr : r + 1 < t) :
    edgeClass t q (palNode q t 2) (blkBase q t (pIdx u.val v.val) r) = some (some (u, v)) := by
  classical
  set e := pIdx u.val v.val
  have he : e < q * (q - 1) / 2 := pIdx_lt huv v.isLt
  have hlt : palNode q t 2 < blkBase q t e r := by unfold palNode blkBase; omega
  have hmax_lt : blkBase q t e r < q * t + 3 + q * (q - 1) / 2 * t * 16 := by
    unfold blkBase
    have : e * t + r < q * (q - 1) / 2 * t := by
      have : (e + 1) * t ≤ q * (q - 1) / 2 * t := Nat.mul_le_mul_right t (by omega)
      nlinarith
    omega
  have hidx : (blkBase q t e r - (q * t + 3)) / 16 = e * t + r := by unfold blkBase; omega
  have he_eq : (e * t + r) / t = e := by
    rw [mul_comm e t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hr_eq : (e * t + r) % t = r := by
    rw [mul_comm e t, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  unfold edgeClass
  rw [if_neg (by unfold blkBase; omega)]
  rw [dif_pos ⟨hlt, by unfold blkBase; omega, hmax_lt, ht⟩]
  simp only [hidx, he_eq, hr_eq, dif_pos he, pIdxDecode_eq huv he, hr, true_and, true_or, ↓reduceIte]

private noncomputable def projVec (t q N : ℕ) (adj : Fin q → Fin q → Bool) :
    Fin (N * (N - 1) / 2) → Bool := fun idx =>
  let pr := pIdxDecode idx.isLt
  match edgeClass t q pr.1.val pr.2.val with
  | none => false
  | some none => true
  | some (some (a, b)) => adj a b

private lemma projVec_at (t q N : ℕ) (adj : Fin q → Fin q → Bool)
    {i j : Fin N} (hij : i.val < j.val) :
    (List.ofFn (projVec t q N adj)).getD (pIdx i.val j.val) false =
      match edgeClass t q i.val j.val with
      | none => false
      | some none => true
      | some (some (a, b)) => adj a b := by
  have hlt : pIdx i.val j.val < N * (N - 1) / 2 := pIdx_lt hij j.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hlt]
  simp only [Option.getD_some, projVec, pIdxDecode_eq hij hlt]

private lemma fin3_cover : ∀ c0 c1 c2 z : Fin 3,
    c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 → z = c0 ∨ z = c1 ∨ z = c2 := by
  decide

private lemma proj_colorable_imp (t q N : ℕ) (ht : 1 ≤ t) (hq : 4 ≤ q)
    (hN : q * t + q * (q - 1) / 2 * t * 17 ≤ N) (adj : Fin q → Fin q → Bool)
    (col : Fin N → Fin 3)
    (hcol : ∀ i j : Fin N, i.val < j.val →
      (List.ofFn (projVec t q N adj)).getD (pIdx i.val j.val) false = true → col i ≠ col j) :
    ∃ c : Fin q → Fin t → Fin 3, ∀ u v : Fin q, u.val < v.val → adj u v = true → c u ≠ c v := by
  have hq2 : 6 ≤ q * (q - 1) / 2 := by
    have h1 : 3 ≤ q - 1 := by omega
    have h2 : 12 ≤ q * (q - 1) := by nlinarith
    omega
  have hp_lt : ∀ k : Fin 3, palNode q t k.val < N := fun k => by
    unfold palNode
    have hge3 : 3 ≤ q * (q - 1) / 2 * t := by nlinarith
    omega
  let P0 : Fin N := ⟨palNode q t 0, hp_lt 0⟩
  let P1 : Fin N := ⟨palNode q t 1, hp_lt 1⟩
  let P2 : Fin N := ⟨palNode q t 2, hp_lt 2⟩
  have hpal_ne : ∀ a b : Fin 3, a.val < b.val →
      col ⟨palNode q t a.val, hp_lt a⟩ ≠ col ⟨palNode q t b.val, hp_lt b⟩ := by
    intro a b hab
    have hlt_ab : palNode q t a.val < palNode q t b.val := by unfold palNode; omega
    apply hcol ⟨palNode q t a.val, hp_lt a⟩ ⟨palNode q t b.val, hp_lt b⟩ hlt_ab
    rw [projVec_at t q N adj hlt_ab]
    dsimp only [edgeClass]
    rw [if_pos (by unfold palNode; omega)]
  have h01 : col P0 ≠ col P1 := hpal_ne 0 1 (by decide)
  have h02 : col P0 ≠ col P2 := hpal_ne 0 2 (by decide)
  have h12 : col P1 ≠ col P2 := hpal_ne 1 2 (by decide)

  let perm : Fin 3 → Fin 3 := fun x =>
    if x = col P0 then 0 else if x = col P1 then 1 else 2
  have hperm_inj : Function.Injective perm := by
    intro x y hxy
    rcases fin3_cover (col P0) (col P1) (col P2) x h01 h02 h12 with rfl | rfl | rfl <;>
      rcases fin3_cover (col P0) (col P1) (col P2) y h01 h02 h12 with rfl | rfl | rfl <;>
      simp [perm, h01, h02, h12, h01.symm, h02.symm, h12.symm] at hxy ⊢
  let col' : Fin N → Fin 3 := fun x => perm (col x)
  have hcol'_ne : ∀ i j : Fin N, i.val < j.val →
      (List.ofFn (projVec t q N adj)).getD (pIdx i.val j.val) false = true → col' i ≠ col' j :=
    fun i j hij h => fun heq => hcol i j hij h (hperm_inj heq)
  have hcol'_pal0 : col' P0 = 0 := by simp [col', perm]
  have hcol'_pal1 : col' P1 = 1 := by simp [col', perm, h01.symm]
  have hcol'_pal2 : col' P2 = 2 := by simp [col', perm, h02.symm, h12.symm]
  refine ⟨fun u r => col' ⟨vNode t u.val r.val, by
    unfold vNode
    have hlt : u.val * t + r.val < q * t := by nlinarith [u.isLt, r.isLt]
    omega⟩, ?_⟩
  intro u v huv hadj hceq
  set e := pIdx u.val v.val
  have hs_lt : ∀ r ≤ t, sNode q t e r < N := by
    intro r hr
    by_cases hr0 : r = 0
    · simp only [sNode, if_pos hr0]; exact hp_lt 0
    · by_cases hrt : r = t
      · simp only [sNode, if_neg hr0, if_pos hrt]; exact hp_lt 1
      · have h := stepVertex_lt t q N ht hq hN u.isLt v.isLt huv (r := r - 1) (by omega) 6
        simpa [stepVertex, sNode, hr0, hrt, Nat.sub_add_cancel (by omega : 1 ≤ r)] using h
  have hzero : ∀ r (hr : r ≤ t), col' ⟨sNode q t e r, hs_lt r hr⟩ = 0 := by
    intro r
    induction r with
    | zero => intro _; simpa [sNode, P0] using hcol'_pal0
    | succ r ih =>
        intro hr1
        have hr_lt : r < t := by omega
        have hr0 : col' ⟨sNode q t e r, hs_lt r (by omega)⟩ = 0 := ih (by omega)
        have hstep_ne : ∀ p ∈ stepEdges,
            col' ⟨stepVertex q t u.val v.val e r p.1,
              stepVertex_lt t q N ht hq hN u.isLt v.isLt huv hr_lt p.1⟩ ≠
            col' ⟨stepVertex q t u.val v.val e r p.2,
              stepVertex_lt t q N ht hq hN u.isLt v.isLt huv hr_lt p.2⟩ := by
          intro p hp
          set a := stepVertex q t u.val v.val e r p.1
          set b := stepVertex q t u.val v.val e r p.2
          have ha_lt := stepVertex_lt t q N ht hq hN u.isLt v.isLt huv hr_lt p.1
          have hb_lt := stepVertex_lt t q N ht hq hN u.isLt v.isLt huv hr_lt p.2
          have hne := (stepVertex_pair_max_in_blk (e := e) u.isLt v.isLt hr_lt hp).1
          have hec := edgeClass_step_eq t q ht huv hr_lt hp
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmin : min a b = a := min_eq_left (le_of_lt hlt)
            have hmax : max a b = b := max_eq_right (le_of_lt hlt)
            have hec' : edgeClass t q a b = some (some (u, v)) := by
              change edgeClass t q (min a b) (max a b) = some (some (u, v)) at hec
              rwa [hmin, hmax] at hec
            apply hcol'_ne ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ hlt
            rw [projVec_at t q N adj hlt]
            dsimp only
            rw [hec']; exact hadj
          · have hmin : min a b = b := min_eq_right (le_of_lt hgt)
            have hmax : max a b = a := max_eq_left (le_of_lt hgt)
            have hec' : edgeClass t q b a = some (some (u, v)) := by
              change edgeClass t q (min a b) (max a b) = some (some (u, v)) at hec
              rwa [hmin, hmax] at hec
            exact Ne.symm (hcol'_ne ⟨b, hb_lt⟩ ⟨a, ha_lt⟩ hgt (by
              rw [projVec_at t q N adj hgt]
              dsimp only
              rw [hec']; exact hadj))
        have hs_ne2 : col' ⟨sNode q t e (r + 1), hs_lt (r + 1) hr1⟩ ≠ 2 := by
          by_cases hrt : r + 1 = t
          · have : (⟨sNode q t e (r + 1), hs_lt (r + 1) hr1⟩ : Fin N) = P1 :=
              Fin.ext (by simp only [sNode, if_neg (Nat.succ_ne_zero r), if_pos hrt, P1])
            rw [this, hcol'_pal1]; decide
          · have hec := edgeClass_sNode_pal2 t q ht huv (by omega : r + 1 < t)
            have hlt : palNode q t 2 < blkBase q t e r := by unfold palNode blkBase; omega
            have hs_eq : sNode q t e (r + 1) = blkBase q t e r := by
              simp only [sNode, if_neg (Nat.succ_ne_zero r), if_neg hrt, Nat.add_sub_cancel]
            have hne := hcol'_ne P2 ⟨sNode q t e (r + 1), hs_lt (r + 1) hr1⟩
              (by show palNode q t 2 < sNode q t e (r + 1); rw [hs_eq]; exact hlt) (by
                rw [projVec_at t q N adj (by show palNode q t 2 < sNode q t e (r + 1); rw [hs_eq]; exact hlt)]
                change (match edgeClass t q (palNode q t 2) (sNode q t e (r + 1)) with
                  | none => false | some none => true | some (some (a, b)) => adj a b) = true
                rw [hs_eq, hec]; exact hadj)
            rw [hcol'_pal2] at hne; exact Ne.symm hne
        have hs_ne1 : col' ⟨sNode q t e (r + 1), hs_lt (r + 1) hr1⟩ ≠ 1 := by
          intro hs1
          let aCol := col' ⟨vNode t u.val r, by
            unfold vNode
            have hlt : u.val * t + r < q * t := by nlinarith [u.isLt]
            omega⟩
          have hbCol : col' ⟨vNode t v.val r, by
              unfold vNode
              have hlt : v.val * t + r < q * t := by nlinarith [v.isLt]
              omega⟩ = aCol := by
            have := congrFun hceq ⟨r, hr_lt⟩
            exact this.symm
          let fInt : Fin 15 → Fin 3 := fun k =>
            col' ⟨intNode q t e r k.val,
              stepVertex_lt t q N ht hq hN u.isLt v.isLt huv hr_lt ⟨k.val + 7, by omega⟩⟩
          have heval : ∀ m : Fin 22,
              col' ⟨stepVertex q t u.val v.val e r m,
                stepVertex_lt t q N ht hq hN u.isLt v.isLt huv hr_lt m⟩ =
              stepEval 0 aCol aCol 1 fInt m := by
            intro m
            match m with
            | ⟨0, _⟩ => exact hcol'_pal0
            | ⟨1, _⟩ => exact hcol'_pal1
            | ⟨2, _⟩ => exact hcol'_pal2
            | ⟨3, _⟩ => exact hr0
            | ⟨4, _⟩ => rfl
            | ⟨5, _⟩ => exact hbCol
            | ⟨6, _⟩ => exact hs1
            | ⟨k + 7, _⟩ => rfl
          exact step_forbid_01_eq aCol fInt (fun p hp => by
            rw [← heval p.1, ← heval p.2]; exact hstep_ne p hp)
        generalize hcv : col' ⟨sNode q t e (r + 1), hs_lt (r + 1) hr1⟩ = cv at hs_ne1 hs_ne2 ⊢
        fin_cases cv <;> simp_all
  have ht0 := hzero t le_rfl
  have hteq : (⟨sNode q t e t, hs_lt t le_rfl⟩ : Fin N) = P1 :=
    Fin.ext (by
      show sNode q t e t = palNode q t 1
      unfold sNode
      rw [if_neg (by omega : t ≠ 0), if_pos rfl])
  rw [hteq, hcol'_pal1] at ht0
  exact absurd ht0 (by decide)

private lemma colorable_imp_proj (t q N : ℕ) (ht : 1 ≤ t) (hq : 4 ≤ q)
    (hN : q * t + q * (q - 1) / 2 * t * 17 ≤ N) (adj : Fin q → Fin q → Bool)
    (c : Fin q → Fin t → Fin 3)
    (hc : ∀ u v : Fin q, u.val < v.val → adj u v = true → c u ≠ c v) :
    ∃ col : Fin N → Fin 3, ∀ i j : Fin N, i.val < j.val →
      (List.ofFn (projVec t q N adj)).getD (pIdx i.val j.val) false = true → col i ≠ col j := by
  classical

  let r0Of : ∀ e : ℕ, e < q * (q - 1) / 2 → ℕ := fun e he =>
    let pr := pIdxDecode he
    if hdiff : ∃ r : Fin t, c pr.1 r ≠ c pr.2 r then
      Nat.find (show ∃ r : ℕ, ∃ hr : r < t, c pr.1 ⟨r, hr⟩ ≠ c pr.2 ⟨r, hr⟩ by
        rcases hdiff with ⟨r, hr⟩; exact ⟨r.val, r.isLt, hr⟩)
    else 0
  let col : Fin N → Fin 3 := fun x =>
    if hx1 : x.val < q * t then
      c ⟨x.val / t, (Nat.div_lt_iff_lt_mul (by omega : 0 < t)).mpr hx1⟩
        ⟨x.val % t, Nat.mod_lt _ (by omega)⟩
    else if hx2 : x.val < q * t + 3 then
      ⟨x.val - q * t, by omega⟩
    else if hx3 : x.val < q * t + 3 + (q * (q - 1) / 2) * t * 16 then
      let idx := (x.val - (q * t + 3)) / 16
      let off := (x.val - (q * t + 3)) % 16
      let e := idx / t
      let r := idx % t
      if he : e < q * (q - 1) / 2 then
        let pr := pIdxDecode he
        let r0 := r0Of e he
        if off = 0 then
          if r < r0 then 0 else 1
        else
          let s_in : Fin 3 := if r ≤ r0 then 0 else 1
          let s_out : Fin 3 := if r < r0 then 0 else 1
          stepWitness s_in (c pr.1 ⟨r, Nat.mod_lt _ (by omega)⟩)
            (c pr.2 ⟨r, Nat.mod_lt _ (by omega)⟩) s_out ⟨off - 1, by omega⟩
      else 0
    else 0
  refine ⟨col, ?_⟩
  intro i j hij hedge
  rw [projVec_at t q N adj hij] at hedge
  dsimp only [edgeClass] at hedge
  by_cases hpal : i.val < j.val ∧ q * t ≤ i.val ∧ j.val < q * t + 3
  ·
    have hi1 : ¬ i.val < q * t := by omega
    have hj1 : ¬ j.val < q * t := by omega
    have hi2 : i.val < q * t + 3 := by omega
    have hj2 : j.val < q * t + 3 := by omega
    simp only [col, dif_neg hi1, dif_neg hj1, dif_pos hi2, dif_pos hj2]
    intro heq; have := congrArg Fin.val heq; simp at this; omega
  · rw [if_neg hpal] at hedge
    by_cases hblk : i.val < j.val ∧ q * t + 3 ≤ j.val ∧
        j.val < q * t + 3 + (q * (q - 1) / 2) * t * 16 ∧ 1 ≤ t
    swap
    · rw [dif_neg hblk] at hedge; cases hedge
    rw [dif_pos hblk] at hedge
    set idx := (j.val - (q * t + 3)) / 16
    set e := idx / t
    set r := idx % t
    by_cases he : e < q * (q - 1) / 2
    swap
    · rw [dif_neg he] at hedge; cases hedge
    rw [dif_pos he] at hedge
    set pr := pIdxDecode he
    set u := pr.1
    set v := pr.2
    have huv_spec := pIdxDecode_spec he
    have huv : u.val < v.val := huv_spec.1
    by_cases hmatch : (r + 1 < t ∧ i.val = palNode q t 2 ∧ j.val = blkBase q t e r) ∨
        stepEdges.any (fun p =>
          let a := stepVertex q t u.val v.val e r p.1
          let b := stepVertex q t u.val v.val e r p.2
          decide ((a = i.val ∧ b = j.val) ∨ (a = j.val ∧ b = i.val))) = true
    swap
    · rw [if_neg hmatch] at hedge; cases hedge
    rw [if_pos hmatch] at hedge
    dsimp only at hedge
    have hcu_ne_cv : c u ≠ c v := hc u v huv hedge
    have hdiff : ∃ r' : Fin t, c u r' ≠ c v r' := by
      by_contra hall; apply hcu_ne_cv; funext r'; by_contra hne; exact hall ⟨r', hne⟩
    set r0 := r0Of e he
    have hr0_spec : ∃ hr : r0 < t, c u ⟨r0, hr⟩ ≠ c v ⟨r0, hr⟩ := by
      have hexN : ∃ r' : ℕ, ∃ hr : r' < t, c u ⟨r', hr⟩ ≠ c v ⟨r', hr⟩ := by
        rcases hdiff with ⟨r', hr'⟩; exact ⟨r'.val, r'.isLt, hr'⟩
      have hr0_eq : r0 = Nat.find hexN := by
        dsimp only [r0, r0Of, u, v, pr]
        rw [dif_pos hdiff]
      rw [hr0_eq]
      exact Nat.find_spec hexN
    rcases hr0_spec with ⟨hr0_lt, hr0_ne⟩
    have hr_lt : r < t := Nat.mod_lt _ (by omega)
    rcases hmatch with ⟨hr1, hi_pal, hj_blk⟩ | hany
    ·
      have hi_val : col i = 2 := by
        simp only [col, hi_pal, palNode, dif_neg (by omega : ¬ q * t + 2 < q * t),
          dif_pos (by omega : q * t + 2 < q * t + 3)]
        exact Fin.ext (by show q * t + 2 - q * t = 2; omega)
      have hj_val : col j = (if r < r0 then 0 else 1) := by
        have h1 : ¬ j.val < q * t := by rw [hj_blk]; unfold blkBase; omega
        have h2 : ¬ j.val < q * t + 3 := by rw [hj_blk]; unfold blkBase; omega
        have h3 : j.val < q * t + 3 + q * (q - 1) / 2 * t * 16 := hblk.2.2.1
        have hdiv : (j.val - (q * t + 3)) / 16 = e * t + r := by rw [hj_blk]; unfold blkBase; omega
        have hmod : (j.val - (q * t + 3)) % 16 = 0 := by rw [hj_blk]; unfold blkBase; omega
        have he' : (e * t + r) / t = e := by
          rw [mul_comm e t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt hr_lt, Nat.add_zero]
        have hr' : (e * t + r) % t = r := by rw [mul_comm e t, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
        simp only [col, dif_neg h1, dif_neg h2, dif_pos h3, hdiv, hmod, he', hr', dif_pos he, ↓reduceIte]
        rfl
      rw [hi_val, hj_val]; split_ifs <;> decide
    ·
      rw [List.any_eq_true] at hany
      rcases hany with ⟨p, hp, hpmatch⟩
      simp only [decide_eq_true_eq] at hpmatch
      let s_in : Fin 3 := if r ≤ r0 then 0 else 1
      let s_out : Fin 3 := if r < r0 then 0 else 1
      let ca := c u ⟨r, hr_lt⟩
      let cb := c v ⟨r, hr_lt⟩
      have hcond_step : (s_in = 0 ∧ s_out = 0) ∨ (s_in = 1 ∧ s_out = 1) ∨
          (s_in = 0 ∧ s_out = 1 ∧ ca ≠ cb) := by
        by_cases hlt : r < r0
        · left; simp [s_in, s_out, hlt, le_of_lt hlt]
        · by_cases heq : r = r0
          · right; right
            refine ⟨by simp [s_in, heq], by simp [s_out, heq], ?_⟩
            have hfin : (⟨r, hr_lt⟩ : Fin t) = ⟨r0, hr0_lt⟩ := Fin.ext heq
            dsimp only [ca, cb]; rw [hfin]; exact hr0_ne
          · right; left; simp [s_in, s_out, show ¬ r ≤ r0 by omega, hlt]
      have hval_ok := List.all_eq_true.mp (stepWitness_ok s_in ca cb s_out hcond_step) p hp
      simp only [decide_eq_true_eq] at hval_ok

      have hcol_sv : ∀ (m : Fin 22) (x : Fin N), x.val = stepVertex q t u.val v.val e r m →
          col x = stepEval s_in ca cb s_out (stepWitness s_in ca cb s_out) m := by
        intro m x hx
        have hblk_lt_N : ∀ r' < t, ∀ off < 16,
            blkBase q t e r' + off < q * t + 3 + q * (q - 1) / 2 * t * 16 := by
          intro r' hr' off hoff
          unfold blkBase
          have : (e * t + r' + 1) ≤ q * (q - 1) / 2 * t := by
            have : (e + 1) * t ≤ q * (q - 1) / 2 * t := Nat.mul_le_mul_right t (by omega)
            nlinarith
          omega
        match m with
        | ⟨0, _⟩ =>
          simp only [stepVertex, palNode] at hx
          simp only [col, stepEval, hx, dif_neg (by omega : ¬ q * t + 0 < q * t),
            dif_pos (by omega : q * t + 0 < q * t + 3)]
          exact Fin.ext (by show q * t + 0 - q * t = 0; omega)
        | ⟨1, _⟩ =>
          simp only [stepVertex, palNode] at hx
          simp only [col, stepEval, hx, dif_neg (by omega : ¬ q * t + 1 < q * t),
            dif_pos (by omega : q * t + 1 < q * t + 3)]
          exact Fin.ext (by show q * t + 1 - q * t = 1; omega)
        | ⟨2, _⟩ =>
          simp only [stepVertex, palNode] at hx
          simp only [col, stepEval, hx, dif_neg (by omega : ¬ q * t + 2 < q * t),
            dif_pos (by omega : q * t + 2 < q * t + 3)]
          exact Fin.ext (by show q * t + 2 - q * t = 2; omega)
        | ⟨3, _⟩ =>
          simp only [stepVertex, sNode] at hx
          by_cases hr0' : r = 0
          · simp only [hr0', ↓reduceIte, palNode] at hx
            simp only [col, stepEval, hx, dif_neg (by omega : ¬ q * t + 0 < q * t),
              dif_pos (by omega : q * t + 0 < q * t + 3), s_in, hr0', Nat.zero_le, ↓reduceIte]
            exact Fin.ext (by show q * t + 0 - q * t = 0; omega)
          · have hrt' : r ≠ t := by omega
            simp only [hr0', hrt', ↓reduceIte] at hx
            have h3 := hblk_lt_N (r - 1) (by omega) 0 (by omega)
            have hx3 : x.val < q * t + 3 + q * (q - 1) / 2 * t * 16 := by rw [hx]; omega
            have h1 : ¬ x.val < q * t := by rw [hx]; unfold blkBase; omega
            have h2 : ¬ x.val < q * t + 3 := by rw [hx]; unfold blkBase; omega
            have hdiv : (x.val - (q * t + 3)) / 16 = e * t + (r - 1) := by rw [hx]; unfold blkBase; omega
            have hmod : (x.val - (q * t + 3)) % 16 = 0 := by rw [hx]; unfold blkBase; omega
            have he' : (e * t + (r - 1)) / t = e := by
              rw [mul_comm e t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt (by omega), Nat.add_zero]
            have hr' : (e * t + (r - 1)) % t = r - 1 := by
              rw [mul_comm e t, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            simp only [col, stepEval, dif_neg h1, dif_neg h2, dif_pos hx3,
              hdiv, hmod, he', hr', dif_pos he, ↓reduceIte]
            change (if r - 1 < r0 then (0 : Fin 3) else 1) = (if r ≤ r0 then 0 else 1)
            have hiff : r - 1 < r0 ↔ r ≤ r0 := by omega
            simp only [hiff]
        | ⟨4, _⟩ =>
          simp only [stepVertex, vNode] at hx
          have hlt_qt : u.val * t + r < q * t := by nlinarith [u.isLt]
          have hdiv : (u.val * t + r) / t = u.val := by
            rw [mul_comm u.val t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt hr_lt, Nat.add_zero]
          have hmod : (u.val * t + r) % t = r := by rw [mul_comm u.val t, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
          simp only [col, stepEval, hx, dif_pos hlt_qt, hdiv, hmod, Fin.eta]; rfl
        | ⟨5, _⟩ =>
          simp only [stepVertex, vNode] at hx
          have hlt_qt : v.val * t + r < q * t := by nlinarith [v.isLt]
          have hdiv : (v.val * t + r) / t = v.val := by
            rw [mul_comm v.val t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt hr_lt, Nat.add_zero]
          have hmod : (v.val * t + r) % t = r := by rw [mul_comm v.val t, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
          simp only [col, stepEval, hx, dif_pos hlt_qt, hdiv, hmod, Fin.eta]; rfl
        | ⟨6, _⟩ =>
          simp only [stepVertex, sNode] at hx
          have hr1_ne0 : r + 1 ≠ 0 := by omega
          by_cases hrt' : r + 1 = t
          · rw [if_neg hr1_ne0, if_pos hrt'] at hx
            dsimp only [palNode] at hx
            have hnotlt : ¬ r < r0 := by omega
            simp only [col, stepEval, hx, dif_neg (by omega : ¬ q * t + 1 < q * t),
              dif_pos (by omega : q * t + 1 < q * t + 3), s_out, hnotlt, ↓reduceIte]
            exact Fin.ext (by show q * t + 1 - q * t = 1; omega)
          · simp only [hr1_ne0, hrt', ↓reduceIte, Nat.add_sub_cancel] at hx
            have h3 := hblk_lt_N r hr_lt 0 (by omega)
            have hx3 : x.val < q * t + 3 + q * (q - 1) / 2 * t * 16 := by rw [hx]; omega
            have h1 : ¬ x.val < q * t := by rw [hx]; unfold blkBase; omega
            have h2 : ¬ x.val < q * t + 3 := by rw [hx]; unfold blkBase; omega
            have hdiv : (x.val - (q * t + 3)) / 16 = e * t + r := by rw [hx]; unfold blkBase; omega
            have hmod : (x.val - (q * t + 3)) % 16 = 0 := by rw [hx]; unfold blkBase; omega
            have he' : (e * t + r) / t = e := by
              rw [mul_comm e t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt hr_lt, Nat.add_zero]
            have hr' : (e * t + r) % t = r := by rw [mul_comm e t, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
            simp only [col, stepEval, dif_neg h1, dif_neg h2, dif_pos hx3,
              hdiv, hmod, he', hr', dif_pos he, ↓reduceIte]; rfl
        | ⟨k + 7, hk⟩ =>
          simp only [stepVertex, intNode] at hx
          have hk15 : k < 15 := by omega
          have h3 := hblk_lt_N r hr_lt (1 + k) (by omega)
          have hx3 : x.val < q * t + 3 + q * (q - 1) / 2 * t * 16 := by rw [hx]; omega
          have h1 : ¬ x.val < q * t := by rw [hx]; unfold blkBase; omega
          have h2 : ¬ x.val < q * t + 3 := by rw [hx]; unfold blkBase; omega
          have hdiv : (x.val - (q * t + 3)) / 16 = e * t + r := by rw [hx]; unfold blkBase; omega
          have hmod : (x.val - (q * t + 3)) % 16 = 1 + k := by rw [hx]; unfold blkBase; omega
          have hmod_ne : (1 + k : ℕ) ≠ 0 := by omega
          have hsub1 : (1 + k) - 1 = k := by omega
          have he' : (e * t + r) / t = e := by
            rw [mul_comm e t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt hr_lt, Nat.add_zero]
          have hr' : (e * t + r) % t = r := by rw [mul_comm e t, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
          simp only [col, stepEval, dif_neg h1, dif_neg h2, dif_pos hx3,
            hdiv, hmod, hmod_ne, hsub1, he', hr', dif_pos he, ↓reduceIte]
          rfl
      rcases hpmatch with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [hcol_sv p.1 i ha.symm, hcol_sv p.2 j hb.symm]; exact hval_ok
      · rw [hcol_sv p.2 i hb.symm, hcol_sv p.1 j ha.symm]; exact Ne.symm hval_ok

private lemma sunflower_uniform {α : Type*} [DecidableEq α] (p : ℕ) (hp : 2 ≤ p) :
    ∀ (l : ℕ) (F : Finset (Finset α)),
      (∀ S ∈ F, S.card = l) →
      l.factorial * (p - 1) ^ l < F.card →
      ∃ G ⊆ F, G.card = p ∧ ∃ K : Finset α, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
  intro l
  induction l with
  | zero =>
      intro F hcard hF
      have hsub : F ⊆ {∅} := by
        intro S hS; exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (hcard S hS))
      have hle : F.card ≤ 1 := by simpa using Finset.card_le_card hsub
      simp at hF; omega
  | succ l ih =>
      intro F hcard hF
      let Disj := F.powerset.filter (fun D => ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B)
      have hDisj_ne : Disj.Nonempty := ⟨∅, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
      rcases Finset.exists_max_image Disj Finset.card hDisj_ne with ⟨D, hD_mem, hD_max⟩
      rcases Finset.mem_filter.mp hD_mem with ⟨hD_sub, hD_disj⟩
      rw [Finset.mem_powerset] at hD_sub
      by_cases hDp : p ≤ D.card
      · rcases Finset.exists_subset_card_eq hDp with ⟨G, hGD, hGcard⟩
        refine ⟨G, hGD.trans hD_sub, hGcard, ∅, ?_⟩
        intro A hA B hB hne
        exact Finset.disjoint_iff_inter_eq_empty.mp (hD_disj A (hGD hA) B (hGD hB) hne)
      · let U := D.biUnion id
        have hU_card : U.card ≤ (p - 1) * (l + 1) := by
          calc U.card ≤ ∑ S ∈ D, S.card := Finset.card_biUnion_le
            _ = ∑ _S ∈ D, (l + 1) := Finset.sum_congr rfl (fun S hS => hcard S (hD_sub hS))
            _ = D.card * (l + 1) := by simp
            _ ≤ (p - 1) * (l + 1) := Nat.mul_le_mul_right _ (by omega)
        have hhit : ∀ S ∈ F, ∃ x ∈ U, x ∈ S := by
          intro S hS
          by_contra hno
          have hdisj_S : ∀ A ∈ D, Disjoint S A := by
            intro A hA
            rw [Finset.disjoint_left]
            intro x hxS hxA
            exact hno ⟨x, Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩, hxS⟩
          have hS_not_D : S ∉ D := by
            intro hSD
            have hne : S.Nonempty := Finset.card_pos.mp (by rw [hcard S hS]; omega)
            rcases hne with ⟨x, hx⟩
            exact hno ⟨x, Finset.mem_biUnion.mpr ⟨S, hSD, hx⟩, hx⟩
          have hins : insert S D ∈ Disj := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hS hD_sub), ?_⟩
            intro A hA B hB hne
            rcases Finset.mem_insert.mp hA with rfl | hAD <;>
              rcases Finset.mem_insert.mp hB with rfl | hBD
            · exact absurd rfl hne
            · exact hdisj_S B hBD
            · exact (hdisj_S A hAD).symm
            · exact hD_disj A hAD B hBD hne
          have hle := hD_max (insert S D) hins
          rw [Finset.card_insert_of_notMem hS_not_D] at hle; omega
        have hsum_ge : F.card ≤ ∑ x ∈ U, (F.filter (fun S => x ∈ S)).card := by
          calc F.card = (U.biUnion (fun x => F.filter (fun S => x ∈ S))).card := by
                congr 1; ext S; simp only [Finset.mem_biUnion, Finset.mem_filter]
                exact ⟨fun hS => let ⟨x, hxU, hxS⟩ := hhit S hS; ⟨x, hxU, hS, hxS⟩,
                  fun ⟨_, _, hS, _⟩ => hS⟩
            _ ≤ ∑ x ∈ U, (F.filter (fun S => x ∈ S)).card := Finset.card_biUnion_le
        have hex_x : ∃ x ∈ U, l.factorial * (p - 1) ^ l < (F.filter (fun S => x ∈ S)).card := by
          by_contra hall
          have hle_all : ∀ x ∈ U, (F.filter (fun S => x ∈ S)).card ≤ l.factorial * (p - 1) ^ l := by
            intro x hx; by_contra hgt; exact hall ⟨x, hx, by omega⟩
          have hle_sum : ∑ x ∈ U, (F.filter (fun S => x ∈ S)).card ≤
              U.card * (l.factorial * (p - 1) ^ l) :=
            (Finset.sum_le_sum hle_all).trans (by simp)
          have hprod : U.card * (l.factorial * (p - 1) ^ l) ≤ (l + 1).factorial * (p - 1) ^ (l + 1) := by
            calc U.card * (l.factorial * (p - 1) ^ l)
                ≤ (p - 1) * (l + 1) * (l.factorial * (p - 1) ^ l) :=
                  Nat.mul_le_mul_right _ hU_card
              _ = ((l + 1) * l.factorial) * ((p - 1) ^ l * (p - 1)) := by ring
              _ = (l + 1).factorial * (p - 1) ^ (l + 1) := by
                  rw [Nat.factorial_succ, pow_succ]
          omega
        rcases hex_x with ⟨x, _, hx_card⟩
        let Fx := F.filter (fun S => x ∈ S)
        let F' := Fx.image (fun S => S.erase x)
        have hinj : Set.InjOn (fun S : Finset α => S.erase x) (Fx : Set _) := by
          intro A hA B hB heq
          have hxA : x ∈ A := (Finset.mem_filter.mp hA).2
          have hxB : x ∈ B := (Finset.mem_filter.mp hB).2
          dsimp only at heq
          rw [← Finset.insert_erase hxA, ← Finset.insert_erase hxB, heq]
        have hF'_card : l.factorial * (p - 1) ^ l < F'.card := by
          rw [Finset.card_image_of_injOn hinj]; exact hx_card
        have hF'_unif : ∀ S' ∈ F', S'.card = l := by
          intro S' hS'
          rcases Finset.mem_image.mp hS' with ⟨S, hS, rfl⟩
          rcases Finset.mem_filter.mp hS with ⟨hSF, hxS⟩
          rw [Finset.card_erase_of_mem hxS, hcard S hSF]; omega
        rcases ih F' hF'_unif hF'_card with ⟨G', hG'sub, hG'card, K', hK'⟩
        let G := G'.image (insert x)
        have hx_not_G' : ∀ A ∈ G', x ∉ A := by
          intro A hA
          rcases Finset.mem_image.mp (hG'sub hA) with ⟨S, _, rfl⟩
          exact Finset.notMem_erase x S
        have hinj2 : Set.InjOn (insert x) (G' : Set (Finset α)) := by
          intro A hA B hB heq
          have h1 := congrArg (fun s => s.erase x) heq
          simpa [Finset.erase_insert (hx_not_G' A hA), Finset.erase_insert (hx_not_G' B hB)] using h1
        refine ⟨G, ?_, ?_, insert x K', ?_⟩
        · intro S hS
          rcases Finset.mem_image.mp hS with ⟨A, hA, rfl⟩
          rcases Finset.mem_image.mp (hG'sub hA) with ⟨S0, hS0, rfl⟩
          rcases Finset.mem_filter.mp hS0 with ⟨hS0F, hxS0⟩
          rwa [Finset.insert_erase hxS0]
        · rw [Finset.card_image_of_injOn hinj2, hG'card]
        · intro A hA B hB hne
          rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
          rcases Finset.mem_image.mp hB with ⟨B', hB', rfl⟩
          have hne' : A' ≠ B' := fun h => hne (by rw [h])
          ext z
          simp only [Finset.mem_inter, Finset.mem_insert]
          have hmem : z ∈ A' ∩ B' ↔ z ∈ K' := by rw [hK' A' hA' B' hB' hne']
          simp only [Finset.mem_inter] at hmem
          tauto

private lemma sunflower_le {α : Type*} [DecidableEq α] (p l : ℕ) (hp : 2 ≤ p)
    (F : Finset (Finset α)) (hle : ∀ S ∈ F, S.card ≤ l)
    (hcard : l.factorial * (p - 1) ^ l < F.card) :
    ∃ G ⊆ F, G.card = p ∧ ∃ K : Finset α, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
  let pad : Finset α → Finset (α ⊕ (Finset α × Fin l)) := fun S =>
    S.image Sum.inl ∪ (Finset.univ.filter (fun j : Fin l => j.val < l - S.card)).image
      (fun j => Sum.inr (S, j))
  have hpad_inj : Function.Injective pad := by
    intro A B heq
    ext x
    have hx := Finset.ext_iff.mp heq (Sum.inl x)
    simp only [pad, Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false, exists_false,
      or_false, Sum.inl.injEq, exists_eq_right] at hx
    exact hx
  have hpad_card : ∀ S ∈ F, (pad S).card = l := by
    intro S hS
    have hdisj : Disjoint (S.image Sum.inl)
        ((Finset.univ.filter (fun j : Fin l => j.val < l - S.card)).image (fun j => Sum.inr (S, j))) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨_, _, h⟩
      cases h
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]
    have hflt : (Finset.univ.filter (fun j : Fin l => j.val < l - S.card)).card = l - S.card := by
      have hbij : (Finset.univ.filter (fun j : Fin l => j.val < l - S.card)).card =
          (Finset.range (l - S.card)).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro a _ b _ h; exact Fin.ext h
        · intro k hk
          have hklt : k < l - S.card := Finset.mem_range.mp hk
          exact ⟨⟨k, by have := hle S hS; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    rw [hflt]; have := hle S hS; omega
  let Fpad := F.image pad
  have hFpad_card : l.factorial * (p - 1) ^ l < Fpad.card := by
    rw [Finset.card_image_of_injective _ hpad_inj]; exact hcard
  have hFpad_unif : ∀ T ∈ Fpad, T.card = l := by
    intro T hT; rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩; exact hpad_card S hS
  rcases sunflower_uniform p hp l Fpad hFpad_unif hFpad_card with ⟨Gpad, hGpad_sub, hGpad_card, Kpad, hKpad⟩
  let G := F.filter (fun S => pad S ∈ Gpad)
  have hG_img : G.image pad = Gpad := by
    ext T; simp only [G, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨S, ⟨_, hSG⟩, rfl⟩; exact hSG
    · intro hT
      rcases Finset.mem_image.mp (hGpad_sub hT) with ⟨S, hSF, rfl⟩
      exact ⟨S, ⟨hSF, hT⟩, rfl⟩
  have hG_card : G.card = p := by
    rw [← Finset.card_image_of_injective G hpad_inj, hG_img, hGpad_card]

  let K : Finset α := Kpad.biUnion (fun z => match z with | Sum.inl x => {x} | Sum.inr _ => ∅)
  refine ⟨G, Finset.filter_subset _ _, hG_card, K, ?_⟩
  intro A hA B hB hne
  have hAB : pad A ∩ pad B = Kpad := hKpad (pad A) (Finset.mem_filter.mp hA).2
    (pad B) (Finset.mem_filter.mp hB).2 (fun h => hne (hpad_inj h))
  ext x
  simp only [Finset.mem_inter, K, Finset.mem_biUnion]
  constructor
  · rintro ⟨hxA, hxB⟩
    have hmem : Sum.inl x ∈ pad A ∩ pad B := Finset.mem_inter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxA),
       Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxB)⟩
    rw [hAB] at hmem
    exact ⟨Sum.inl x, hmem, Finset.mem_singleton_self x⟩
  · rintro ⟨z, hzK, hxz⟩
    cases z with
    | inr y => simp at hxz
    | inl y =>
        simp only [Finset.mem_singleton] at hxz; subst hxz
        rw [← hAB] at hzK
        rcases Finset.mem_inter.mp hzK with ⟨hzA, hzB⟩
        simp only [pad, Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false, exists_false,
          or_false, Sum.inl.injEq, exists_eq_right] at hzA hzB
        exact ⟨hzA, hzB⟩

private lemma card_cliques_containing {q k : ℕ} (S : Finset (Fin q)) :
    ((Finset.univ.powersetCard k : Finset (Finset (Fin q))).filter (fun K => S ⊆ K)).card =
      if S.card ≤ k then (q - S.card).choose (k - S.card) else 0 := by
  by_cases hle : S.card ≤ k
  · rw [if_pos hle]
    let comp := (Finset.univ : Finset (Fin q)) \ S
    have hcomp_card : comp.card = q - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have hbij : ((Finset.univ.powersetCard k : Finset (Finset (Fin q))).filter (fun K => S ⊆ K)).card =
        (comp.powersetCard (k - S.card)).card := by
      refine Finset.card_bij (fun K _ => K \ S) ?_ ?_ ?_
      · intro K hK
        rcases Finset.mem_filter.mp hK with ⟨hKp, hSK⟩
        have hKc : K.card = k := (Finset.mem_powersetCard.mp hKp).2
        refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ K) le_rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hSK, hKc]
      · intro K1 hK1 K2 hK2 heq
        have h1 : S ⊆ K1 := (Finset.mem_filter.mp hK1).2
        have h2 : S ⊆ K2 := (Finset.mem_filter.mp hK2).2
        rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
      · intro T hT
        rcases Finset.mem_powersetCard.mp hT with ⟨hTcomp, hTcard⟩
        have hdisj : Disjoint T S := Finset.disjoint_of_subset_left hTcomp Finset.sdiff_disjoint
        refine ⟨T ∪ S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
        rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega
    rw [hbij, Finset.card_powersetCard, hcomp_card]
  · rw [if_neg hle, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro K hK hSK
    have hKc : K.card = k := (Finset.mem_powersetCard.mp hK).2
    have := Finset.card_le_card hSK; omega

private lemma choose_sub_antitone {q k s1 s2 : ℕ} (hkq : k ≤ q) (hs1 : s1 ≤ s2) (hs2 : s2 ≤ k) :
    (q - s2).choose (k - s2) ≤ (q - s1).choose (k - s1) := by
  have hstep : ∀ s : ℕ, s + 1 ≤ k → (q - (s + 1)).choose (k - (s + 1)) ≤ (q - s).choose (k - s) := by
    intro s hs
    have hqeq : q - s = (q - (s + 1)) + 1 := by omega
    have hkeq : k - s = (k - (s + 1)) + 1 := by omega
    rw [hqeq, hkeq, Nat.choose_succ_succ]
    omega
  induction s2 with
  | zero =>
      have : s1 = 0 := by omega
      subst this; exact le_rfl
  | succ s2 ih =>
      by_cases h : s1 = s2 + 1
      · subst h; exact le_rfl
      · exact (hstep s2 hs2).trans (ih (by omega) (by omega))

private lemma card_cliques_containing_le {q k l : ℕ} (hkq : k ≤ q) (hlk : l + 1 ≤ k)
    (S : Finset (Fin q)) (hS : l + 1 ≤ S.card) :
    ((Finset.univ.powersetCard k : Finset (Finset (Fin q))).filter (fun K => S ⊆ K)).card ≤
      (q - (l + 1)).choose (k - (l + 1)) := by
  rw [card_cliques_containing]
  split_ifs with hSk
  · exact choose_sub_antitone hkq hS hSk
  · exact Nat.zero_le _

private def isProper {q m : ℕ} (c : Fin q → Fin m) (S : Finset (Fin q)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c u ≠ c v

private instance {q m : ℕ} (c : Fin q → Fin m) (S : Finset (Fin q)) :
    Decidable (isProper c S) := by
  unfold isProper; infer_instance

private lemma card_bad_petal {q m : ℕ} (hm : 1 ≤ m) (K P : Finset (Fin q)) (hdisj : Disjoint K P)
    (cOut : Fin q → Fin m) (hK : isProper cOut K) :
    ((Finset.univ.filter (fun cP : {x : Fin q // x ∈ P} → Fin m =>
        ¬ isProper (fun x => if h : x ∈ P then cP ⟨x, h⟩ else cOut x) (K ∪ P))).card) * m ≤
      (K ∪ P).card.choose 2 * m ^ P.card := by
  classical
  let extC : ({x : Fin q // x ∈ P} → Fin m) → Fin q → Fin m :=
    fun cP x => if h : x ∈ P then cP ⟨x, h⟩ else cOut x
  let Pairs := (K ∪ P).powersetCard 2
  let badFor : Finset (Fin q) → Finset ({x : Fin q // x ∈ P} → Fin m) := fun e =>
    Finset.univ.filter (fun cP => ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ extC cP u = extC cP v)
  have hsub : Finset.univ.filter (fun cP => ¬ isProper (extC cP) (K ∪ P)) ⊆
      Pairs.biUnion badFor := by
    intro cP hcP
    have hnot : ¬ isProper (extC cP) (K ∪ P) := (Finset.mem_filter.mp hcP).2
    unfold isProper at hnot
    push_neg at hnot
    rcases hnot with ⟨u, hu, v, hv, huv, heq⟩
    refine Finset.mem_biUnion.mpr ⟨{u, v}, Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv), Finset.card_pair huv⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, by simp, v, by simp, huv, heq⟩
  have hpair_bound : ∀ e ∈ Pairs, (badFor e).card * m ≤ m ^ P.card := by
    intro e he
    rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2 with ⟨u, v, huv, rfl⟩
    have he_sub : ({u, v} : Finset (Fin q)) ⊆ K ∪ P := (Finset.mem_powersetCard.mp he).1
    have hu_mem : u ∈ K ∪ P := he_sub (by simp)
    have hv_mem : v ∈ K ∪ P := he_sub (by simp)
    by_cases hP_hit : u ∈ P ∨ v ∈ P
    ·
      have hex : ∃ w1 w2 : Fin q, ({w1, w2} : Finset (Fin q)) = {u, v} ∧ w1 ∈ P ∧ w1 ≠ w2 := by
        rcases hP_hit with huP | hvP
        · exact ⟨u, v, rfl, huP, huv⟩
        · exact ⟨v, u, Finset.pair_comm v u, hvP, huv.symm⟩
      rcases hex with ⟨w1, w2, hpair_eq, hw1P, hwne⟩

      let w1sub : {x : Fin q // x ∈ P} := ⟨w1, hw1P⟩
      let rest := (Finset.univ : Finset {x : Fin q // x ∈ P}).erase w1sub
      let proj : ({x : Fin q // x ∈ P} → Fin m) → ({z : {x : Fin q // x ∈ P} // z ∈ rest} → Fin m) :=
        fun cP z => cP z.val
      have hinj : Set.InjOn proj (badFor {u, v} : Set _) := by
        intro c1 hc1 c2 hc2 hproj
        have heq1 : extC c1 w1 = extC c1 w2 := by
          rcases (Finset.mem_filter.mp hc1).2 with ⟨a, ha, b, hb, hab, heqab⟩
          rw [← hpair_eq] at ha hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact heqab
          · exact heqab.symm
          · exact absurd rfl hab
        have heq2 : extC c2 w1 = extC c2 w2 := by
          rcases (Finset.mem_filter.mp hc2).2 with ⟨a, ha, b, hb, hab, heqab⟩
          rw [← hpair_eq] at ha hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact heqab
          · exact heqab.symm
          · exact absurd rfl hab
        funext z
        by_cases hz : z = w1sub
        · subst hz
          have h1 : c1 w1sub = extC c1 w2 := by simpa [extC, hw1P] using heq1
          have h2 : c2 w1sub = extC c2 w2 := by simpa [extC, hw1P] using heq2
          rw [h1, h2]
          by_cases hw2P : w2 ∈ P
          · have hw2_rest : (⟨w2, hw2P⟩ : {x : Fin q // x ∈ P}) ∈ rest :=
              Finset.mem_erase.mpr ⟨fun h => hwne (congrArg Subtype.val h).symm, Finset.mem_univ _⟩
            have hp := congrFun hproj ⟨⟨w2, hw2P⟩, hw2_rest⟩
            simpa [extC, hw2P, proj] using hp
          · simp [extC, hw2P]
        · have hz_rest : z ∈ rest := Finset.mem_erase.mpr ⟨hz, Finset.mem_univ _⟩
          exact congrFun hproj ⟨z, hz_rest⟩
      have hcard_le : (badFor {u, v}).card ≤ Fintype.card ({z : {x : Fin q // x ∈ P} // z ∈ rest} → Fin m) := by
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_univ _).trans (by simp)
      have hrest_card : rest.card + 1 = P.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe]
        have hpos : 0 < P.card := Finset.card_pos.mpr ⟨w1, hw1P⟩
        omega
      calc (badFor {u, v}).card * m
          ≤ Fintype.card ({z : {x : Fin q // x ∈ P} // z ∈ rest} → Fin m) * m :=
            Nat.mul_le_mul_right m hcard_le
        _ = m ^ rest.card * m := by
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        _ = m ^ (rest.card + 1) := by rw [pow_succ]
        _ = m ^ P.card := by rw [hrest_card]
    ·
      push_neg at hP_hit
      have huK : u ∈ K := by rcases Finset.mem_union.mp hu_mem with h | h; exact h; exact absurd h hP_hit.1
      have hvK : v ∈ K := by rcases Finset.mem_union.mp hv_mem with h | h; exact h; exact absurd h hP_hit.2
      have hemp : badFor {u, v} = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro cP _ hbad
        rcases hbad with ⟨a, ha, b, hb, hab, heqab⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab rfl
        · simp only [extC, dif_neg hP_hit.1, dif_neg hP_hit.2] at heqab
          exact hK a huK b hvK hab heqab
        · simp only [extC, dif_neg hP_hit.1, dif_neg hP_hit.2] at heqab
          exact hK a hvK b huK hab heqab
        · exact hab rfl
      rw [hemp]; simp
  calc (Finset.univ.filter (fun cP => ¬ isProper (extC cP) (K ∪ P))).card * m
      ≤ (Pairs.biUnion badFor).card * m := Nat.mul_le_mul_right m (Finset.card_le_card hsub)
    _ ≤ (∑ e ∈ Pairs, (badFor e).card) * m := Nat.mul_le_mul_right m Finset.card_biUnion_le
    _ = ∑ e ∈ Pairs, (badFor e).card * m := Finset.sum_mul _ _ _
    _ ≤ ∑ _e ∈ Pairs, m ^ P.card := Finset.sum_le_sum hpair_bound
    _ = Pairs.card * m ^ P.card := by simp
    _ = (K ∪ P).card.choose 2 * m ^ P.card := by rw [Finset.card_powersetCard]

private lemma card_sunflower_bad {q m l p : ℕ} (hm : 1 ≤ m) (hp : 2 ≤ p)
    (G : Finset (Finset (Fin q))) (hGcard : G.card = p) (hle : ∀ S ∈ G, S.card ≤ l)
    (K : Finset (Fin q)) (hcore : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K) :
    (Finset.univ.filter (fun c : Fin q → Fin m => isProper c K ∧ ∀ S ∈ G, ¬ isProper c S)).card * m ^ p ≤
      (l.choose 2) ^ p * m ^ q := by
  classical
  haveI : NeZero m := ⟨by omega⟩

  have hK_sub : ∀ S ∈ G, K ⊆ S := by
    intro S hS
    have hne : (G.erase S).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hS, hGcard]; omega)
    rcases hne with ⟨S', hS'⟩
    rcases Finset.mem_erase.mp hS' with ⟨hne', hS'G⟩
    rw [← hcore S hS S' hS'G hne'.symm]
    exact Finset.inter_subset_left

  let pet : Finset (Fin q) → Finset (Fin q) := fun S => S \ K
  have hpet_disj : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint (pet A) (pet B) := by
    intro A hA B hB hne
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_sdiff.mp hxA with ⟨h1, hnotK⟩
    rcases Finset.mem_sdiff.mp hxB with ⟨h2, _⟩
    have : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨h1, h2⟩
    rw [hcore A hA B hB hne] at this
    exact hnotK this
  let U : Finset (Fin q) := G.biUnion pet
  let Out : Finset (Fin q) := Finset.univ \ U
  have hK_sub_Out : K ⊆ Out := by
    intro x hxK
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
    intro hxU
    rcases Finset.mem_biUnion.mp hxU with ⟨S, _, hxS⟩
    exact (Finset.mem_sdiff.mp hxS).2 hxK

  let decomp : (Fin q → Fin m) →
      ({x : Fin q // x ∈ Out} → Fin m) × (∀ S : {S // S ∈ G}, {x : Fin q // x ∈ pet S.val} → Fin m) :=
    fun c => (fun x => c x.val, fun S x => c x.val)
  have hdecomp_inj : Function.Injective decomp := by
    intro c1 c2 heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    funext x
    by_cases hx : x ∈ U
    · rcases Finset.mem_biUnion.mp hx with ⟨S, hSG, hxS⟩
      have hS := congrFun h2 ⟨S, hSG⟩
      exact congrFun hS ⟨x, hxS⟩
    · have hxO : x ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      exact congrFun h1 ⟨x, hxO⟩
  let Bad := Finset.univ.filter (fun c : Fin q → Fin m => isProper c K ∧ ∀ S ∈ G, ¬ isProper c S)
  let extOut : ({x : Fin q // x ∈ Out} → Fin m) → Fin q → Fin m :=
    fun cO x => if h : x ∈ Out then cO ⟨x, h⟩ else 0
  let GoodOut := Finset.univ.filter (fun cO : {x : Fin q // x ∈ Out} → Fin m => isProper (extOut cO) K)
  let BadPet : ({x : Fin q // x ∈ Out} → Fin m) → (S : {S // S ∈ G}) →
      Finset ({x : Fin q // x ∈ pet S.val} → Fin m) := fun cO S =>
    Finset.univ.filter (fun cP =>
      ¬ isProper (fun x => if h : x ∈ pet S.val then cP ⟨x, h⟩ else extOut cO x) (K ∪ pet S.val))
  have hsub_sigma : Bad.image decomp ⊆
      GoodOut.biUnion (fun cO =>
        (Fintype.piFinset (fun S : {S // S ∈ G} => BadPet cO S)).image (fun f => (cO, f))) := by
    intro pr hpr
    rcases Finset.mem_image.mp hpr with ⟨c, hcB, rfl⟩
    rcases (Finset.mem_filter.mp hcB).2 with ⟨hcK, hcS⟩
    refine Finset.mem_biUnion.mpr ⟨(decomp c).1, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro u hu v hv huv
      simp only [extOut, dif_pos (hK_sub_Out hu), dif_pos (hK_sub_Out hv), decomp]
      exact hcK u hu v hv huv
    · refine Finset.mem_image.mpr ⟨(decomp c).2, Fintype.mem_piFinset.mpr ?_, rfl⟩
      intro S
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hKU : K ∪ pet S.val = S.val := Finset.union_sdiff_of_subset (hK_sub S.val S.property)
      rw [hKU]
      intro hprop
      apply hcS S.val S.property
      intro u hu v hv huv
      have hagree : ∀ z ∈ S.val, (if h : z ∈ pet S.val then c z else extOut (decomp c).1 z) = c z := by
        intro z hz
        by_cases hzP : z ∈ pet S.val
        · simp [hzP]
        · have hzK : z ∈ K := by
            by_contra hnotK; exact hzP (Finset.mem_sdiff.mpr ⟨hz, hnotK⟩)
          simp [hzP, extOut, dif_pos (hK_sub_Out hzK), decomp]
      have hne := hprop u hu v hv huv
      simpa [decomp, hagree u hu, hagree v hv] using hne
  have hU_card : U.card = ∑ S ∈ G, (pet S).card :=
    Finset.card_biUnion (fun A hA B hB hne => hpet_disj A hA B hB hne)
  have hOut_U : Out.card + U.card = q := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_univ U; rw [Fintype.card_fin] at this; omega
  have hfiber : ∀ cO ∈ GoodOut,
      (Fintype.piFinset (fun S : {S // S ∈ G} => BadPet cO S)).card * m ^ p ≤
        (l.choose 2) ^ p * m ^ U.card := by
    intro cO hcO
    have hK_cO : isProper (extOut cO) K := (Finset.mem_filter.mp hcO).2
    rw [Fintype.card_piFinset]
    have h1 : ∀ S : {S // S ∈ G}, (BadPet cO S).card * m ≤ l.choose 2 * m ^ (pet S.val).card := by
      intro S
      have hbd := card_bad_petal hm K (pet S.val) Finset.sdiff_disjoint.symm (extOut cO) hK_cO
      have hcard_le : (K ∪ pet S.val).card ≤ l := by
        rw [Finset.union_sdiff_of_subset (hK_sub S.val S.property)]
        exact hle S.val S.property
      exact hbd.trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hcard_le))
    have hcard_sub : Fintype.card {S // S ∈ G} = p := by rw [Fintype.card_coe, hGcard]
    calc (∏ S : {S // S ∈ G}, (BadPet cO S).card) * m ^ p
        = (∏ S : {S // S ∈ G}, (BadPet cO S).card) * (∏ _S : {S // S ∈ G}, m) := by
            rw [Finset.prod_const, Finset.card_univ, hcard_sub]
      _ = ∏ S : {S // S ∈ G}, ((BadPet cO S).card * m) := (Finset.prod_mul_distrib).symm
      _ ≤ ∏ S : {S // S ∈ G}, (l.choose 2 * m ^ (pet S.val).card) :=
            Finset.prod_le_prod' (fun S _ => h1 S)
      _ = (∏ _S : {S // S ∈ G}, l.choose 2) * (∏ S : {S // S ∈ G}, m ^ (pet S.val).card) :=
            Finset.prod_mul_distrib
      _ = (l.choose 2) ^ p * m ^ (∑ S : {S // S ∈ G}, (pet S.val).card) := by
            rw [Finset.prod_const, Finset.card_univ, hcard_sub, Finset.prod_pow_eq_pow_sum]
      _ = (l.choose 2) ^ p * m ^ U.card := by
            rw [hU_card, Finset.sum_coe_sort G (fun S => (pet S).card)]
  have hGoodOut_le : GoodOut.card ≤ m ^ Out.card := by
    calc GoodOut.card ≤ Fintype.card ({x : Fin q // x ∈ Out} → Fin m) := Finset.card_le_univ _
      _ = m ^ Out.card := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  calc Bad.card * m ^ p
      = (Bad.image decomp).card * m ^ p := by rw [Finset.card_image_of_injective _ hdecomp_inj]
    _ ≤ (GoodOut.biUnion (fun cO =>
          (Fintype.piFinset (fun S : {S // S ∈ G} => BadPet cO S)).image (fun f => (cO, f)))).card * m ^ p :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub_sigma)
    _ ≤ (∑ cO ∈ GoodOut, ((Fintype.piFinset (fun S : {S // S ∈ G} => BadPet cO S)).image
          (fun f => (cO, f))).card) * m ^ p := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ ≤ (∑ cO ∈ GoodOut, (Fintype.piFinset (fun S : {S // S ∈ G} => BadPet cO S)).card) * m ^ p :=
        Nat.mul_le_mul_right _ (Finset.sum_le_sum (fun _ _ => Finset.card_image_le))
    _ = ∑ cO ∈ GoodOut, (Fintype.piFinset (fun S : {S // S ∈ G} => BadPet cO S)).card * m ^ p :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _cO ∈ GoodOut, ((l.choose 2) ^ p * m ^ U.card) := Finset.sum_le_sum hfiber
    _ = GoodOut.card * ((l.choose 2) ^ p * m ^ U.card) := by simp
    _ ≤ m ^ Out.card * ((l.choose 2) ^ p * m ^ U.card) := Nat.mul_le_mul_right _ hGoodOut_le
    _ = (l.choose 2) ^ p * (m ^ Out.card * m ^ U.card) := by ring
    _ = (l.choose 2) ^ p * m ^ q := by rw [← pow_add, hOut_U]

private lemma card_proper_single {q m l : ℕ} (hm : 1 ≤ m) (S : Finset (Fin q)) (hS : S.card ≤ l) :
    m ^ (q + 1) ≤ (Finset.univ.filter (fun c : Fin q → Fin m => isProper c S)).card * m +
      l.choose 2 * m ^ q := by
  classical
  haveI : NeZero m := ⟨by omega⟩
  have hcompl : (Finset.univ.filter (fun c : Fin q → Fin m => isProper c S)).card +
      (Finset.univ.filter (fun c : Fin q → Fin m => ¬ isProper c S)).card = m ^ q := by
    have hdisj : Disjoint (Finset.univ.filter (fun c : Fin q → Fin m => isProper c S))
        (Finset.univ.filter (fun c : Fin q → Fin m => ¬ isProper c S)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    rw [← Finset.card_union_of_disjoint hdisj]
    have hun : Finset.univ.filter (fun c : Fin q → Fin m => isProper c S) ∪
        Finset.univ.filter (fun c : Fin q → Fin m => ¬ isProper c S) = Finset.univ := by
      ext c; by_cases h : isProper c S <;> simp [h]
    rw [hun, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hbad : (Finset.univ.filter (fun c : Fin q → Fin m => ¬ isProper c S)).card * m ≤
      l.choose 2 * m ^ q := by
    have h1 := card_bad_petal hm (∅ : Finset (Fin q)) S (Finset.disjoint_empty_left S) (fun _ => 0) (by simp [isProper])
    simp only [Finset.empty_union] at h1

    let Out := (Finset.univ : Finset (Fin q)) \ S
    let dec : (Fin q → Fin m) → ({x : Fin q // x ∈ Out} → Fin m) × ({x : Fin q // x ∈ S} → Fin m) :=
      fun c => (fun x => c x.val, fun x => c x.val)
    have hdec_inj : Function.Injective dec := by
      intro c1 c2 heq
      funext x
      by_cases hx : x ∈ S
      · exact congrFun (congrArg Prod.snd heq) ⟨x, hx⟩
      · exact congrFun (congrArg Prod.fst heq) ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
    let BadS := Finset.univ.filter (fun cS : {x : Fin q // x ∈ S} → Fin m =>
      ¬ isProper (fun x => if h : x ∈ S then cS ⟨x, h⟩ else (0 : Fin m)) S)
    have hsub : (Finset.univ.filter (fun c : Fin q → Fin m => ¬ isProper c S)).image dec ⊆
        Finset.univ ×ˢ BadS := by
      intro pr hpr
      rcases Finset.mem_image.mp hpr with ⟨c, hc, rfl⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro hprop
      apply (Finset.mem_filter.mp hc).2
      intro u hu v hv huv
      simpa [dec, hu, hv] using hprop u hu v hv huv
    have hOut_S : Out.card + S.card = q := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; omega
    calc (Finset.univ.filter (fun c : Fin q → Fin m => ¬ isProper c S)).card * m
        = ((Finset.univ.filter (fun c : Fin q → Fin m => ¬ isProper c S)).image dec).card * m := by
            rw [Finset.card_image_of_injective _ hdec_inj]
      _ ≤ (Finset.univ ×ˢ BadS).card * m := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ = m ^ Out.card * (BadS.card * m) := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_coe]; ring
      _ ≤ m ^ Out.card * (S.card.choose 2 * m ^ S.card) := Nat.mul_le_mul_left _ h1
      _ = S.card.choose 2 * (m ^ Out.card * m ^ S.card) := by ring
      _ = S.card.choose 2 * m ^ q := by rw [← pow_add, hOut_S]
      _ ≤ l.choose 2 * m ^ q := Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hS)
  have hmul : (Finset.univ.filter (fun c : Fin q → Fin m => isProper c S)).card * m +
      (Finset.univ.filter (fun c : Fin q → Fin m => ¬ isProper c S)).card * m = m ^ (q + 1) := by
    rw [← Nat.add_mul, hcompl, pow_succ]
  omega

private def evalClique {q : ℕ} (F : Finset (Finset (Fin q))) (K : Finset (Fin q)) : Bool :=
  decide (∃ S ∈ F, S ⊆ K)

private def evalCol {q m : ℕ} (F : Finset (Finset (Fin q))) (c : Fin q → Fin m) : Bool :=
  decide (∃ S ∈ F, isProper c S)

private lemma exists_pluck {q m l p : ℕ} (hm : 1 ≤ m) (hp : 2 ≤ p)
    (F : Finset (Finset (Fin q))) (hle : ∀ S ∈ F, S.card ≤ l) :
    ∃ (F' : Finset (Finset (Fin q))) (bad : Finset (Fin q → Fin m)),
      F'.card ≤ l.factorial * (p - 1) ^ l ∧
      (∀ S ∈ F', S.card ≤ l) ∧
      (∀ K : Finset (Fin q), evalClique F K = true → evalClique F' K = true) ∧
      (∀ c : Fin q → Fin m, evalCol F' c = true → evalCol F c = false → c ∈ bad) ∧
      bad.card * m ^ p ≤ F.card * (l.choose 2) ^ p * m ^ q := by
  classical
  set M := l.factorial * (p - 1) ^ l
  suffices h : ∀ (n : ℕ) (F : Finset (Finset (Fin q))), F.card ≤ n → (∀ S ∈ F, S.card ≤ l) →
      ∃ (F' : Finset (Finset (Fin q))) (bad : Finset (Fin q → Fin m)),
        F'.card ≤ M ∧ (∀ S ∈ F', S.card ≤ l) ∧
        (∀ K, evalClique F K = true → evalClique F' K = true) ∧
        (∀ c, evalCol F' c = true → evalCol F c = false → c ∈ bad) ∧
        bad.card * m ^ p ≤ F.card * (l.choose 2) ^ p * m ^ q from
    h F.card F le_rfl hle
  intro n
  induction n with
  | zero =>
      intro F hF _
      have hemp : F = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hemp
      refine ⟨∅, ∅, Nat.zero_le _, by simp, fun _ h => h, fun _ h1 h2 => by simp_all, by simp⟩
  | succ n ih =>
      intro F hFn hFle
      by_cases hFM : F.card ≤ M
      · refine ⟨F, ∅, hFM, hFle, fun _ h => h, fun _ h1 h2 => (by rw [h1] at h2; cases h2), by simp⟩
      · rcases sunflower_le p l hp F hFle (by omega) with ⟨G, hGF, hGcard, K, hKcore⟩
        let F1 := insert K (F \ G)
        have hF1_card : F1.card + 1 ≤ F.card := by
          have hsub_card : (F \ G).card = F.card - G.card := Finset.card_sdiff_of_subset hGF
          have hle1 : F1.card ≤ (F \ G).card + 1 := Finset.card_insert_le _ _
          have hG_le_F : G.card ≤ F.card := Finset.card_le_card hGF
          omega
        have hK_le : K.card ≤ l := by
          have hne : G.Nonempty := Finset.card_pos.mp (by omega)
          rcases hne with ⟨S1, hS1⟩
          have hne2 : (G.erase S1).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hS1, hGcard]; omega)
          rcases hne2 with ⟨S2, hS2⟩
          rcases Finset.mem_erase.mp hS2 with ⟨h12, hS2G⟩
          have hsub : K ⊆ S1 := by rw [← hKcore S1 hS1 S2 hS2G h12.symm]; exact Finset.inter_subset_left
          exact (Finset.card_le_card hsub).trans (hFle S1 (hGF hS1))
        have hF1_le : ∀ S ∈ F1, S.card ≤ l := by
          intro S hS
          rcases Finset.mem_insert.mp hS with rfl | hS'
          · exact hK_le
          · exact hFle S (Finset.mem_sdiff.mp hS').1
        rcases ih F1 (by omega) hF1_le with ⟨F', bad1, hF'M, hF'le, hcl1, hcol1, hbad1⟩
        let bad0 := Finset.univ.filter (fun c : Fin q → Fin m => isProper c K ∧ ∀ S ∈ G, ¬ isProper c S)
        refine ⟨F', bad1 ∪ bad0, hF'M, hF'le, ?_, ?_, ?_⟩
        · intro Cl hCl
          apply hcl1 Cl
          simp only [evalClique, decide_eq_true_eq] at hCl ⊢
          rcases hCl with ⟨S, hSF, hSCl⟩
          by_cases hSG : S ∈ G
          · refine ⟨K, Finset.mem_insert_self _ _, ?_⟩
            have hne2 : (G.erase S).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hSG, hGcard]; omega)
            rcases hne2 with ⟨S2, hS2⟩
            rcases Finset.mem_erase.mp hS2 with ⟨h12, hS2G⟩
            have hKS : K ⊆ S := by rw [← hKcore S hSG S2 hS2G h12.symm]; exact Finset.inter_subset_left
            exact hKS.trans hSCl
          · exact ⟨S, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hSF, hSG⟩), hSCl⟩
        · intro c h1 h2
          by_cases hF1c : evalCol F1 c = true
          · apply Finset.mem_union_right
            simp only [evalCol, decide_eq_true_eq] at hF1c
            simp only [evalCol, decide_eq_false_iff_not, not_exists] at h2
            rcases hF1c with ⟨S, hSF1, hpropS⟩
            rcases Finset.mem_insert.mp hSF1 with rfl | hSdiff
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpropS, fun S' hS' => fun hpS' => h2 S' ⟨hGF hS', hpS'⟩⟩
            · exact absurd ⟨(Finset.mem_sdiff.mp hSdiff).1, hpropS⟩ (h2 S)
          · apply Finset.mem_union_left
            exact hcol1 c h1 (by cases h : evalCol F1 c; rfl; exact absurd h hF1c)
        · have hbad0 := card_sunflower_bad hm hp G hGcard (fun S hS => hFle S (hGF hS)) K hKcore
          calc (bad1 ∪ bad0).card * m ^ p
              ≤ (bad1.card + bad0.card) * m ^ p := Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
            _ = bad1.card * m ^ p + bad0.card * m ^ p := Nat.add_mul _ _ _
            _ ≤ F1.card * (l.choose 2) ^ p * m ^ q + (l.choose 2) ^ p * m ^ q := Nat.add_le_add hbad1 hbad0
            _ = (F1.card + 1) * (l.choose 2) ^ p * m ^ q := by ring
            _ ≤ F.card * (l.choose 2) ^ p * m ^ q :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hF1_card)

private lemma foldl_wires_append (gs : List Gate) (w : List Bool) (g : Gate) :
    (gs ++ [g]).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w =
    let w' := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w
    w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)] := by
  simp [List.foldl_append]

private lemma foldl_wires_len (gs : List Gate) (w : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).length =
      w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => rw [List.foldl_cons, ih]; simp; omega

private def cliqueAdj {q : ℕ} (K : Finset (Fin q)) : Fin q → Fin q → Bool :=
  fun u v => decide (u ∈ K ∧ v ∈ K ∧ u ≠ v)

private def colAdj {q m : ℕ} (c : Fin q → Fin m) : Fin q → Fin q → Bool :=
  fun u v => decide (c u ≠ c v)

private lemma main_bound :
∃ g : ℕ, ∀ (t q N l p : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  1 ≤ t → 3 ^ t + 1 ≤ q → q * t + q * (q - 1) / 2 * t * g ≤ N →
  2 ≤ l → l < 3 ^ t + 1 → 2 ≤ p → l.choose 2 < 3 ^ t →
  PEqualNP.MetaComplexity.Monotone2 C →
  (∀ y : Fin (N * (N - 1) / 2) → Bool,
    C.eval (List.ofFn y) = true ↔
      ¬ ∃ col : Fin N → Fin 3, ∀ i j : Fin N, (i : ℕ) < (j : ℕ) →
        (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → col i ≠ col j) →
  min ((q.choose (3 ^ t + 1) : ℝ) /
        ((((l.factorial * (p - 1) ^ l) ^ 2 : ℕ) : ℝ) * ((q - l - 1).choose (3 ^ t - l) : ℝ)))
      ((1 - (l.choose 2 : ℝ) / ((3 ^ t : ℕ) : ℝ)) /
        ((((l.factorial * (p - 1) ^ l) ^ 2 : ℕ) : ℝ) * ((l.choose 2 : ℝ) / ((3 ^ t : ℕ) : ℝ)) ^ p))
    ≤ (C.size : ℝ) := by
  classical
  refine ⟨17, ?_⟩
  intro t q N l p C ht hq hN hl hl_lt hp hl2 hM hC
  set m := 3 ^ t
  set k := m + 1
  set M := l.factorial * (p - 1) ^ l
  have hm_ge3 : 3 ≤ m := by
    have : 3 ^ 1 ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    simpa [m] using this
  have hq4 : 4 ≤ q := by omega
  have hM_ge2 : 2 ≤ M := by
    have hfac : 2 ≤ l.factorial := by
      have : Nat.factorial 2 ≤ l.factorial := Nat.factorial_le hl
      simpa using this
    have hpow : 1 ≤ (p - 1) ^ l := Nat.one_le_pow l (p - 1) (by omega)
    exact (by omega : 2 ≤ 2 * 1).trans (Nat.mul_le_mul hfac hpow)
  have h2M_le_M2 : 2 * M ≤ M ^ 2 := by nlinarith
  let numEdges := N * (N - 1) / 2

  have hcard_eq : Fintype.card (Fin m) = Fintype.card (Fin t → Fin 3) := by
    simp [m]
  let eCol : Fin m ≃ (Fin t → Fin 3) := Fintype.equivOfCardEq hcard_eq

  have hC_clique : ∀ K ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin q))),
      C.eval (List.ofFn (PEqualNP.Outside.L_meta_171465.projVec t q N (PEqualNP.Outside.L_meta_171465.cliqueAdj K))) = true := by
    intro K hK
    rw [hC]
    intro ⟨col, hcol⟩
    rcases PEqualNP.Outside.L_meta_171465.proj_colorable_imp t q N ht hq4 hN
        (PEqualNP.Outside.L_meta_171465.cliqueAdj K) col hcol with ⟨c, hc⟩
    have hcardK : K.card = m + 1 := (Finset.mem_powersetCard.mp hK).2
    have hgt : Fintype.card (Fin t → Fin 3) < K.card := by simp [hcardK, m]
    rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := K) (t := Finset.univ) (f := c)
        (by simpa [Finset.card_univ] using hgt) (fun _ _ => Finset.mem_univ _) with ⟨u, huK, v, hvK, huv, hceq⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt'
    · exact hc u v hlt (by simp [PEqualNP.Outside.L_meta_171465.cliqueAdj, huK, hvK, huv]) hceq
    · exact hc v u hgt' (by simp [PEqualNP.Outside.L_meta_171465.cliqueAdj, huK, hvK, huv.symm]) hceq.symm

  have hC_col : ∀ c : Fin q → Fin m,
      C.eval (List.ofFn (PEqualNP.Outside.L_meta_171465.projVec t q N (PEqualNP.Outside.L_meta_171465.colAdj c))) = false := by
    intro c
    by_contra hne
    have htrue : C.eval (List.ofFn (PEqualNP.Outside.L_meta_171465.projVec t q N (PEqualNP.Outside.L_meta_171465.colAdj c))) = true := by
      cases h : C.eval (List.ofFn (PEqualNP.Outside.L_meta_171465.projVec t q N (PEqualNP.Outside.L_meta_171465.colAdj c)))
      · exact absurd h hne
      · rfl
    rw [hC] at htrue
    apply htrue
    exact PEqualNP.Outside.L_meta_171465.colorable_imp_proj t q N ht hq4 hN
      (PEqualNP.Outside.L_meta_171465.colAdj c) (fun u => eCol (c u)) (fun u v _ hadj heq => by
        simp only [PEqualNP.Outside.L_meta_171465.colAdj, decide_eq_true_eq] at hadj
        exact hadj (eCol.injective heq))

  let initApprox : List (Finset (Finset (Fin q))) :=
    List.ofFn (fun idx : Fin numEdges =>
      let pr := PEqualNP.Outside.L_meta_171465.pIdxDecode idx.isLt
      match PEqualNP.Outside.L_meta_171465.edgeClass t q pr.1.val pr.2.val with
      | none => ∅
      | some none => {∅}
      | some (some (a, b)) => {{a, b}})
  have hinit_len : initApprox.length = numEdges := List.length_ofFn
  have hinit_size : ∀ F ∈ initApprox, F.card ≤ M ∧ ∀ S ∈ F, S.card ≤ l := by
    intro F hF
    rw [List.mem_ofFn] at hF
    rcases hF with ⟨idx, rfl⟩
    dsimp only
    split
    · exact ⟨Nat.zero_le _, by simp⟩
    · exact ⟨by simp; omega, by simp⟩
    · refine ⟨by simp; omega, ?_⟩
      intro S hS; rw [Finset.mem_singleton.mp hS]
      exact (Finset.card_le_two).trans hl
  have hinit_cl : ∀ (K : Finset (Fin q)) (w : ℕ),
      (List.ofFn (PEqualNP.Outside.L_meta_171465.projVec t q N (PEqualNP.Outside.L_meta_171465.cliqueAdj K))).getD w false = true →
      PEqualNP.Outside.L_meta_171465.evalClique (initApprox.getD w ∅) K = true := by
    intro K w hw
    by_cases hlt : w < numEdges
    · have hlt' : w < N * (N - 1) / 2 := hlt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hlt', dif_pos hlt,
        Option.getD_some, PEqualNP.Outside.L_meta_171465.projVec, initApprox] at hw ⊢
      cases hec : PEqualNP.Outside.L_meta_171465.edgeClass t q
          (PEqualNP.Outside.L_meta_171465.pIdxDecode hlt').1.val
          (PEqualNP.Outside.L_meta_171465.pIdxDecode hlt').2.val with
      | none => rw [hec] at hw; cases hw
      | some o =>
          cases o with
          | none =>
              dsimp only
              simp only [PEqualNP.Outside.L_meta_171465.evalClique, decide_eq_true_eq]
              exact ⟨∅, Finset.mem_singleton_self _, Finset.empty_subset K⟩
          | some ab =>
              rw [hec] at hw
              dsimp only at hw ⊢
              simp only [PEqualNP.Outside.L_meta_171465.cliqueAdj, decide_eq_true_eq] at hw
              simp only [PEqualNP.Outside.L_meta_171465.evalClique, decide_eq_true_eq]
              exact ⟨{ab.1, ab.2}, Finset.mem_singleton_self _,
                Finset.insert_subset hw.1 (Finset.singleton_subset_iff.mpr hw.2.1)⟩
    · have hlt' : ¬ w < N * (N - 1) / 2 := hlt
      simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_neg hlt'] at hw
  have hinit_col : ∀ (c : Fin q → Fin m) (w : ℕ),
      PEqualNP.Outside.L_meta_171465.evalCol (initApprox.getD w ∅) c = true →
      (List.ofFn (PEqualNP.Outside.L_meta_171465.projVec t q N (PEqualNP.Outside.L_meta_171465.colAdj c))).getD w false = true := by
    intro c w hw
    by_cases hlt : w < numEdges
    · have hlt' : w < N * (N - 1) / 2 := hlt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hlt', dif_pos hlt,
        Option.getD_some, PEqualNP.Outside.L_meta_171465.projVec, initApprox] at hw ⊢
      cases hec : PEqualNP.Outside.L_meta_171465.edgeClass t q
          (PEqualNP.Outside.L_meta_171465.pIdxDecode hlt').1.val
          (PEqualNP.Outside.L_meta_171465.pIdxDecode hlt').2.val with
      | none => rw [hec] at hw; simp [PEqualNP.Outside.L_meta_171465.evalCol] at hw
      | some o =>
          cases o with
          | none => rfl
          | some ab =>
              rw [hec] at hw
              dsimp only at hw ⊢
              simp only [PEqualNP.Outside.L_meta_171465.evalCol, decide_eq_true_eq, Finset.mem_singleton,
                exists_eq_left] at hw
              simp only [PEqualNP.Outside.L_meta_171465.colAdj, decide_eq_true_eq]
              have hab : ab.1 ≠ ab.2 := by
                intro heq_ab
                dsimp only [PEqualNP.Outside.L_meta_171465.edgeClass] at hec
                by_cases hc1 : (PEqualNP.Outside.L_meta_171465.pIdxDecode hlt').1.val <
                    (PEqualNP.Outside.L_meta_171465.pIdxDecode hlt').2.val ∧
                    q * t ≤ (PEqualNP.Outside.L_meta_171465.pIdxDecode hlt').1.val ∧
                    (PEqualNP.Outside.L_meta_171465.pIdxDecode hlt').2.val < q * t + 3
                · rw [if_pos hc1] at hec; cases hec
                · rw [if_neg hc1] at hec
                  by_cases hc2 : (PEqualNP.Outside.L_meta_171465.pIdxDecode hlt').1.val <
                      (PEqualNP.Outside.L_meta_171465.pIdxDecode hlt').2.val ∧
                      q * t + 3 ≤ (PEqualNP.Outside.L_meta_171465.pIdxDecode hlt').2.val ∧
                      (PEqualNP.Outside.L_meta_171465.pIdxDecode hlt').2.val < q * t + 3 + q * (q - 1) / 2 * t * 16 ∧ 1 ≤ t
                  swap
                  · rw [dif_neg hc2] at hec; cases hec
                  rw [dif_pos hc2] at hec
                  by_cases hc3 : ((PEqualNP.Outside.L_meta_171465.pIdxDecode hlt').2.val - (q * t + 3)) / 16 / t < q * (q - 1) / 2
                  swap
                  · rw [dif_neg hc3] at hec; cases hec
                  rw [dif_pos hc3] at hec
                  split_ifs at hec
                  simp only [Option.some.injEq] at hec
                  have hspec := PEqualNP.Outside.L_meta_171465.pIdxDecode_spec hc3
                  rw [hec, heq_ab] at hspec; omega
              exact hw ab.1 (by simp) ab.2 (by simp) hab
    · simp [initApprox, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_neg hlt,
        PEqualNP.Outside.L_meta_171465.evalCol] at hw

  have hfold : ∀ (gs : List Gate),
      (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      ∃ (approx : List (Finset (Finset (Fin q))))
        (badCl : Finset (Finset (Fin q)))
        (badCo : Finset (Fin q → Fin m)),
        approx.length = numEdges + gs.length ∧
        (∀ F ∈ approx, F.card ≤ M ∧ ∀ S ∈ F, S.card ≤ l) ∧
        badCl.card ≤ gs.length * M ^ 2 * (q - (l + 1)).choose (k - (l + 1)) ∧
        badCo.card * m ^ p ≤ gs.length * M ^ 2 * (l.choose 2) ^ p * m ^ q ∧
        (∀ K ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin q))), K ∉ badCl → ∀ w : ℕ,
          (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
            (List.ofFn (PEqualNP.Outside.L_meta_171465.projVec t q N (PEqualNP.Outside.L_meta_171465.cliqueAdj K)))).getD w false = true →
          PEqualNP.Outside.L_meta_171465.evalClique (approx.getD w ∅) K = true) ∧
        (∀ c : Fin q → Fin m, c ∉ badCo → ∀ w : ℕ,
          PEqualNP.Outside.L_meta_171465.evalCol (approx.getD w ∅) c = true →
          (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
            (List.ofFn (PEqualNP.Outside.L_meta_171465.projVec t q N (PEqualNP.Outside.L_meta_171465.colAdj c)))).getD w false = true) := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil =>
        intro _
        refine ⟨initApprox, ∅, ∅, by simp [hinit_len], hinit_size, by simp, by simp,
          fun K _ _ w hw => hinit_cl K w hw, fun c _ w hw => hinit_col c w hw⟩
    | append_singleton gs g ih =>
        intro hgsM
        have hprevM : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
          fun g' hg' => hgsM g' (List.mem_append_left _ hg')
        have hgM := hgsM g (List.mem_append_right _ (List.mem_singleton_self _))
        rcases ih hprevM with ⟨approx, badCl, badCo, hlen, hsize, hbdCl, hbdCo, hinvCl, hinvCo⟩
        have hgetD_size : ∀ w : ℕ, (approx.getD w ∅).card ≤ M ∧ ∀ S ∈ approx.getD w ∅, S.card ≤ l := by
          intro w
          by_cases hw : w < approx.length
          · rw [List.getD_eq_getElem _ _ hw]; exact hsize _ (List.getElem_mem hw)
          · rw [List.getD_eq_default _ _ (by omega)]; exact ⟨Nat.zero_le _, by simp⟩

        have hstep : ∃ (Fnew : Finset (Finset (Fin q)))
            (stepCl : Finset (Finset (Fin q))) (stepCo : Finset (Fin q → Fin m)),
            Fnew.card ≤ M ∧ (∀ S ∈ Fnew, S.card ≤ l) ∧
            stepCl.card ≤ M ^ 2 * (q - (l + 1)).choose (k - (l + 1)) ∧
            stepCo.card * m ^ p ≤ M ^ 2 * (l.choose 2) ^ p * m ^ q ∧
            (∀ K ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin q))), K ∉ badCl → K ∉ stepCl →
              g.op.eval (g.inputs.map (fun i =>
                (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
                  (List.ofFn (PEqualNP.Outside.L_meta_171465.projVec t q N (PEqualNP.Outside.L_meta_171465.cliqueAdj K)))).getD i false)) = true →
              PEqualNP.Outside.L_meta_171465.evalClique Fnew K = true) ∧
            (∀ c : Fin q → Fin m, c ∉ badCo → c ∉ stepCo →
              PEqualNP.Outside.L_meta_171465.evalCol Fnew c = true →
              g.op.eval (g.inputs.map (fun i =>
                (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
                  (List.ofFn (PEqualNP.Outside.L_meta_171465.projVec t q N (PEqualNP.Outside.L_meta_171465.colAdj c)))).getD i false)) = true) := by
          have hop := hgM.1
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
          have hglen := hgM.2
          match hinp : g.inputs with
          | [] =>
              rcases hop with hop_and | hop_or
              · refine ⟨{∅}, ∅, ∅, by simp; omega, by simp, Nat.zero_le _, by simp, ?_, ?_⟩
                · intro K _ _ _ _; simp [PEqualNP.Outside.L_meta_171465.evalClique]
                · intro c _ _ _; simp [hinp, hop_and, GateOp.eval]
              · refine ⟨∅, ∅, ∅, Nat.zero_le _, by simp, Nat.zero_le _, by simp, ?_, ?_⟩
                · intro K _ _ _ hv; simp [hinp, hop_or, GateOp.eval] at hv
                · intro c _ _ hv; simp [PEqualNP.Outside.L_meta_171465.evalCol] at hv
          | [a] =>
              refine ⟨approx.getD a ∅, ∅, ∅, (hgetD_size a).1, (hgetD_size a).2, Nat.zero_le _, by simp, ?_, ?_⟩
              · intro K hK hnot _ hv
                rcases hop with hop_and | hop_or
                · simp only [hop_and, GateOp.eval, List.map_cons, List.map_nil,
                    List.all_cons, List.all_nil, id_eq, Bool.and_true] at hv
                  exact hinvCl K hK hnot a hv
                · simp only [hop_or, GateOp.eval, List.map_cons, List.map_nil,
                    List.any_cons, List.any_nil, id_eq, Bool.or_false] at hv
                  exact hinvCl K hK hnot a hv
              · intro c hnot _ hv
                rcases hop with hop_and | hop_or
                · rw [hop_and, GateOp.eval]
                  simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
                  exact hinvCo c hnot a hv
                · rw [hop_or, GateOp.eval]
                  simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
                  exact hinvCo c hnot a hv
          | [a, b] =>
              let Fa := approx.getD a ∅
              let Fb := approx.getD b ∅
              have hFa := hgetD_size a
              have hFb := hgetD_size b
              rcases hop with hop_and | hop_or
              ·
                let Fraw := (Fa ×ˢ Fb).image (fun pr => pr.1 ∪ pr.2)
                let Fkeep := Fraw.filter (fun S => S.card ≤ l)
                let Fdrop := Fraw.filter (fun S => l < S.card)
                have hFraw_card : Fraw.card ≤ M ^ 2 := by
                  calc Fraw.card ≤ (Fa ×ˢ Fb).card := Finset.card_image_le
                    _ = Fa.card * Fb.card := Finset.card_product _ _
                    _ ≤ M * M := Nat.mul_le_mul hFa.1 hFb.1
                    _ = M ^ 2 := by ring
                have hFkeep_card : Fkeep.card ≤ M ^ 2 :=
                  (Finset.card_filter_le _ _).trans hFraw_card
                have hFdrop_card : Fdrop.card ≤ M ^ 2 :=
                  (Finset.card_filter_le _ _).trans hFraw_card
                rcases PEqualNP.Outside.L_meta_171465.exists_pluck (m := m) (by omega) hp Fkeep
                    (fun S hS => (Finset.mem_filter.mp hS).2) with
                  ⟨Fnew, stepCo, hFnewM, hFnewLe, hplCl, hplCo, hbdStepCo⟩
                let stepCl := Fdrop.biUnion (fun S =>
                  (Finset.univ.powersetCard k : Finset (Finset (Fin q))).filter (fun K => S ⊆ K))
                have hbdStepCl : stepCl.card ≤ M ^ 2 * (q - (l + 1)).choose (k - (l + 1)) := by
                  calc stepCl.card
                      ≤ ∑ S ∈ Fdrop, ((Finset.univ.powersetCard k : Finset (Finset (Fin q))).filter (fun K => S ⊆ K)).card :=
                        Finset.card_biUnion_le
                    _ ≤ ∑ _S ∈ Fdrop, (q - (l + 1)).choose (k - (l + 1)) :=
                        Finset.sum_le_sum (fun S hS =>
                          PEqualNP.Outside.L_meta_171465.card_cliques_containing_le hq (by omega) S
                            (by have := (Finset.mem_filter.mp hS).2; omega))
                    _ = Fdrop.card * (q - (l + 1)).choose (k - (l + 1)) := by simp
                    _ ≤ M ^ 2 * (q - (l + 1)).choose (k - (l + 1)) := Nat.mul_le_mul_right _ hFdrop_card
                refine ⟨Fnew, stepCl, stepCo, hFnewM, hFnewLe, hbdStepCl,
                  hbdStepCo.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hFkeep_card)), ?_, ?_⟩
                · intro K hK hnotB hnotS hv
                  simp only [hinp, hop_and, GateOp.eval, List.map_cons, List.map_nil, List.all_cons,
                    List.all_nil, id_eq, Bool.and_true, Bool.and_eq_true] at hv
                  have h1 := hinvCl K hK hnotB a hv.1
                  have h2 := hinvCl K hK hnotB b hv.2
                  simp only [PEqualNP.Outside.L_meta_171465.evalClique, decide_eq_true_eq] at h1 h2
                  rcases h1 with ⟨Sa, hSa, hSaK⟩
                  rcases h2 with ⟨Sb, hSb, hSbK⟩
                  have hmemRaw : Sa ∪ Sb ∈ Fraw :=
                    Finset.mem_image.mpr ⟨(Sa, Sb), Finset.mem_product.mpr ⟨hSa, hSb⟩, rfl⟩
                  have hsubK : Sa ∪ Sb ⊆ K := Finset.union_subset hSaK hSbK
                  have hle_l : (Sa ∪ Sb).card ≤ l := by
                    by_contra hgt
                    apply hnotS
                    exact Finset.mem_biUnion.mpr ⟨Sa ∪ Sb, Finset.mem_filter.mpr ⟨hmemRaw, by omega⟩,
                      Finset.mem_filter.mpr ⟨hK, hsubK⟩⟩
                  apply hplCl K
                  simp only [PEqualNP.Outside.L_meta_171465.evalClique, decide_eq_true_eq]
                  exact ⟨Sa ∪ Sb, Finset.mem_filter.mpr ⟨hmemRaw, hle_l⟩, hsubK⟩
                · intro c hnotB hnotS hv
                  have hkeep : PEqualNP.Outside.L_meta_171465.evalCol Fkeep c = true := by
                    cases h : PEqualNP.Outside.L_meta_171465.evalCol Fkeep c
                    · exact absurd (hplCo c hv h) hnotS
                    · rfl
                  simp only [PEqualNP.Outside.L_meta_171465.evalCol, decide_eq_true_eq] at hkeep
                  rcases hkeep with ⟨S, hSFkeep, hpropS⟩
                  rcases Finset.mem_image.mp (Finset.mem_filter.mp hSFkeep).1 with ⟨⟨Sa, Sb⟩, hprod, rfl⟩
                  rcases Finset.mem_product.mp hprod with ⟨hSa, hSb⟩
                  have hpropA : PEqualNP.Outside.L_meta_171465.isProper c Sa :=
                    fun u hu v hv' hne => hpropS u (Finset.mem_union_left _ hu) v (Finset.mem_union_left _ hv') hne
                  have hpropB : PEqualNP.Outside.L_meta_171465.isProper c Sb :=
                    fun u hu v hv' hne => hpropS u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv') hne
                  have ha := hinvCo c hnotB a (by simp only [PEqualNP.Outside.L_meta_171465.evalCol, decide_eq_true_eq]; exact ⟨Sa, hSa, hpropA⟩)
                  have hb := hinvCo c hnotB b (by simp only [PEqualNP.Outside.L_meta_171465.evalCol, decide_eq_true_eq]; exact ⟨Sb, hSb, hpropB⟩)
                  rw [hop_and, GateOp.eval]
                  simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
                  rw [ha, hb]; rfl
              ·
                let Funion := Fa ∪ Fb
                have hFun_card : Funion.card ≤ M ^ 2 := by
                  calc Funion.card ≤ Fa.card + Fb.card := Finset.card_union_le _ _
                    _ ≤ M + M := Nat.add_le_add hFa.1 hFb.1
                    _ = 2 * M := by ring
                    _ ≤ M ^ 2 := h2M_le_M2
                have hFun_le : ∀ S ∈ Funion, S.card ≤ l := by
                  intro S hS
                  rcases Finset.mem_union.mp hS with h | h
                  · exact hFa.2 S h
                  · exact hFb.2 S h
                rcases PEqualNP.Outside.L_meta_171465.exists_pluck (m := m) (by omega) hp Funion hFun_le with
                  ⟨Fnew, stepCo, hFnewM, hFnewLe, hplCl, hplCo, hbdStepCo⟩
                refine ⟨Fnew, ∅, stepCo, hFnewM, hFnewLe, Nat.zero_le _,
                  hbdStepCo.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hFun_card)), ?_, ?_⟩
                · intro K hK hnotB _ hv
                  simp only [hinp, hop_or, GateOp.eval, List.map_cons, List.map_nil, List.any_cons,
                    List.any_nil, id_eq, Bool.or_false, Bool.or_eq_true] at hv
                  apply hplCl K
                  simp only [PEqualNP.Outside.L_meta_171465.evalClique, decide_eq_true_eq]
                  rcases hv with hva | hvb
                  · have h1 := hinvCl K hK hnotB a hva
                    simp only [PEqualNP.Outside.L_meta_171465.evalClique, decide_eq_true_eq] at h1
                    rcases h1 with ⟨S, hS, hSK⟩; exact ⟨S, Finset.mem_union_left _ hS, hSK⟩
                  · have h2 := hinvCl K hK hnotB b hvb
                    simp only [PEqualNP.Outside.L_meta_171465.evalClique, decide_eq_true_eq] at h2
                    rcases h2 with ⟨S, hS, hSK⟩; exact ⟨S, Finset.mem_union_right _ hS, hSK⟩
                · intro c hnotB hnotS hv
                  have hun : PEqualNP.Outside.L_meta_171465.evalCol Funion c = true := by
                    cases h : PEqualNP.Outside.L_meta_171465.evalCol Funion c
                    · exact absurd (hplCo c hv h) hnotS
                    · rfl
                  simp only [PEqualNP.Outside.L_meta_171465.evalCol, decide_eq_true_eq] at hun
                  rcases hun with ⟨S, hSun, hpropS⟩
                  simp only [hinp, hop_or, GateOp.eval, List.map_cons, List.map_nil, List.any_cons,
                    List.any_nil, id_eq, Bool.or_false, Bool.or_eq_true]
                  rcases Finset.mem_union.mp hSun with hSa | hSb
                  · left; exact hinvCo c hnotB a (by simp only [PEqualNP.Outside.L_meta_171465.evalCol, decide_eq_true_eq]; exact ⟨S, hSa, hpropS⟩)
                  · right; exact hinvCo c hnotB b (by simp only [PEqualNP.Outside.L_meta_171465.evalCol, decide_eq_true_eq]; exact ⟨S, hSb, hpropS⟩)
          | _ :: _ :: _ :: _ => simp [hinp] at hglen
        rcases hstep with ⟨Fnew, stepCl, stepCo, hFnewM, hFnewLe, hbdStepCl, hbdStepCo, hstCl, hstCo⟩
        refine ⟨approx ++ [Fnew], badCl ∪ stepCl, badCo ∪ stepCo, by simp [hlen]; omega, ?_, ?_, ?_, ?_, ?_⟩
        · intro F hF
          rcases List.mem_append.mp hF with h | h
          · exact hsize F h
          · rw [List.mem_singleton.mp h]; exact ⟨hFnewM, hFnewLe⟩
        · calc (badCl ∪ stepCl).card ≤ badCl.card + stepCl.card := Finset.card_union_le _ _
            _ ≤ gs.length * M ^ 2 * (q - (l + 1)).choose (k - (l + 1)) +
                M ^ 2 * (q - (l + 1)).choose (k - (l + 1)) := Nat.add_le_add hbdCl hbdStepCl
            _ = (gs ++ [g]).length * M ^ 2 * (q - (l + 1)).choose (k - (l + 1)) := by simp; ring
        · calc (badCo ∪ stepCo).card * m ^ p
              ≤ (badCo.card + stepCo.card) * m ^ p := Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
            _ = badCo.card * m ^ p + stepCo.card * m ^ p := Nat.add_mul _ _ _
            _ ≤ gs.length * M ^ 2 * (l.choose 2) ^ p * m ^ q + M ^ 2 * (l.choose 2) ^ p * m ^ q :=
                Nat.add_le_add hbdCo hbdStepCo
            _ = (gs ++ [g]).length * M ^ 2 * (l.choose 2) ^ p * m ^ q := by simp; ring
        · intro K hK hnot w hw
          have hnotB : K ∉ badCl := fun h => hnot (Finset.mem_union_left _ h)
          have hnotS : K ∉ stepCl := fun h => hnot (Finset.mem_union_right _ h)
          rw [PEqualNP.Outside.L_meta_171465.foldl_wires_append] at hw
          dsimp only at hw
          set wlist := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
              (List.ofFn (PEqualNP.Outside.L_meta_171465.projVec t q N (PEqualNP.Outside.L_meta_171465.cliqueAdj K)))
          have hlen_w : wlist.length = numEdges + gs.length := by
            rw [PEqualNP.Outside.L_meta_171465.foldl_wires_len, List.length_ofFn]
          by_cases hlt : w < numEdges + gs.length
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen_w, List.length_singleton]; omega),
              List.getElem_append_left (by rw [hlen_w]; exact hlt)] at hw
            rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen, List.length_singleton]; omega),
              List.getElem_append_left (by rw [hlen]; exact hlt)]
            have hres := hinvCl K hK hnotB w (by rwa [List.getD_eq_getElem _ _ (by rw [hlen_w]; exact hlt)])
            rwa [List.getD_eq_getElem _ _ (by rw [hlen]; exact hlt)] at hres
          · by_cases heq : w = numEdges + gs.length
            · subst heq
              rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen_w, List.length_singleton]; omega),
                List.getElem_append_right (by rw [hlen_w])] at hw
              simp only [hlen_w, Nat.sub_self, List.getElem_singleton] at hw
              rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen, List.length_singleton]; omega),
                List.getElem_append_right (by rw [hlen])]
              simp only [hlen, Nat.sub_self, List.getElem_singleton]
              exact hstCl K hK hnotB hnotS hw
            · rw [List.getD_eq_default _ _ (by rw [List.length_append, hlen_w, List.length_singleton]; omega)] at hw
              cases hw
        · intro c hnot w hw
          have hnotB : c ∉ badCo := fun h => hnot (Finset.mem_union_left _ h)
          have hnotS : c ∉ stepCo := fun h => hnot (Finset.mem_union_right _ h)
          rw [PEqualNP.Outside.L_meta_171465.foldl_wires_append]
          dsimp only
          set wlist := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
              (List.ofFn (PEqualNP.Outside.L_meta_171465.projVec t q N (PEqualNP.Outside.L_meta_171465.colAdj c)))
          have hlen_w : wlist.length = numEdges + gs.length := by
            rw [PEqualNP.Outside.L_meta_171465.foldl_wires_len, List.length_ofFn]
          by_cases hlt : w < numEdges + gs.length
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen, List.length_singleton]; omega),
              List.getElem_append_left (by rw [hlen]; exact hlt)] at hw
            rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen_w, List.length_singleton]; omega),
              List.getElem_append_left (by rw [hlen_w]; exact hlt)]
            have hres := hinvCo c hnotB w (by rwa [List.getD_eq_getElem _ _ (by rw [hlen]; exact hlt)])
            rwa [List.getD_eq_getElem _ _ (by rw [hlen_w]; exact hlt)] at hres
          · by_cases heq : w = numEdges + gs.length
            · subst heq
              rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen, List.length_singleton]; omega),
                List.getElem_append_right (by rw [hlen])] at hw
              simp only [hlen, Nat.sub_self, List.getElem_singleton] at hw
              rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen_w, List.length_singleton]; omega),
                List.getElem_append_right (by rw [hlen_w])]
              simp only [hlen_w, Nat.sub_self, List.getElem_singleton]
              exact hstCo c hnotB hnotS hw
            · rw [List.getD_eq_default _ _ (by rw [List.length_append, hlen, List.length_singleton]; omega)] at hw
              simp [PEqualNP.Outside.L_meta_171465.evalCol] at hw
  rcases hfold C.gates hM with ⟨approx, badCl, badCo, hlen, hsize, hbdCl, hbdCo, hinvCl, hinvCo⟩
  let Fout := approx.getD C.output ∅
  have hFout_le : ∀ S ∈ Fout, S.card ≤ l := by
    by_cases hw : C.output < approx.length
    · rw [show Fout = approx[C.output] from List.getD_eq_getElem _ _ hw]
      exact (hsize _ (List.getElem_mem hw)).2
    · rw [show Fout = ∅ from List.getD_eq_default _ _ (by omega)]; simp
  have hM2_pos : (0 : ℝ) < ((M ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast (by nlinarith : 0 < M ^ 2)
  rw [min_le_iff]
  by_cases hFout_emp : Fout = ∅
  ·
    left
    have hsub : (Finset.univ.powersetCard k : Finset (Finset (Fin q))) ⊆ badCl := by
      intro K hK
      by_contra hnot
      have h1 := hC_clique K hK
      have h2 := hinvCl K hK hnot C.output h1
      rw [show approx.getD C.output ∅ = ∅ from hFout_emp] at h2
      simp [PEqualNP.Outside.L_meta_171465.evalClique] at h2
    have hcard_le : q.choose k ≤ C.size * M ^ 2 * (q - l - 1).choose (3 ^ t - l) := by
      have h1 : q.choose k ≤ badCl.card := by
        simpa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using Finset.card_le_card hsub
      have hsub1 : q - (l + 1) = q - l - 1 := by omega
      have hsub2 : k - (l + 1) = 3 ^ t - l := by omega
      rw [hsub1, hsub2] at hbdCl
      exact h1.trans hbdCl
    have hch_pos : (0 : ℝ) < ((q - l - 1).choose (3 ^ t - l) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 3 ^ t - l ≤ q - l - 1)
    have hden_pos : (0 : ℝ) < (((M ^ 2 : ℕ) : ℝ) * ((q - l - 1).choose (3 ^ t - l) : ℝ)) :=
      mul_pos hM2_pos hch_pos
    rw [div_le_iff₀ hden_pos]
    have hcast : (q.choose k : ℝ) ≤ (C.size : ℝ) * (((M ^ 2 : ℕ) : ℝ) * ((q - l - 1).choose (3 ^ t - l) : ℝ)) := by
      have : (q.choose k : ℝ) ≤ ((C.size * M ^ 2 * (q - l - 1).choose (3 ^ t - l) : ℕ) : ℝ) := by
        exact_mod_cast hcard_le
      push_cast at this ⊢; linarith
    simpa [k, M] using hcast
  ·
    right
    rcases Finset.nonempty_iff_ne_empty.mpr hFout_emp with ⟨S, hSF⟩
    have hsub : Finset.univ.filter (fun c : Fin q → Fin m => PEqualNP.Outside.L_meta_171465.isProper c S) ⊆ badCo := by
      intro c hc
      by_contra hnot
      have h1 : PEqualNP.Outside.L_meta_171465.evalCol Fout c = true := by
        simp only [PEqualNP.Outside.L_meta_171465.evalCol, decide_eq_true_eq]
        exact ⟨S, hSF, (Finset.mem_filter.mp hc).2⟩
      have h2 := hinvCo c hnot C.output h1
      have h3 := hC_col c
      rw [Circuit.eval, Circuit.wires] at h3
      rw [h2] at h3; cases h3
    have hprop_card := PEqualNP.Outside.L_meta_171465.card_proper_single (by omega : 1 ≤ m) S (hFout_le S hSF)
    have hbad_ge : m ^ (q + 1) ≤ badCo.card * m + l.choose 2 * m ^ q :=
      hprop_card.trans (Nat.add_le_add_right (Nat.mul_le_mul_right m (Finset.card_le_card hsub)) _)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hl2_pos : (0 : ℝ) < (l.choose 2 : ℝ) := by
      have : 1 ≤ l.choose 2 := by
        have := Nat.choose_le_choose 2 hl; simpa using this
      exact_mod_cast this
    have hratio_pos : (0 : ℝ) < ((l.choose 2 : ℝ) / (m : ℝ)) ^ p := pow_pos (div_pos hl2_pos hm_pos) p
    have hden_pos : (0 : ℝ) < (((M ^ 2 : ℕ) : ℝ) * ((l.choose 2 : ℝ) / (m : ℝ)) ^ p) :=
      mul_pos hM2_pos hratio_pos
    rw [div_le_iff₀ hden_pos]
    have h1R : (m : ℝ) ^ (q + 1) ≤ (badCo.card : ℝ) * (m : ℝ) + (l.choose 2 : ℝ) * (m : ℝ) ^ q := by
      exact_mod_cast hbad_ge
    have h2R : (badCo.card : ℝ) * (m : ℝ) ^ p ≤
        (C.size : ℝ) * ((M ^ 2 : ℕ) : ℝ) * (l.choose 2 : ℝ) ^ p * (m : ℝ) ^ q := by
      have : ((badCo.card * m ^ p : ℕ) : ℝ) ≤
          ((C.size * M ^ 2 * (l.choose 2) ^ p * m ^ q : ℕ) : ℝ) := by exact_mod_cast hbdCo
      push_cast at this ⊢; linarith
    have hmq_pos : (0 : ℝ) < (m : ℝ) ^ q := pow_pos hm_pos q
    have hmp_pos : (0 : ℝ) < (m : ℝ) ^ p := pow_pos hm_pos p
    have h3R : 1 - (l.choose 2 : ℝ) / (m : ℝ) ≤ (badCo.card : ℝ) / (m : ℝ) ^ q := by
      have hdiv1 : (m : ℝ) ^ (q + 1) = (m : ℝ) ^ q * (m : ℝ) := pow_succ (m : ℝ) q
      have hmqm_pos : (0 : ℝ) < (m : ℝ) ^ q * (m : ℝ) := mul_pos hmq_pos hm_pos
      rw [sub_le_iff_le_add]
      have h4 : (1 : ℝ) ≤ (badCo.card : ℝ) / (m : ℝ) ^ q + (l.choose 2 : ℝ) / (m : ℝ) := by
        rw [div_add_div _ _ (ne_of_gt hmq_pos) (ne_of_gt hm_pos), le_div_iff₀ hmqm_pos]
        nlinarith [h1R, hdiv1]
      linarith
    have h4R : (badCo.card : ℝ) / (m : ℝ) ^ q ≤
        (C.size : ℝ) * (((M ^ 2 : ℕ) : ℝ) * ((l.choose 2 : ℝ) / (m : ℝ)) ^ p) := by
      rw [div_pow, div_le_iff₀ hmq_pos]
      have h5 : (badCo.card : ℝ) ≤
          (C.size : ℝ) * ((M ^ 2 : ℕ) : ℝ) * (l.choose 2 : ℝ) ^ p * (m : ℝ) ^ q / (m : ℝ) ^ p :=
        (le_div_iff₀ hmp_pos).mpr h2R
      have h6 : (C.size : ℝ) * (((M ^ 2 : ℕ) : ℝ) * ((l.choose 2 : ℝ) ^ p / (m : ℝ) ^ p)) * (m : ℝ) ^ q =
          (C.size : ℝ) * ((M ^ 2 : ℕ) : ℝ) * (l.choose 2 : ℝ) ^ p * (m : ℝ) ^ q / (m : ℝ) ^ p := by ring
      linarith
    exact h3R.trans h4R

end PEqualNP.Outside.L_meta_171465

theorem PEqualNP.Outside.L_meta_171465 :
∃ g : ℕ, ∀ (t q N l p : ℕ) (D : PEqualNP.CircuitLowerBounds.Circuit),
  let k := 3 ^ t + 1
  let ε : ℝ := ((l * (l - 1) / 2 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)
  let m : ℝ := ((l.factorial * (p - 1) ^ l : ℕ) : ℝ)
  1 ≤ t → k ≤ q → q * t + q * (q - 1) / 2 * t * g ≤ N →
  2 ≤ l → l < k → 2 ≤ p → ε < 1 →
  PEqualNP.MetaComplexity.Monotone2 D →
  (∀ y : Fin (N * (N - 1) / 2) → Bool, (D.eval (List.ofFn y) = true) ↔ (¬ (∃ col : Fin N → Fin 3, ∀ i j : Fin N, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → col i ≠ col j))) →
  min (((q.choose k : ℕ) : ℝ) / (m ^ 2 * (((q - l - 1).choose (k - l - 1) : ℕ) : ℝ)))
      ((1 - ε) / (m ^ 2 * ε ^ p)) ≤ ((D.size + 2 : ℕ) : ℝ) := by
  rcases PEqualNP.Outside.L_meta_171465.main_bound with ⟨g, hg⟩
  refine ⟨g, ?_⟩
  intro t q N l p D k ε m ht hk hN hl hlk hp heps hM hD
  have hk_eq : k - 1 = 3 ^ t := by dsimp only [k]; omega
  have hch_eq : l * (l - 1) / 2 = l.choose 2 := (Nat.choose_two_right l).symm
  have hl2 : l.choose 2 < 3 ^ t := by
    have hpos : (0 : ℝ) < ((3 ^ t : ℕ) : ℝ) := by positivity
    have hltR : ((l.choose 2 : ℕ) : ℝ) / ((3 ^ t : ℕ) : ℝ) < 1 := by
      simpa only [ε, hk_eq, hch_eq] using heps
    have hlt2 : ((l.choose 2 : ℕ) : ℝ) < ((3 ^ t : ℕ) : ℝ) := by
      rwa [div_lt_one hpos] at hltR
    exact_mod_cast hlt2
  have hbound := hg t q N l p D ht hk hN hl hlk hp hl2 hM hD
  have hle2 : (D.size : ℝ) ≤ ((D.size + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hsub_eq : k - l - 1 = 3 ^ t - l := by dsimp only [k]; omega
  have hm2_eq : m ^ 2 = (((l.factorial * (p - 1) ^ l) ^ 2 : ℕ) : ℝ) := by
    dsimp only [m]; push_cast; ring
  have heps_eq : ε = (l.choose 2 : ℝ) / ((3 ^ t : ℕ) : ℝ) := by
    dsimp only [ε]; rw [hk_eq, hch_eq]
  rw [hsub_eq, hm2_eq, heps_eq]
  exact hbound.trans hle2
