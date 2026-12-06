import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_800_aux

open Module

theorem finrank_eq_card_lead {K : Type*} [Field K] {n : ℕ} (W : Submodule K (Fin n → K)) :
    finrank K W =
      Nat.card {i : Fin n // ∃ v ∈ W, v i ≠ 0 ∧ ∀ i' : Fin n, i' < i → v i' = 0} := by
  classical
  set P := {i : Fin n // ∃ v ∈ W, v i ≠ 0 ∧ ∀ i' : Fin n, i' < i → v i' = 0} with hPdef
  rw [Nat.card_eq_fintype_card]
  apply le_antisymm
  ·
    let f : W →ₗ[K] (P → K) :=
      { toFun := fun w p => (w : Fin n → K) p.1
        map_add' := by intro x y; ext p; simp
        map_smul' := by intro c x; ext p; simp }
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      by_contra hne
      have hex : ∃ j, (w : Fin n → K) j ≠ 0 := by
        by_contra h
        exact hne (Subtype.ext (funext fun j => not_not.mp fun hj => h ⟨j, hj⟩))
      let s := Finset.univ.filter (fun j => (w : Fin n → K) j ≠ 0)
      have hs : s.Nonempty := by
        obtain ⟨j, hj⟩ := hex
        exact ⟨j, by simp [s, hj]⟩
      have hi : (w : Fin n → K) (s.min' hs) ≠ 0 := by
        have := s.min'_mem hs
        simpa [s] using this
      have hlt : ∀ i' : Fin n, i' < s.min' hs → (w : Fin n → K) i' = 0 := by
        intro i' hi'
        by_contra h
        have hmem : i' ∈ s := by simp [s, h]
        exact absurd (s.min'_le i' hmem) (not_le.mpr hi')
      have h0 := congrFun (LinearMap.mem_ker.mp hw) ⟨s.min' hs, w, w.2, hi, hlt⟩
      exact hi h0
    have := LinearMap.finrank_le_finrank_of_injective hf
    simpa using this
  ·
    choose v hvW hv0 hvlt using fun p : P => p.2
    let u : P → W := fun p => ⟨v p, hvW p⟩
    have hli : LinearIndependent K u := by
      apply LinearIndependent.of_comp W.subtype
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have key : ∀ k : ℕ, ∀ p : P, (p.1 : ℕ) = k → g p = 0 := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro p hp
          have hcoord := congrFun hg p.1
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
            Submodule.subtype_apply, Pi.zero_apply, u] at hcoord
          rw [Finset.sum_eq_single p] at hcoord
          · exact (mul_eq_zero.mp hcoord).resolve_right (hv0 p)
          · intro q _ hqp
            rcases lt_trichotomy q.1 p.1 with h | h | h
            · rw [ih (q.1 : ℕ) (by rw [← hp]; exact h) q rfl, zero_mul]
            · exact absurd (Subtype.ext h) hqp
            · rw [hvlt q p.1 h, mul_zero]
          · intro h; exact absurd (Finset.mem_univ p) h
      intro p
      exact key _ p rfl
    have := hli.fintype_card_le_finrank
    simpa using this

theorem nos_iff_lead_last {K : Type*} [Field K] {d r : ℕ} (a : Fin r → Fin d → K)
    (b : Fin r → K) (row : Fin r → Fin (d + 1) → K)
    (hrc : ∀ j (i : Fin d), row j i.castSucc = a j i) (hrl : ∀ j, row j (Fin.last d) = b j)
    (z : Fin r → Bool) :
    (¬ ∃ y : Fin d → K, ∀ j : Fin r, z j = true →
        Finset.univ.sum (fun i : Fin d => a j i * y i) = b j) ↔
      ∃ v ∈ Submodule.span K (Set.image row {j : Fin r | z j = true}), v (Fin.last d) ≠ 0 ∧
        ∀ i' : Fin (d + 1), i' < Fin.last d → v i' = 0 := by
  classical
  constructor
  · intro hnos
    by_contra hno
    apply hnos
    let e : Fin (d + 1) → K := fun k => if Fin.last d = k then 1 else 0
    have he : e ∉ Submodule.span K (Set.image row {j : Fin r | z j = true}) := by
      intro hmem
      apply hno
      refine ⟨e, hmem, by simp [e], ?_⟩
      intro i' hi'
      simp [e, ne_of_gt hi']
    obtain ⟨f, hfe, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem he inferInstance
    let c : Fin (d + 1) → K := fun k => f (fun j => if k = j then 1 else 0)
    have hfu : ∀ u : Fin (d + 1) → K, f u = ∑ k, u k * c k := by
      intro u
      rw [LinearMap.pi_apply_eq_sum_univ f u]
      simp [c, smul_eq_mul]
    have hcl : c (Fin.last d) ≠ 0 := hfe
    refine ⟨fun i => - c i.castSucc / c (Fin.last d), ?_⟩
    intro j hj
    have hrow : f (row j) = 0 := by
      have hle := LinearMap.le_ker_iff_map.mpr hmap
      exact LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨j, hj, rfl⟩))
    rw [hfu, Fin.sum_univ_castSucc] at hrow
    simp only [hrc, hrl] at hrow
    have hsum : ∑ i : Fin d, a j i * (-c i.castSucc / c (Fin.last d)) =
        -(∑ i : Fin d, a j i * c i.castSucc) / c (Fin.last d) := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum, eq_neg_of_add_eq_zero_left hrow, neg_neg, mul_div_assoc, div_self hcl, mul_one]
  · rintro ⟨v, hv, hvl, hv0⟩ ⟨y, hy⟩
    let φ : (Fin (d + 1) → K) →ₗ[K] K :=
      { toFun := fun u => ∑ i : Fin d, u i.castSucc * y i - u (Fin.last d)
        map_add' := by
          intro u w
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          ring
        map_smul' := by
          intro c u
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
          ring }
    have hle : Submodule.span K (Set.image row {j : Fin r | z j = true}) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, hrc, hrl]
      rw [hy j hj, sub_self]
    have h1 := LinearMap.mem_ker.mp (hle hv)
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [Finset.sum_eq_zero (fun i _ => by rw [hv0 i.castSucc (Fin.castSucc_lt_last i), zero_mul]),
      zero_sub, neg_eq_zero] at h1
    exact hvl h1

theorem lead_castSucc_iff {K : Type*} [Field K] {d r : ℕ} (a : Fin r → Fin d → K)
    (row : Fin r → Fin (d + 1) → K)
    (hrc : ∀ j (i : Fin d), row j i.castSucc = a j i) (z : Fin r → Bool) (i : Fin d) :
    (∃ v ∈ Submodule.span K (Set.image row {j : Fin r | z j = true}), v i.castSucc ≠ 0 ∧
        ∀ i' : Fin (d + 1), i' < i.castSucc → v i' = 0) ↔
      (∃ w ∈ Submodule.span K (Set.image a {j : Fin r | z j = true}), w i ≠ 0 ∧
        ∀ i' : Fin d, i' < i → w i' = 0) := by
  let π : (Fin (d + 1) → K) →ₗ[K] (Fin d → K) := LinearMap.funLeft K K Fin.castSucc
  have hmap : (Submodule.span K (Set.image row {j : Fin r | z j = true})).map π =
      Submodule.span K (Set.image a {j : Fin r | z j = true}) := by
    rw [Submodule.map_span, Set.image_image]
    congr 1
    apply Set.image_congr
    intro j _
    funext i
    simp [π, LinearMap.funLeft_apply, hrc]
  constructor
  · rintro ⟨v, hv, hvi, hvlt⟩
    refine ⟨π v, hmap ▸ Submodule.mem_map_of_mem hv, ?_, ?_⟩
    · simpa [π, LinearMap.funLeft_apply] using hvi
    · intro i' hi'
      simp only [π, LinearMap.funLeft_apply]
      exact hvlt _ (Fin.castSucc_lt_castSucc_iff.mpr hi')
  · rintro ⟨w, hw, hwi, hwlt⟩
    rw [← hmap] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    refine ⟨v, hv, by simpa [π, LinearMap.funLeft_apply] using hwi, ?_⟩
    intro i' hi'
    have hd : (i' : ℕ) < d := by
      have := Fin.lt_def.mp hi'
      simp only [Fin.val_castSucc] at this
      omega
    have h2 := hwlt (Fin.castLT i' hd) (by
      rw [Fin.lt_def]
      have := Fin.lt_def.mp hi'
      simpa using this)
    simpa [π, LinearMap.funLeft_apply, Fin.castSucc_castLT] using h2

open Classical in

theorem card_lead_succ {d : ℕ} (P1 : Fin (d + 1) → Prop) (P0 : Fin d → Prop)
    (h : ∀ i : Fin d, P1 i.castSucc ↔ P0 i) :
    Nat.card {i // P1 i} = Nat.card {i // P0 i} + (if P1 (Fin.last d) then 1 else 0) := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [h i]

end PEqualNP.Outside.L_clb_800_aux

open PEqualNP.Outside.L_clb_800_aux in
theorem PEqualNP.Outside.L_clb_800 : (
  ∀ (d r : ℕ) (a : Fin r → Fin d → ZMod 2) (b : Fin r → ZMod 2),
    let row := fun (j : Fin r) (i : Fin (d + 1)) =>
      if h : (i : ℕ) < d then a j ⟨(i : ℕ), h⟩ else b j
    let S0 := fun (z : Fin r → Bool) => Submodule.span (ZMod 2) (Set.image a {j : Fin r | z j = true})
    let S1 := fun (z : Fin r → Bool) => Submodule.span (ZMod 2) (Set.image row {j : Fin r | z j = true})
    let R0 := fun (z : Fin r → Bool) => Module.finrank (ZMod 2) (S0 z)
    let R1 := fun (z : Fin r → Bool) => Module.finrank (ZMod 2) (S1 z)
    let nos := fun (z : Fin r → Bool) => ¬ ∃ y : Fin d → ZMod 2, ∀ j : Fin r, z j = true →
      Finset.univ.sum (fun i : Fin d => a j i * y i) = b j
    ∀ x x' : Fin r → Bool, (∀ j : Fin r, x j = true → x' j = true) →
      R0 x ≤ R0 x' ∧ R1 x ≤ R1 x' ∧ R0 x ≤ R1 x ∧ R1 x ≤ R0 x + 1 ∧
      (nos x ↔ R1 x = R0 x + 1) ∧
      (∀ m : ℕ, (m + 1 ≤ R0 x → m + 1 ≤ R1 x) ∧ (m + 2 ≤ R1 x → m + 1 ≤ R0 x)) ∧
      (nos x ↔ (((Finset.range (d + 1)).filter (fun m => m + 1 ≤ R1 x)).card +
        ((Finset.range d).filter (fun m => m + 1 ≤ R0 x)).card) % 2 = 1) ∧
      R0 x = Nat.card {i : Fin d // ∃ v ∈ S0 x, v i ≠ 0 ∧ ∀ i' : Fin d, i' < i → v i' = 0} ∧
      R1 x = Nat.card {i : Fin (d + 1) // ∃ v ∈ S1 x, v i ≠ 0 ∧ ∀ i' : Fin (d + 1), i' < i → v i' = 0} ∧
      (∀ i : Fin (d + 1), (∃ v ∈ S1 x, v i ≠ 0 ∧ ∀ i' : Fin (d + 1), i' < i → v i' = 0) →
        ∃ v ∈ S1 x', v i ≠ 0 ∧ ∀ i' : Fin (d + 1), i' < i → v i' = 0) ∧
      (∀ i : Fin d, (∃ v ∈ S0 x, v i ≠ 0 ∧ ∀ i' : Fin d, i' < i → v i' = 0) →
        ∃ v ∈ S0 x', v i ≠ 0 ∧ ∀ i' : Fin d, i' < i → v i' = 0) ∧
      (nos x ↔ ∃ v ∈ S1 x, v (Fin.last d) ≠ 0 ∧ ∀ i' : Fin (d + 1), i' < Fin.last d → v i' = 0)
  ) := by
  intro d r a b row S0 S1 R0 R1 nos x x' hxx'
  have hrc : ∀ j (i : Fin d), row j i.castSucc = a j i := by
    intro j i
    simp [row]
  have hrl : ∀ j, row j (Fin.last d) = b j := by
    intro j
    simp [row]
  have hsub : {j : Fin r | x j = true} ⊆ {j : Fin r | x' j = true} := fun j hj => hxx' j hj
  have hS0 : S0 x ≤ S0 x' := Submodule.span_mono (Set.image_mono hsub)
  have hS1 : S1 x ≤ S1 x' := Submodule.span_mono (Set.image_mono hsub)
  have hR0 : R0 x = Nat.card {i : Fin d // ∃ v ∈ S0 x, v i ≠ 0 ∧ ∀ i' : Fin d, i' < i → v i' = 0} :=
    finrank_eq_card_lead (S0 x)
  have hR1 : R1 x = Nat.card
      {i : Fin (d + 1) // ∃ v ∈ S1 x, v i ≠ 0 ∧ ∀ i' : Fin (d + 1), i' < i → v i' = 0} :=
    finrank_eq_card_lead (S1 x)
  have hnos : nos x ↔
      ∃ v ∈ S1 x, v (Fin.last d) ≠ 0 ∧ ∀ i' : Fin (d + 1), i' < Fin.last d → v i' = 0 :=
    nos_iff_lead_last a b row hrc hrl x
  have hcnt := card_lead_succ
    (fun i : Fin (d + 1) => ∃ v ∈ S1 x, v i ≠ 0 ∧ ∀ i' : Fin (d + 1), i' < i → v i' = 0)
    (fun i : Fin d => ∃ v ∈ S0 x, v i ≠ 0 ∧ ∀ i' : Fin d, i' < i → v i' = 0)
    (fun i => lead_castSucc_iff a row hrc x i)
  rw [← hR0, ← hR1] at hcnt
  have hb0 : R0 x ≤ d := by
    have := Submodule.finrank_le (S0 x)
    simpa using this
  have hb1 : R1 x ≤ d + 1 := by
    have := Submodule.finrank_le (S1 x)
    simpa using this
  have hc1 : ((Finset.range (d + 1)).filter (fun m => m + 1 ≤ R1 x)).card = R1 x := by
    have : (Finset.range (d + 1)).filter (fun m => m + 1 ≤ R1 x) = Finset.range (R1 x) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [this, Finset.card_range]
  have hc0 : ((Finset.range d).filter (fun m => m + 1 ≤ R0 x)).card = R0 x := by
    have : (Finset.range d).filter (fun m => m + 1 ≤ R0 x) = Finset.range (R0 x) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [this, Finset.card_range]
  rw [hc1, hc0]
  refine ⟨Submodule.finrank_mono hS0, Submodule.finrank_mono hS1, ?_, ?_, ?_, ?_, ?_, hR0, hR1,
    fun i ⟨v, hv, h1, h2⟩ => ⟨v, hS1 hv, h1, h2⟩, fun i ⟨v, hv, h1, h2⟩ => ⟨v, hS0 hv, h1, h2⟩,
    hnos⟩
  · split_ifs at hcnt <;> omega
  · split_ifs at hcnt <;> omega
  · rw [hnos]
    split_ifs at hcnt with hL
    · simp only [hL, true_iff]; omega
    · simp only [hL, false_iff]; omega
  · intro m
    split_ifs at hcnt <;> constructor <;> intro hm <;> omega
  · rw [hnos]
    split_ifs at hcnt with hL
    · simp only [hL, true_iff]; omega
    · simp only [hL, false_iff]; omega
