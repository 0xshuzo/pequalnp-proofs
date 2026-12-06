import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29599_aux

private abbrev Cl := Finset (ℕ × Bool)
private abbrev Rows (R M : ℕ) := Finset (Fin (R * M))

private def eastVal (v M : ℕ) : ℕ :=
  (v / M) * M + (v % M + 1) % M

private def ringGraph (R M : ℕ) : List (List ℕ) :=
  (List.range (R * M)).map fun v =>
    ((v / M) * M + (v % M + 1) % M) ::
      ((if (v % M) % 2 = 0 ∧ v / M + 1 < R then [v + M] else []) ++
       (if (v % M) % 2 = 1 ∧ 1 ≤ v / M then [v - M] else []))

private def tail {R M : ℕ} (i : Fin (R * M)) : Finset ℕ :=
  ((ringGraph R M).getD i.val []).toFinset

private def supp {R M : ℕ} (i : Fin (R * M)) : Finset ℕ :=
  insert i.val (tail i)

private def units (s : ℕ) (a : ℕ → Bool) : Prop :=
  a 0 = true ∧ a s = false

private def rowOK {R M : ℕ} (a : ℕ → Bool) (i : Fin (R * M)) : Prop :=
  ∃ y ∈ tail i, a y = a i.val

private lemma eastVal_div {v M : ℕ} (hM : 0 < M) : eastVal v M / M = v / M := by
  dsimp [eastVal]
  have hm : (v % M + 1) % M < M := Nat.mod_lt _ hM
  rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hm, Nat.add_zero]

private lemma eastVal_mod {v M : ℕ} (hM : 0 < M) : eastVal v M % M = (v % M + 1) % M := by
  dsimp [eastVal]
  have hm : (v % M + 1) % M < M := Nat.mod_lt _ hM
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]

private lemma tail_eq {R M : ℕ} (i : Fin (R * M)) :
    tail i = (eastVal i.val M ::
      ((if (i.val % M) % 2 = 0 ∧ i.val / M + 1 < R then [i.val + M] else []) ++
       (if (i.val % M) % 2 = 1 ∧ 1 ≤ i.val / M then [i.val - M] else []))).toFinset := by
  simp only [tail, ringGraph, eastVal, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range, i.isLt, Option.map_some, Option.getD_some]

private lemma tail_nonempty {R M : ℕ} (i : Fin (R * M)) : (tail i).Nonempty := by
  rw [tail_eq]
  exact ⟨eastVal i.val M, List.mem_toFinset.mpr List.mem_cons_self⟩

private lemma east_mem_tail {R M : ℕ} (i : Fin (R * M)) :
    eastVal i.val M ∈ tail i := by
  rw [tail_eq]
  exact List.mem_toFinset.mpr List.mem_cons_self

private lemma up_mem_tail {R M : ℕ} (i : Fin (R * M)) (hpar : (i.val % M) % 2 = 0)
    (hlt : i.val / M + 1 < R) : (i.val + M) ∈ tail i := by
  rw [tail_eq]; simp [hpar, hlt]

private lemma down_mem_tail {R M : ℕ} (i : Fin (R * M)) (hpar : (i.val % M) % 2 = 1)
    (hle : 1 ≤ i.val / M) : (i.val - M) ∈ tail i := by
  rw [tail_eq]; simp [hpar, hle]

private lemma even_col_card {M : ℕ} (_hM : 0 < M) (hMeven : M % 2 = 0) :
    (Finset.univ.filter (fun c : Fin M => c.val % 2 = 0)).card = M / 2 := by
  let S : Finset (Fin (M / 2)) := Finset.univ
  let f : Fin (M / 2) → Fin M := fun j => ⟨2 * j.val, by have := j.isLt; omega⟩
  have hinj : Function.Injective f := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
  have himg : S.image f = Finset.univ.filter (fun c : Fin M => c.val % 2 = 0) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, S]
    constructor
    · rintro ⟨j, rfl⟩; dsimp [f]; omega
    · intro hc; refine ⟨⟨c.val / 2, by have := c.isLt; omega⟩, Fin.ext ?_⟩; dsimp [f]; omega
  rw [← himg, Finset.card_image_of_injective S hinj]
  simp [S]

private lemma odd_col_card {M : ℕ} (hM : 0 < M) (hMeven : M % 2 = 0) :
    (Finset.univ \ Finset.univ.filter (fun c : Fin M => c.val % 2 = 0)).card = M / 2 := by
  have hev := even_col_card hM hMeven
  have hadd := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (Finset.univ.filter (fun c : Fin M => c.val % 2 = 0)))
  simp only [Finset.card_fin] at hadd
  omega

private lemma hole_card_eq {R M : ℕ} (hR : 1 ≤ R) (hM : 2 ≤ M) (hMeven : M % 2 = 0) :
    (Finset.univ.filter (fun d : Fin (R * M) => d.val / M < R - 1 ∧ (d.val % M) % 2 = 0)).card =
      (R - 1) * (M / 2) := by
  have hMpos : 0 < M := by omega
  let S : Finset (Fin (R - 1) × Fin (M / 2)) := Finset.univ
  let f : Fin (R - 1) × Fin (M / 2) → Fin (R * M) := fun p =>
    ⟨p.1.val * M + 2 * p.2.val, by
      have hp1 : p.1.val < R - 1 := p.1.isLt
      have hp2 : 2 * p.2.val < M := by have := p.2.isLt; omega
      have h1 : p.1.val * M + 2 * p.2.val < (p.1.val + 1) * M := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (p.1.val + 1) * M ≤ R * M := Nat.mul_le_mul_right M (by omega)
      omega⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hval : a.1.val * M + 2 * a.2.val = b.1.val * M + 2 * b.2.val := congrArg Fin.val hab
    have ha2 : 2 * a.2.val < M := by have := a.2.isLt; omega
    have hb2 : 2 * b.2.val < M := by have := b.2.isLt; omega
    have hdiv : a.1.val = b.1.val := by
      have d1 : (a.1.val * M + 2 * a.2.val) / M = a.1.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt ha2, Nat.add_zero]
      have d2 : (b.1.val * M + 2 * b.2.val) / M = b.1.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hb2, Nat.add_zero]
      rw [← d1, hval, d2]
    have hmod : 2 * a.2.val = 2 * b.2.val := by
      have m1 : (a.1.val * M + 2 * a.2.val) % M = 2 * a.2.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha2]
      have m2 : (b.1.val * M + 2 * b.2.val) % M = 2 * b.2.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb2]
      rw [← m1, hval, m2]
    exact Prod.ext (Fin.ext hdiv) (Fin.ext (by omega))
  have himg : S.image f =
      Finset.univ.filter (fun d : Fin (R * M) => d.val / M < R - 1 ∧ (d.val % M) % 2 = 0) := by
    ext d
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, S]
    constructor
    · rintro ⟨⟨r, c⟩, rfl⟩
      have hc : 2 * c.val < M := by have := c.isLt; omega
      have hd : (r.val * M + 2 * c.val) / M = r.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hc, Nat.add_zero]
      have hm : (r.val * M + 2 * c.val) % M = 2 * c.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      rw [hd, hm]
      exact ⟨r.isLt, by omega⟩
    · rintro ⟨hdr, hdc⟩
      refine ⟨(⟨d.val / M, hdr⟩, ⟨(d.val % M) / 2, ?_⟩), ?_⟩
      · have := Nat.mod_lt d.val hMpos; omega
      · apply Fin.ext
        have hdm : M * (d.val / M) + d.val % M = d.val := Nat.div_add_mod d.val M
        have hev : 2 * ((d.val % M) / 2) = d.val % M := by omega
        dsimp [f]
        rw [hev, Nat.mul_comm _ M, hdm]
  rw [← himg, Finset.card_image_of_injective S hinj]
  simp [S]

private theorem sourceModel {R M s B : ℕ} (hR : 2 ≤ R) (hM : 4 ≤ M) (hMeven : M % 2 = 0)
    (hs1 : 1 ≤ s) (hsM : s + 1 < M) (hB : B < (R - 1) * (M / 2))
    (S : Rows R M) (hs : S.card ≤ B) :
    ∃ a : ℕ → Bool, units s a ∧ ∀ i ∈ S, rowOK a i := by
  have hMpos : 0 < M := by omega
  let holes : Rows R M := Finset.univ.filter (fun d : Fin (R * M) =>
    d.val / M < R - 1 ∧ (d.val % M) % 2 = 0)
  have hsize : holes.card = (R - 1) * (M / 2) := hole_card_eq (by omega) (by omega) hMeven
  have hB_lt : B < holes.card := by rw [hsize]; exact hB
  have hlt_holes : S.card < holes.card := lt_of_le_of_lt hs hB_lt
  obtain ⟨d, hd, hds⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_holes
  have hd_spec := (Finset.mem_filter.mp hd).2
  have hdr : d.val / M < R - 1 := hd_spec.1
  have hdc_even : (d.val % M) % 2 = 0 := hd_spec.2
  have hdc_lt : d.val % M < M := Nat.mod_lt d.val hMpos
  let cStart : ℕ := if s % 2 = 1 then s else s - 1
  have hcStart_odd : cStart % 2 = 1 := by dsimp [cStart]; split_ifs <;> omega
  have hcStart_ge1 : 1 ≤ cStart := by dsimp [cStart]; split_ifs <;> omega
  have hcStart_le : cStart ≤ s := by dsimp [cStart]; split_ifs <;> omega
  have hcStart_pred : s - 1 ≤ cStart := by dsimp [cStart]; split_ifs <;> omega
  by_cases hcase : cStart < d.val % M
  · let a (x : ℕ) : Bool := decide (x / M > d.val / M ∨ x % M < cStart ∨ x % M > d.val % M)
    refine ⟨a, ⟨?_, ?_⟩, ?_⟩
    · dsimp [a]
      apply decide_eq_true
      exact Or.inr (Or.inl hcStart_ge1)
    · dsimp [a]
      rw [Nat.div_eq_of_lt (by omega : s < M), Nat.mod_eq_of_lt (by omega : s < M),
        decide_eq_false_iff_not]
      simp only [not_or, not_lt]
      exact ⟨Nat.zero_le _, hcStart_le, by omega⟩
    · intro i hi
      have hne : i ≠ d := fun he => hds (he ▸ hi)
      have hne_val : i.val ≠ d.val := fun he => hne (Fin.ext he)
      have hlt_mul : i.val < M * R := by rw [Nat.mul_comm M R]; exact i.isLt
      have hir : i.val / M < R := Nat.div_lt_of_lt_mul hlt_mul
      have hic : i.val % M < M := Nat.mod_lt i.val hMpos
      have hmod_div : (i.val / M) * M + i.val % M = i.val := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod i.val M
      cases hai : a i.val with
      | true =>
        have hai_eq : a i.val = true := hai
        simp only [a, decide_eq_true_eq] at hai
        rcases hai with hr | hc | hc
        · refine ⟨eastVal i.val M, east_mem_tail i, ?_⟩
          rw [hai_eq]; simp only [a, eastVal_div hMpos, decide_eq_true_eq]
          exact Or.inl hr
        · by_cases hstep : i.val % M + 1 < cStart
          · refine ⟨eastVal i.val M, east_mem_tail i, ?_⟩
            have hltM : i.val % M + 1 < M := by omega
            rw [hai_eq]; simp only [a, eastVal_mod hMpos, Nat.mod_eq_of_lt hltM, decide_eq_true_eq]
            exact Or.inr (Or.inl hstep)
          · have hce : i.val % M + 1 = cStart := by omega
            have hpar : (i.val % M) % 2 = 0 := by omega
            by_cases hr' : i.val / M ≤ d.val / M
            · have hltR : i.val / M + 1 < R := by omega
              refine ⟨i.val + M, up_mem_tail i hpar hltR, ?_⟩
              rw [hai_eq]; simp only [a, Nat.add_mod_right, decide_eq_true_eq]
              exact Or.inr (Or.inl hc)
            · refine ⟨eastVal i.val M, east_mem_tail i, ?_⟩
              rw [hai_eq]; simp only [a, eastVal_div hMpos, decide_eq_true_eq]
              exact Or.inl (by omega)
        · refine ⟨eastVal i.val M, east_mem_tail i, ?_⟩
          by_cases hwrap : i.val % M + 1 < M
          · rw [hai_eq]; simp only [a, eastVal_mod hMpos, Nat.mod_eq_of_lt hwrap, decide_eq_true_eq]
            exact Or.inr (Or.inr (by omega))
          · have heqM : i.val % M + 1 = M := by omega
            rw [hai_eq]; simp only [a, eastVal_mod hMpos, heqM, Nat.mod_self, decide_eq_true_eq]
            exact Or.inr (Or.inl hcStart_ge1)
      | false =>
        have hai_eq : a i.val = false := hai
        simp only [a, decide_eq_false_iff_not, not_or, not_lt] at hai
        rcases hai with ⟨hr, hc1, hc2⟩
        by_cases hlt : i.val % M < d.val % M
        · refine ⟨eastVal i.val M, east_mem_tail i, ?_⟩
          have hltM : i.val % M + 1 < M := by omega
          rw [hai_eq]; simp only [a, eastVal_div hMpos, eastVal_mod hMpos, Nat.mod_eq_of_lt hltM,
            decide_eq_false_iff_not, not_or, not_lt]
          exact ⟨hr, by omega, by omega⟩
        · have hceq : i.val % M = d.val % M := by omega
          have hrlt : i.val / M < d.val / M := by
            have : i.val / M ≠ d.val / M := by
              intro hreq
              apply hne_val
              rw [← hmod_div, hreq, hceq, Nat.mul_comm, Nat.div_add_mod]
            omega
          refine ⟨i.val + M, up_mem_tail i (by omega) (by omega), ?_⟩
          rw [hai_eq]; simp only [a, Nat.add_div_right _ hMpos, Nat.add_mod_right,
            decide_eq_false_iff_not, not_or, not_lt]
          exact ⟨by omega, hc1, hc2⟩
  · have hdc_lt_start : d.val % M < cStart := by omega
    let cR : ℕ := if s % 2 = 0 then s + 1 else s + 2
    have hcR_odd : cR % 2 = 1 := by dsimp [cR]; split_ifs <;> omega
    have hcR_gt : s < cR := by dsimp [cR]; split_ifs <;> omega
    have hcR_le : cR ≤ M - 1 := by dsimp [cR]; split_ifs <;> omega
    let a (x : ℕ) : Bool := decide (x / M ≤ d.val / M ∧ (x % M ≤ d.val % M ∨ cR ≤ x % M))
    refine ⟨a, ⟨?_, ?_⟩, ?_⟩
    · dsimp [a]
      apply decide_eq_true
      simp only [Nat.zero_div, Nat.zero_mod]
      exact ⟨Nat.zero_le _, Or.inl (Nat.zero_le _)⟩
    · dsimp [a]
      rw [Nat.div_eq_of_lt (by omega : s < M), Nat.mod_eq_of_lt (by omega : s < M),
        decide_eq_false_iff_not]
      simp only [not_and, not_or, not_le]
      intro _; exact ⟨by omega, hcR_gt⟩
    · intro i hi
      have hne : i ≠ d := fun he => hds (he ▸ hi)
      have hne_val : i.val ≠ d.val := fun he => hne (Fin.ext he)
      have hlt_mul : i.val < M * R := by rw [Nat.mul_comm M R]; exact i.isLt
      have hir : i.val / M < R := Nat.div_lt_of_lt_mul hlt_mul
      have hic : i.val % M < M := Nat.mod_lt i.val hMpos
      have hmod_div : (i.val / M) * M + i.val % M = i.val := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod i.val M
      cases hai : a i.val with
      | true =>
        have hai_eq : a i.val = true := hai
        simp only [a, decide_eq_true_eq] at hai
        rcases hai with ⟨hr, hc | hc⟩
        · by_cases hlt : i.val % M < d.val % M
          · refine ⟨eastVal i.val M, east_mem_tail i, ?_⟩
            have hltM : i.val % M + 1 < M := by omega
            rw [hai_eq]; simp only [a, eastVal_div hMpos, eastVal_mod hMpos, Nat.mod_eq_of_lt hltM, decide_eq_true_eq]
            exact ⟨hr, Or.inl (by omega)⟩
          · have hceq : i.val % M = d.val % M := by omega
            have hrlt : i.val / M < d.val / M := by
              have : i.val / M ≠ d.val / M := by
                intro hreq
                apply hne_val
                rw [← hmod_div, hreq, hceq, Nat.mul_comm, Nat.div_add_mod]
              omega
            refine ⟨i.val + M, up_mem_tail i (by omega) (by omega), ?_⟩
            rw [hai_eq]; simp only [a, Nat.add_div_right _ hMpos, Nat.add_mod_right, decide_eq_true_eq]
            exact ⟨by omega, Or.inl (by omega)⟩
        · refine ⟨eastVal i.val M, east_mem_tail i, ?_⟩
          by_cases hwrap : i.val % M + 1 < M
          · rw [hai_eq]; simp only [a, eastVal_div hMpos, eastVal_mod hMpos, Nat.mod_eq_of_lt hwrap, decide_eq_true_eq]
            exact ⟨hr, Or.inr (by omega)⟩
          · have heqM : i.val % M + 1 = M := by omega
            rw [hai_eq]; simp only [a, eastVal_div hMpos, eastVal_mod hMpos, heqM, Nat.mod_self, decide_eq_true_eq]
            exact ⟨hr, Or.inl (Nat.zero_le _)⟩
      | false =>
        have hai_eq : a i.val = false := hai
        simp only [a, decide_eq_false_iff_not, not_and, not_or, not_le] at hai
        by_cases hr : d.val / M < i.val / M
        · refine ⟨eastVal i.val M, east_mem_tail i, ?_⟩
          rw [hai_eq]; simp only [a, eastVal_div hMpos, decide_eq_false_iff_not, not_and, not_or, not_le]
          intro hbad; omega
        · have hrle : i.val / M ≤ d.val / M := by omega
          have hmid := hai hrle
          by_cases hstep : i.val % M + 1 < cR
          · refine ⟨eastVal i.val M, east_mem_tail i, ?_⟩
            have hltM : i.val % M + 1 < M := by omega
            rw [hai_eq]; simp only [a, eastVal_mod hMpos, Nat.mod_eq_of_lt hltM,
              decide_eq_false_iff_not, not_and, not_or, not_le]
            intro _; exact ⟨by omega, hstep⟩
          · have hceq : i.val % M + 1 = cR := by omega
            have hpar : (i.val % M) % 2 = 0 := by omega
            refine ⟨i.val + M, up_mem_tail i hpar (by omega), ?_⟩
            rw [hai_eq]; simp only [a, Nat.add_mod_right, decide_eq_false_iff_not, not_and, not_or, not_le]
            intro _; exact hmid

private theorem peelRows {ι V : Type*} [DecidableEq ι] [DecidableEq V]
    (S : Finset ι) (N : ι → Finset V) (P : Finset V)
    (hne : S.Nonempty) (hs : S.card ≤ (S.biUnion N \ P).card) :
    ∃ T : Finset ι, T.Nonempty ∧ T ⊆ S ∧ ∃ m : T → V,
      Function.Injective m ∧ ∀ i : T, m i ∈ N i ∧ m i ∉ P ∧
        ∀ j ∈ S \ T, m i ∉ N j := by
  classical
  let U (A : Finset ι) := A.biUnion N \ P
  let deficit (A : Finset ι) : ℤ := (A.card : ℤ) - ((U A).card : ℤ)
  let proper := S.powerset.filter (· ≠ S)
  have he : ∅ ∈ proper := by simp [proper, hne.ne_empty.symm]
  obtain ⟨A, ha, hmax⟩ := proper.exists_max_image deficit ⟨∅, he⟩
  obtain ⟨haS', hne'⟩ := Finset.mem_filter.mp ha
  have haS := Finset.mem_powerset.mp haS'
  have hmax' (B : Finset ι) (hB : B ⊆ S) : deficit B ≤ deficit A := by
    by_cases e : B = S
    · subst B
      have h0 := hmax ∅ he
      have : deficit ∅ = 0 := by simp [deficit, U]
      have : deficit S ≤ 0 := by dsimp [deficit, U]; omega
      omega
    · exact hmax B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB, e⟩)
  let T := S \ A
  have ht : T.Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    exact fun h => hne' (Finset.Subset.antisymm haS h)
  let Q (i : T) := (N i \ P) \ U A
  have hall (X : Finset T) : X.card ≤ (X.biUnion Q).card := by
    let B := X.image Subtype.val
    have hb : B ⊆ T := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact j.property
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ hi h => (Finset.mem_sdiff.mp (hb h)).2 hi
    have hsB : A ∪ B ⊆ S := Finset.union_subset haS (fun _ h => (Finset.mem_sdiff.mp (hb h)).1)
    have hr := hmax' (A ∪ B) hsB
    have hc := Finset.card_union_of_disjoint hdisj
    have hcb : B.card = X.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hu : U A ⊆ U (A ∪ B) := by
      intro v hv
      obtain ⟨hh, hp⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨j, hj, hv⟩ := Finset.mem_biUnion.mp hh
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_union_left _ hj, hv⟩, hp⟩
    have hdiff : U (A ∪ B) \ U A = X.biUnion Q := by
      ext v
      simp only [U, Q, B, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image]
      aesop
    have hadd := Finset.card_sdiff_add_card_eq_card hu
    rw [hdiff] at hadd
    dsimp only [deficit] at hr
    omega
  obtain ⟨m, hm, hq⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' Q).mp hall
  refine ⟨T, ht, Finset.sdiff_subset, m, hm, ?_⟩
  intro i
  obtain ⟨hp, ha⟩ := Finset.mem_sdiff.mp (hq i)
  obtain ⟨hn, hp⟩ := Finset.mem_sdiff.mp hp
  refine ⟨hn, hp, ?_⟩
  intro j hj hv
  have hjA : j ∈ A := by
    obtain ⟨hjS, hjt⟩ := Finset.mem_sdiff.mp hj
    by_contra h
    exact hjt (Finset.mem_sdiff.mpr ⟨hjS, h⟩)
  exact ha (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j, hjA, hv⟩, hp⟩)

private theorem repair {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (head : ι → ℕ) (tailFn : ι → Finset ℕ)
    (nonempty : ∀ i ∈ T, (tailFn i).Nonempty)
    (f : T → ℕ) (inj : Function.Injective f)
    (incident : ∀ i : T, f i ∈ insert (head i) (tailFn i)) (a : ℕ → Bool) :
    ∃ b : ℕ → Bool, (∀ x, x ∉ Set.range f → b x = a x) ∧
      ∀ i ∈ T, ∃ y ∈ tailFn i, b y = b (head i) := by
  classical
  let neighbor (i : T) := (nonempty i i.property).choose
  let dest (i : T) := if f i = head i then neighbor i else head i
  let step (x : ℕ) := if h : x ∈ Set.range f then dest h.choose else x
  have atMate (i : T) : step (f i) = dest i := by
    have h : f i ∈ Set.range f := ⟨i, rfl⟩
    simp only [step, dite_eq_left h]
    rw [inj h.choose_spec]
  let good (x : ℕ) := ∃ n : ℕ, step^[n] x ∉ Set.range f ∧ a (step^[n] x) = true
  let b (x : ℕ) := decide (good x)
  refine ⟨b, ?_, ?_⟩
  · intro x hx
    have eqstep : step x = x := dite_eq_right hx
    have eqiter (n : ℕ) : step^[n] x = x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply, eqstep, ih]
    have hgood : good x ↔ a x = true := by
      constructor
      · rintro ⟨n, _, h⟩; simpa only [eqiter] using h
      · exact fun h => ⟨0, hx, h⟩
    simp [b, hgood]
  · have same (i : T) : b (f i) = b (dest i) := by
      rw [← atMate]
      suffices good (f i) ↔ good (step (f i)) by simp only [b, this]
      constructor
      · rintro ⟨n, hn, ha⟩
        cases n with
        | zero => exact False.elim (hn ⟨i, rfl⟩)
        | succ n => exact ⟨n, hn, ha⟩
      · rintro ⟨n, hn, ha⟩; exact ⟨n + 1, hn, ha⟩
    intro row hr
    let i : T := ⟨row, hr⟩
    rcases eq_or_ne (f i) (head i) with h | h
    · refine ⟨neighbor i, (nonempty i i.property).choose_spec, ?_⟩
      simpa only [dest, ite_eq_left h, h] using (same i).symm
    · refine ⟨f i, (Finset.mem_insert.mp (incident i)).resolve_left h, ?_⟩
      simpa only [dest, ite_eq_right h] using same i

private lemma layerCost {a v b W area Mhalf : ℕ} (h : a ≤ 2 * v + b) (hv : v ≤ W)
    (hzero : b = 0 → v < Mhalf → a = 0) (hW : W < Mhalf) (harea : area ≤ W ^ 2) :
    area + a ≤ (W + b) ^ 2 := by
  by_cases hb : b = 0
  · have := hzero hb (by omega)
    subst b; simp_all
  · have hb1 : 1 ≤ b := by omega
    have hmul := Nat.mul_le_mul_left W hb1
    have hsquare := Nat.mul_le_mul_left b hb1
    nlinarith

private lemma joinSides {a b x y K : ℕ} (h : a ≤ x ^ 2) (h' : b ≤ y ^ 2) (hc : x + y ≤ K) :
    a + b ≤ K ^ 2 := by
  have hsq := Nat.pow_le_pow_left hc 2
  nlinarith only [h, h', hsq, Nat.zero_le (x * y)]

private lemma numBound {R Mhalf K : ℕ} (hKM : K < Mhalf) (a b p q bp bq : Fin R → ℕ)
    (split : ∀ i, bp i + bq i = b i)
    (aper : ∀ i, a i ≤ 2 * p i + b i)
    (aqer : ∀ i, a i ≤ 2 * q i + b i)
    (pzero : ∀ i, b i = 0 → p i < Mhalf → a i = 0)
    (qzero : ∀ i, b i = 0 → q i < Mhalf → a i = 0)
    (pvert : ∀ i j : Fin R, j.val = i.val + 1 → p i ≤ p j + bp j)
    (qvert : ∀ i j : Fin R, j.val = i.val + 1 → q j ≤ q i + bq i)
    (zero : ∃ i, a i = 0 ∧ p i = 0 ∧ q i = 0)
    (total : ∑ i, b i ≤ K) : ∑ i, a i ≤ K ^ 2 := by
  obtain ⟨i₀, ha0, hp0, hq0⟩ := zero
  let i0 := i₀.val
  let aN (r : ℕ) := if hr : r < R then a ⟨r, hr⟩ else 0
  let bN (r : ℕ) := if hr : r < R then b ⟨r, hr⟩ else 0
  let bpN (r : ℕ) := if hr : r < R then bp ⟨r, hr⟩ else 0
  let bqN (r : ℕ) := if hr : r < R then bq ⟨r, hr⟩ else 0
  let pN (r : ℕ) := if hr : r < R then p ⟨r, hr⟩ else 0
  let qN (r : ℕ) := if hr : r < R then q ⟨r, hr⟩ else 0
  have hsum_eq (f : Fin R → ℕ) (fN : ℕ → ℕ) (hf : ∀ r (hr : r < R), fN r = f ⟨r, hr⟩) :
      (∑ i : Fin R, f i) = ∑ r ∈ Finset.Ico 0 R, fN r := by
    have h1 : (∑ i : Fin R, f i) = ∑ i : Fin R, fN i.val :=
      Finset.sum_congr rfl (fun i _ => (hf i.val i.isLt).symm)
    rw [h1, Fin.sum_univ_eq_sum_range fN, Nat.Ico_zero_eq_range]
  have htotR : ∑ r ∈ Finset.Ico 0 R, bN r ≤ K := by
    rw [← hsum_eq b bN (fun r hr => dite_eq_left hr)]
    exact total
  have hsplit_tot : (∑ r ∈ Finset.Ico 0 i0, bN r) + bN i0 + (∑ r ∈ Finset.Ico (i0 + 1) R, bN r) =
      ∑ r ∈ Finset.Ico 0 R, bN r := by
    rw [← Finset.sum_Ico_succ_top (Nat.zero_le i0),
        Finset.sum_Ico_consecutive bN (Nat.zero_le (i0 + 1)) i₀.isLt]
  have hbp_le (r : ℕ) (hr : r < R) : bpN r ≤ bN r := by
    simp only [bpN, bN, dite_eq_left hr]; have := split ⟨r, hr⟩; omega
  have hbq_le (r : ℕ) (hr : r < R) : bqN r ≤ bN r := by
    simp only [bqN, bN, dite_eq_left hr]; have := split ⟨r, hr⟩; omega
  have hfin_i0 : (⟨i0, i₀.isLt⟩ : Fin R) = i₀ := Fin.ext rfl
  have hi0R : i0 < R := i₀.isLt
  have hdown (k : ℕ) (hk : k ≤ i0) :
      pN (i0 - k) + bpN (i0 - k) ≤ bpN i0 + ∑ r ∈ Finset.Ico (i0 - k) i0, bN r ∧
      ∑ r ∈ Finset.Ico (i0 - k) i0, aN r ≤ (bpN i0 + ∑ r ∈ Finset.Ico (i0 - k) i0, bN r) ^ 2 := by
    induction k with
    | zero =>
      simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, Nat.add_zero]
      have hp0' : pN i0 = 0 := by simp only [pN, dite_eq_left hi0R, hfin_i0, hp0]
      omega
    | succ k ih =>
      obtain ⟨ihp, iha⟩ := ih (by omega)
      let r := i0 - (k + 1)
      have hrlt : r < i0 := by omega
      have hrR : r < R := by omega
      have hsucc : r + 1 = i0 - k := by omega
      have hr1R : r + 1 < R := by omega
      have hpv : pN r ≤ pN (r + 1) + bpN (r + 1) := by
        simp only [pN, bpN, dite_eq_left hrR, dite_eq_left hr1R]
        exact pvert ⟨r, hrR⟩ ⟨r + 1, hr1R⟩ rfl
      rw [hsucc] at hpv
      have hsub_tot : bpN i0 + ∑ j ∈ Finset.Ico (i0 - k) i0, bN j ≤ K := by
        have hsub : Finset.Ico (i0 - k) i0 ⊆ Finset.Ico 0 i0 := Finset.Ico_subset_Ico_left (Nat.zero_le _)
        have hle : ∑ j ∈ Finset.Ico (i0 - k) i0, bN j ≤ ∑ j ∈ Finset.Ico 0 i0, bN j :=
          Finset.sum_le_sum_of_subset hsub
        have hbpi0 := hbp_le i0 i₀.isLt
        omega
      have hple : pN r ≤ bpN i0 + ∑ j ∈ Finset.Ico (i0 - k) i0, bN j := by omega
      have hsplit_ico : Finset.Ico r i0 = insert r (Finset.Ico (i0 - k) i0) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : r ∉ Finset.Ico (i0 - k) i0 := by simp [r]; omega
      have hsum_b : ∑ j ∈ Finset.Ico r i0, bN j = bN r + ∑ j ∈ Finset.Ico (i0 - k) i0, bN j := by
        rw [hsplit_ico, Finset.sum_insert hnotmem]
      have hsum_a : ∑ j ∈ Finset.Ico r i0, aN j = (∑ j ∈ Finset.Ico (i0 - k) i0, aN j) + aN r := by
        rw [hsplit_ico, Finset.sum_insert hnotmem, Nat.add_comm]
      have ha_r : aN r ≤ 2 * pN r + bN r := by
        simp only [aN, pN, bN, dite_eq_left hrR]; exact aper ⟨r, hrR⟩
      have hz_r : bN r = 0 → pN r < Mhalf → aN r = 0 := by
        simp only [aN, pN, bN, dite_eq_left hrR]; exact pzero ⟨r, hrR⟩
      have hbp_r := hbp_le r hrR
      refine ⟨?_, ?_⟩
      · change pN r + bpN r ≤ bpN i0 + ∑ j ∈ Finset.Ico r i0, bN j
        rw [hsum_b]; omega
      · change ∑ j ∈ Finset.Ico r i0, aN j ≤ (bpN i0 + ∑ j ∈ Finset.Ico r i0, bN j) ^ 2
        rw [hsum_a, hsum_b, show bpN i0 + (bN r + ∑ j ∈ Finset.Ico (i0 - k) i0, bN j) =
            (bpN i0 + ∑ j ∈ Finset.Ico (i0 - k) i0, bN j) + bN r by omega]
        exact layerCost ha_r hple hz_r (by omega) iha
  have hup (k : ℕ) (hk : i0 + k < R) :
      qN (i0 + k) + bqN (i0 + k) ≤ bqN i0 + ∑ r ∈ Finset.Ico (i0 + 1) (i0 + 1 + k), bN r ∧
      ∑ r ∈ Finset.Ico (i0 + 1) (i0 + 1 + k), aN r ≤
        (bqN i0 + ∑ r ∈ Finset.Ico (i0 + 1) (i0 + 1 + k), bN r) ^ 2 := by
    induction k with
    | zero =>
      simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty]
      have hq0' : qN i0 = 0 := by simp only [qN, dite_eq_left hi0R, hfin_i0, hq0]
      omega
    | succ k ih =>
      obtain ⟨ihq, iha⟩ := ih (by omega)
      let r := i0 + k + 1
      have hrR : r < R := by omega
      have hikR : i0 + k < R := by omega
      have hqv : qN r ≤ qN (i0 + k) + bqN (i0 + k) := by
        simp only [qN, bqN, dite_eq_left hrR, dite_eq_left hikR]
        exact qvert ⟨i0 + k, hikR⟩ ⟨r, hrR⟩ rfl
      have hsub_tot : bqN i0 + ∑ j ∈ Finset.Ico (i0 + 1) (i0 + 1 + k), bN j ≤ K := by
        have hsub : Finset.Ico (i0 + 1) (i0 + 1 + k) ⊆ Finset.Ico (i0 + 1) R :=
          Finset.Ico_subset_Ico_right (by omega)
        have hle : ∑ j ∈ Finset.Ico (i0 + 1) (i0 + 1 + k), bN j ≤ ∑ j ∈ Finset.Ico (i0 + 1) R, bN j :=
          Finset.sum_le_sum_of_subset hsub
        have hbqi0 := hbq_le i0 i₀.isLt
        omega
      have hqle : qN r ≤ bqN i0 + ∑ j ∈ Finset.Ico (i0 + 1) (i0 + 1 + k), bN j := by omega
      have hsum_b : ∑ j ∈ Finset.Ico (i0 + 1) (i0 + 1 + (k + 1)), bN j =
          (∑ j ∈ Finset.Ico (i0 + 1) (i0 + 1 + k), bN j) + bN r := by
        rw [show i0 + 1 + (k + 1) = (i0 + 1 + k) + 1 by omega,
            Finset.sum_Ico_succ_top (by omega : i0 + 1 ≤ i0 + 1 + k),
            show i0 + 1 + k = r by omega]
      have hsum_a : ∑ j ∈ Finset.Ico (i0 + 1) (i0 + 1 + (k + 1)), aN j =
          (∑ j ∈ Finset.Ico (i0 + 1) (i0 + 1 + k), aN j) + aN r := by
        rw [show i0 + 1 + (k + 1) = (i0 + 1 + k) + 1 by omega,
            Finset.sum_Ico_succ_top (by omega : i0 + 1 ≤ i0 + 1 + k),
            show i0 + 1 + k = r by omega]
      have ha_r : aN r ≤ 2 * qN r + bN r := by
        simp only [aN, qN, bN, dite_eq_left hrR]; exact aqer ⟨r, hrR⟩
      have hz_r : bN r = 0 → qN r < Mhalf → aN r = 0 := by
        simp only [aN, qN, bN, dite_eq_left hrR]; exact qzero ⟨r, hrR⟩
      have hbq_r := hbq_le r hrR
      refine ⟨?_, ?_⟩
      · change qN r + bqN r ≤ bqN i0 + ∑ j ∈ Finset.Ico (i0 + 1) (i0 + 1 + (k + 1)), bN j
        rw [hsum_b]; omega
      · change ∑ j ∈ Finset.Ico (i0 + 1) (i0 + 1 + (k + 1)), aN j ≤
            (bqN i0 + ∑ j ∈ Finset.Ico (i0 + 1) (i0 + 1 + (k + 1)), bN j) ^ 2
        rw [hsum_a, hsum_b, show bqN i0 + ((∑ j ∈ Finset.Ico (i0 + 1) (i0 + 1 + k), bN j) + bN r) =
            (bqN i0 + ∑ j ∈ Finset.Ico (i0 + 1) (i0 + 1 + k), bN j) + bN r by omega]
        exact layerCost ha_r hqle hz_r (by omega) iha
  have hd_final := (hdown i0 (le_refl i0)).2
  rw [Nat.sub_self] at hd_final
  have hu_final := (hup (R - 1 - i0) (by have := i₀.isLt; omega)).2
  rw [show i0 + 1 + (R - 1 - i0) = R by have := i₀.isLt; omega] at hu_final
  have hsplit_a : ∑ r ∈ Finset.Ico 0 R, aN r =
      (∑ r ∈ Finset.Ico 0 i0, aN r) + aN i0 + (∑ r ∈ Finset.Ico (i0 + 1) R, aN r) := by
    rw [← Finset.sum_Ico_succ_top (Nat.zero_le i0),
        Finset.sum_Ico_consecutive aN (Nat.zero_le (i0 + 1)) i₀.isLt]
  have ha0' : aN i0 = 0 := by simp only [aN, dite_eq_left hi0R, hfin_i0, ha0]
  have hbpq : bpN i0 + bqN i0 = bN i0 := by simp only [bpN, bqN, bN, dite_eq_left hi0R, hfin_i0, split i₀]
  have hcap : (bpN i0 + ∑ r ∈ Finset.Ico 0 i0, bN r) +
      (bqN i0 + ∑ r ∈ Finset.Ico (i0 + 1) R, bN r) ≤ K := by omega
  rw [hsum_eq a aN (fun r hr => dite_eq_left hr), hsplit_a, ha0', Nat.add_zero]
  exact joinSides hd_final hu_final hcap

private def east {M : ℕ} (hM : 0 < M) (c : Fin M) : Fin M :=
  ⟨(c.val + 1) % M, Nat.mod_lt _ hM⟩

private def west {M : ℕ} (hM : 0 < M) (c : Fin M) : Fin M :=
  ⟨(c.val + (M - 1)) % M, Nat.mod_lt _ hM⟩

private lemma east_inj {M : ℕ} (hM : 0 < M) : Function.Injective (east hM) := by
  intro x y h
  apply Fin.ext
  have hxy := congrArg Fin.val h
  dsimp [east] at hxy
  have hx := x.isLt; have hy := y.isLt
  by_cases hx' : x.val + 1 < M <;> by_cases hy' : y.val + 1 < M
  · rw [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at hxy; omega
  · have hyM : y.val + 1 = M := by omega
    rw [Nat.mod_eq_of_lt hx', hyM, Nat.mod_self] at hxy; omega
  · have hxM : x.val + 1 = M := by omega
    rw [hxM, Nat.mod_self, Nat.mod_eq_of_lt hy'] at hxy; omega
  · omega

private lemma east_west {M : ℕ} (hM : 0 < M) (c : Fin M) : east hM (west hM c) = c := by
  apply Fin.ext
  dsimp [east, west]
  have hc := c.isLt
  by_cases hc0 : c.val = 0
  · rw [hc0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M),
        show M - 1 + 1 = M by omega, Nat.mod_self]
  · have h1 : c.val + (M - 1) = M + (c.val - 1) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : c.val - 1 < M),
        show c.val - 1 + 1 = c.val by omega, Nat.mod_eq_of_lt hc]

private lemma west_inj {M : ℕ} (hM : 0 < M) : Function.Injective (west hM) := by
  intro x y h
  have := congrArg (east hM) h
  rwa [east_west hM, east_west hM] at this

private lemma west_east {M : ℕ} (hM : 0 < M) (c : Fin M) : west hM (east hM c) = c := by
  apply Fin.ext
  dsimp [east, west]
  have hc := c.isLt
  by_cases hc1 : c.val + 1 < M
  · rw [Nat.mod_eq_of_lt hc1]
    have h1 : c.val + 1 + (M - 1) = M + c.val := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hc]
  · have h2 : c.val + 1 = M := by omega
    rw [h2, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
    omega

private lemma east_iter {M : ℕ} (hM : 0 < M) (n : ℕ) (c : Fin M) :
    ((east hM)^[n] c).val = (c.val + n) % M := by
  induction n generalizing c with
  | zero => simp [Nat.mod_eq_of_lt c.isLt]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    dsimp [east]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 n]

private lemma east_reach {M : ℕ} (hM : 0 < M) (c d : Fin M) :
    ∃ n : Fin M, (east hM)^[n.val] c = d := by
  let k := (d.val + (M - c.val)) % M
  refine ⟨⟨k, Nat.mod_lt _ hM⟩, Fin.ext ?_⟩
  rw [east_iter hM]
  have hc := c.isLt; have hd := d.isLt
  rw [Nat.add_mod_mod]
  have : c.val + (d.val + (M - c.val)) = M + d.val := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hd]

private lemma west_iter_east_iter {M : ℕ} (hM : 0 < M) (n : ℕ) (c : Fin M) :
    (west hM)^[n] ((east hM)^[n] c) = c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, west_east]

private lemma west_reach {M : ℕ} (hM : 0 < M) (c d : Fin M) :
    ∃ n : Fin M, (west hM)^[n.val] c = d := by
  obtain ⟨n, hn⟩ := east_reach hM d c
  exact ⟨n, by rw [← hn, west_iter_east_iter]⟩

private theorem sideCount {M : ℕ} (S B P : Finset (Fin M)) (f : Fin M → Fin M)
    (inj : Function.Injective f) (flip : ∀ c, c ∉ P → f c ∈ P)
    (closed : ∀ c ∈ S, f c ∈ S ∪ B) :
    S.card ≤ 2 * (S ∩ P).card + B.card := by
  have sub : (S \ P).image f ⊆ (S ∩ P) ∪ B := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hs, hp⟩ := Finset.mem_sdiff.mp hc
    rcases Finset.mem_union.mp (closed c hs) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, flip _ hp⟩)
    · exact Finset.mem_union_right _ h
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ inj] at bound
  have parts := Finset.card_sdiff_add_card_inter S P
  omega

private theorem rowUniform {M : ℕ} (S B : Finset (Fin M)) (f : Fin M → Fin M)
    (reach : ∀ c d, ∃ n : Fin M, f^[n.val] c = d)
    (closed : ∀ c ∈ S, f c ∈ S ∪ B) (hB : B.card = 0) :
    S = ∅ ∨ S = Finset.univ := by
  rcases S.eq_empty_or_nonempty with h | ⟨c, hc⟩
  · exact Or.inl h
  right
  have step (x : Fin M) (hx : x ∈ S) : f x ∈ S := by
    simpa only [Finset.card_eq_zero.mp hB, Finset.union_empty] using closed x hx
  have steps (n : ℕ) : f^[n] c ∈ S := by
    induction n with
    | zero => exact hc
    | succ n ih => rw [Function.iterate_succ_apply']; exact step _ ih
  apply Finset.eq_univ_of_forall
  intro d
  obtain ⟨n, rfl⟩ := reach c d
  exact steps n.val

private theorem vertCount {M : ℕ} (S T B P : Finset (Fin M))
    (h : ∀ c ∈ P, c ∈ S → c ∈ T ∪ B) :
    (S ∩ P).card ≤ (T ∩ P).card + (B ∩ P).card := by
  apply le_trans (Finset.card_le_card (t := (T ∩ P) ∪ (B ∩ P)) ?_) (Finset.card_union_le _ _)
  intro c hc
  obtain ⟨hs, hp⟩ := Finset.mem_inter.mp hc
  rcases Finset.mem_union.mp (h c hp hs) with ht | hb
  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ht, hp⟩)
  · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hb, hp⟩)

private theorem emptyBound {R M K : ℕ} (hKM : K < M / 2) (S B : Fin R → Finset (Fin M))
    (P : Finset (Fin M)) (hp : P.card = M / 2) (hq : (Finset.univ \ P).card = M / 2)
    (f : Fin M → Fin M) (inj : Function.Injective f)
    (flip : ∀ c, f c ∈ P ↔ c ∉ P)
    (reach : ∀ c d, ∃ n : Fin M, f^[n.val] c = d)
    (hor : ∀ r c, c ∈ S r → f c ∈ S r ∪ B r)
    (down : ∀ (r t : Fin R), t.val = r.val + 1 →
      ∀ c ∈ P, c ∈ S r → c ∈ S t ∪ B t)
    (up : ∀ (r t : Fin R), t.val = r.val + 1 →
      ∀ c ∈ Finset.univ \ P, c ∈ S t → c ∈ S r ∪ B r)
    (zero : ∃ i, S i = ∅) (total : ∑ i, (B i).card ≤ K) :
    ∑ i, (S i).card ≤ K ^ 2 := by
  let Q := Finset.univ \ P
  have qc (c : Fin M) : c ∈ Q ↔ c ∉ P := by simp [Q]
  have split (i : Fin R) : (B i ∩ P).card + (B i ∩ Q).card = (B i).card := by
    have h : B i ∩ Q = B i \ P := by ext; simp [Q]
    rw [h, Nat.add_comm, Finset.card_sdiff_add_card_inter]
  apply numBound hKM (fun i => (S i).card) (fun i => (B i).card)
    (fun i => (S i ∩ P).card) (fun i => (S i ∩ Q).card)
    (fun i => (B i ∩ P).card) (fun i => (B i ∩ Q).card) split
  · intro i; exact sideCount _ _ _ _ inj (fun c => (flip c).mpr) (hor i)
  · intro i
    apply sideCount _ _ _ _ inj _ (hor i)
    intro c hn
    exact (qc _).mpr (fun hf => hn ((qc _).mpr ((flip c).mp hf)))
  · intro i hb hv
    rcases rowUniform (S i) (B i) f reach (hor i) hb with he | he
    · simp [he]
    · simp [he, hp] at hv
  · intro i hb hv
    rcases rowUniform (S i) (B i) f reach (hor i) hb with he | he
    · simp [he]
    · simp [he, Q, hq] at hv
  · exact fun i j hij => vertCount _ _ _ _ (down i j hij)
  · exact fun i j hij => vertCount _ _ _ _ (up i j hij)
  · obtain ⟨i, hi⟩ := zero; exact ⟨i, by simp [hi]⟩
  · exact total

private theorem rowSeparator {R M K : ℕ} (hM : 4 ≤ M) (hMeven : M % 2 = 0)
    (hKR : K < R) (hKM : K < M / 2)
    (A B U : Fin R → Finset (Fin M))
    (part : ∀ r c, c ∈ A r ∨ c ∈ B r ∨ c ∈ U r)
    (dis : ∀ r, Disjoint (A r) (U r))
    (hor : ∀ r c, c ∈ A r → east (by omega : 0 < M) c ∉ U r)
    (down : ∀ (r s : Fin R) (c : Fin M), s.val = r.val + 1 → c.val % 2 = 0 → c ∈ A r → c ∉ U s)
    (up : ∀ (r s : Fin R) (c : Fin M), s.val = r.val + 1 → c.val % 2 = 1 → c ∈ A s → c ∉ U r)
    (ha : K ^ 2 < ∑ r, (A r).card) (hu : K ^ 2 < ∑ r, (U r).card) :
    K + 1 ≤ ∑ r, (B r).card := by
  have hMpos : 0 < M := by omega
  by_contra! ht
  have total : ∑ i, (B i).card ≤ K := by omega
  obtain ⟨i, hi⟩ : ∃ i, (B i).card = 0 := by
    by_contra! hn
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin R)))
      (f := fun _ => 1) (g := fun i => (B i).card) (fun i _ => Nat.one_le_iff_ne_zero.mpr (hn i))
    simp at h
    omega
  let E := Finset.univ.filter (fun c : Fin M => c.val % 2 = 0)
  let O := Finset.univ \ E
  have hEcard : E.card = M / 2 := even_col_card hMpos hMeven
  have hOcard : O.card = M / 2 := odd_col_card hMpos hMeven
  have hOE : Finset.univ \ O = E := by ext x; simp [O]
  have hEcard' : (Finset.univ \ O).card = M / 2 := by rw [hOE]; exact hEcard
  have hmod2 (x : ℕ) : (x % M) % 2 = x % 2 := Nat.mod_mod_of_dvd x ⟨M / 2, by omega⟩
  have hflipE (c : Fin M) : east hMpos c ∈ E ↔ c ∉ E := by
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, east, hmod2]
    omega
  have hflipO (c : Fin M) : west hMpos c ∈ O ↔ c ∉ O := by
    simp only [O, E, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_not, west, hmod2]
    omega
  have ca (r : Fin R) (c : Fin M) (h : c ∉ U r) : c ∈ A r ∪ B r := by
    rcases part r c with h' | h' | h'
    · exact Finset.mem_union_left _ h'
    · exact Finset.mem_union_right _ h'
    · contradiction
  have cu (r : Fin R) (c : Fin M) (h : c ∉ A r) : c ∈ U r ∪ B r := by
    rcases part r c with h' | h' | h'
    · contradiction
    · exact Finset.mem_union_right _ h'
    · exact Finset.mem_union_left _ h'
  have ah (r c) (hc : c ∈ A r) := ca r _ (hor r c hc)
  rcases rowUniform (A i) (B i) (east hMpos) (east_reach hMpos) (ah i) hi with h | h
  · have bound := emptyBound hKM A B E hEcard hOcard (east hMpos) (east_inj hMpos) hflipE
      (east_reach hMpos) ah
      (fun r t rt c hc ha => ca _ _ (down r t c rt (by simpa [E] using hc) ha))
      (fun r t rt c hc ha => ca _ _ (up r t c rt (by simp [E] at hc; omega) ha))
      ⟨i, h⟩ total
    omega
  · have iu : U i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      exact Finset.disjoint_left.mp (dis i) (by simp [h]) hc
    have bound := emptyBound hKM U B O hOcard hEcard' (west hMpos) (west_inj hMpos) hflipO
      (west_reach hMpos)
      (fun r c hc => cu _ _ (fun ha => (hor r (west hMpos c) ha) (by rwa [east_west hMpos])))
      (fun r t rt c hc hu => cu _ _ (fun ha => up r t c rt (by simpa [O, E] using hc) ha hu))
      (fun r t rt c hc hu => cu _ _ (fun ha => down r t c rt (by simp [O, E] at hc; omega) ha hu))
      ⟨i, iu⟩ total
    omega

private def atCell {R M : ℕ} (r : Fin R) (c : Fin M) : Fin (R * M) :=
  finProdFinEquiv (r, c)

private lemma atCell_val {R M : ℕ} (r : Fin R) (c : Fin M) :
    (atCell r c).val = r.val * M + c.val := by
  simp [atCell, finProdFinEquiv]; ring

private def rowSlice {R M : ℕ} (S : Rows R M) (r : Fin R) : Finset (Fin M) :=
  Finset.univ.filter (fun c => atCell r c ∈ S)

private lemma rowSliceSum {R M : ℕ} (S : Rows R M) :
    (∑ r, (rowSlice S r).card) = S.card := by
  let f (i : Fin (R * M)) := if i ∈ S then 1 else 0
  have h : (∑ x : Fin R × Fin M, f (finProdFinEquiv x)) = ∑ i, f i :=
    Equiv.sum_comp (finProdFinEquiv (m := R) (n := M)) f
  rw [Fintype.sum_prod_type] at h
  simp [f, rowSlice, atCell] at h ⊢
  exact h

private lemma cellIncidence {R M : ℕ} (hM : 0 < M) :
    (∀ (r : Fin R) (c : Fin M), (atCell r (east hM c)).val ∈ supp (atCell r c)) ∧
    (∀ (r s : Fin R) (c : Fin M), s.val = r.val + 1 → c.val % 2 = 0 →
      (atCell s c).val ∈ supp (atCell r c)) ∧
    (∀ (r s : Fin R) (c : Fin M), s.val = r.val + 1 → c.val % 2 = 1 →
      (atCell r c).val ∈ supp (atCell s c)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r c
    apply Finset.mem_insert_of_mem
    have hv := atCell_val r c
    have hd : (atCell r c).val / M = r.val := by
      rw [hv, Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
    have hm : (atCell r c).val % M = c.val := by
      rw [hv, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
    have hres := east_mem_tail (atCell r c)
    dsimp [eastVal] at hres
    rw [hd, hm] at hres
    rwa [atCell_val r (east hM c)]
  · intro r s c hrs hpar
    apply Finset.mem_insert_of_mem
    have hv := atCell_val r c
    have hd : (atCell r c).val / M = r.val := by
      rw [hv, Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
    have hm : (atCell r c).val % M = c.val := by
      rw [hv, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
    have hres := up_mem_tail (atCell r c) (by rwa [hm]) (by rw [hd, ← hrs]; exact s.isLt)
    have hval : (atCell s c).val = (atCell r c).val + M := by
      rw [atCell_val, atCell_val, hrs, Nat.add_mul, Nat.one_mul]; omega
    rwa [hval]
  · intro r s c hrs hpar
    apply Finset.mem_insert_of_mem
    have hv := atCell_val s c
    have hd : (atCell s c).val / M = s.val := by
      rw [hv, Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
    have hm : (atCell s c).val % M = c.val := by
      rw [hv, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
    have hres := down_mem_tail (atCell s c) (by rwa [hm]) (by rw [hd, hrs]; omega)
    have hval : (atCell r c).val = (atCell s c).val - M := by
      rw [atCell_val, atCell_val, hrs, Nat.add_mul, Nat.one_mul]; omega
    rwa [hval]

private theorem duplicator_sound {F : List Cl} {w : ℕ} (Win : Cl → Prop)
    (h_empty : Win ∅)
    (h_down : ∀ {ρ' ρ : Cl}, ρ' ⊆ ρ → Win ρ → Win ρ')
    (h_init : ∀ {ρ : Cl} {D : Cl}, Win ρ → D ∈ F → ¬ ∀ l ∈ D, (l.1, !l.2) ∈ ρ)
    (h_ext : ∀ {ρ : Cl}, Win ρ → ρ.card ≤ w → ∀ x : ℕ, ∃ b : Bool, Win (insert (x, b) ρ)) :
    ¬ (∀ R : Cl → Prop, (∀ D ∈ F, R D) →
      (∀ (C1 C2 : Cl) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
        (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
          (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
        (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
        R (C1.erase (x, true) ∪ C2.erase (x, false))) →
      R ∅) := by
  intro hder
  let R : Cl → Prop := fun C => ∀ ρ : Cl, Win ρ → (∀ l ∈ C, (l.1, !l.2) ∈ ρ) → False
  apply hder R (fun D hD ρ hWin hfal => h_init hWin hD hfal) ?_ ∅ h_empty (fun _ hl => by simp at hl)
  intro C1 C2 x h1 h2 hx1 hx2 _ hcard ρ hWin hfal
  let C := C1.erase (x, true) ∪ C2.erase (x, false)
  change C.card ≤ w at hcard
  change ∀ l ∈ C, (l.1, !l.2) ∈ ρ at hfal
  let ρ₀ : Cl := C.image (fun l => (l.1, !l.2))
  have hsub : ρ₀ ⊆ ρ := by
    intro p hp
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hp
    exact hfal l hl
  have hWin0 : Win ρ₀ := h_down hsub hWin
  have hcard0 : ρ₀.card ≤ w := Finset.card_image_le.trans hcard
  obtain ⟨b, hWin'⟩ := h_ext hWin0 hcard0 x
  let ρ' := insert (x, b) ρ₀
  have hmem : ∀ l ∈ C, (l.1, !l.2) ∈ ρ' :=
    fun l hl => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hl)
  cases b
  · apply h1 ρ' hWin'
    intro l hl
    by_cases hlx : l = (x, true)
    · subst hlx; exact Finset.mem_insert_self _ _
    · exact hmem l (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hlx, hl⟩))
  · apply h2 ρ' hWin'
    intro l hl
    by_cases hlx : l = (x, false)
    · subst hlx; exact Finset.mem_insert_self _ _
    · exact hmem l (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hlx, hl⟩))

private def Win (R M s W : ℕ) (ρ : Cl) : Prop :=
  (∀ x : ℕ, ¬ ((x, true) ∈ ρ ∧ (x, false) ∈ ρ)) ∧
  ∀ S : Rows R M, S.card ≤ (W + 1) ^ 2 →
    ∃ a : ℕ → Bool, (∀ l ∈ ρ, a l.1 = l.2) ∧ units s a ∧ ∀ i ∈ S, rowOK a i

private theorem ring_lb (R M s W : ℕ) (hR : 2 ≤ R) (hM : 4 ≤ M) (hMeven : M % 2 = 0)
    (hs1 : 1 ≤ s) (hsM : s + 1 < M) (hWR : W + 1 < R) (hWM : 2 * (W + 1) < M)
    (hRM : 3 * (W + 1) ^ 2 + (W + 1) < R * M) :
    ¬ (∀ PropR : Cl → Prop,
      (∀ D ∈ (([{(0, true)}, {(s, false)}] : List Cl) ++
        (List.range (ringGraph R M).length).map (fun w =>
          (insert (w, false) (((ringGraph R M).getD w []).toFinset.image (fun y => (y, true))) : Cl)) ++
        (List.range (ringGraph R M).length).map (fun w =>
          (insert (w, true) (((ringGraph R M).getD w []).toFinset.image (fun y => (y, false))) : Cl))), PropR D) →
      (∀ (C1 C2 : Cl) (x : ℕ), PropR C1 → PropR C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
        (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
          (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
        (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ W →
        PropR (C1.erase (x, true) ∪ C2.erase (x, false))) →
      PropR ∅) := by
  let K := W + 1
  have hMpos : 0 < M := by omega
  have hKM : K < M / 2 := by dsimp [K]; omega
  have hHoleBound : K ^ 2 < (R - 1) * (M / 2) := by
    have h1 : K ≤ R - 1 := by dsimp [K]; omega
    have h2 : K + 1 ≤ M / 2 := by dsimp [K]; omega
    have hmul : K * (K + 1) ≤ (R - 1) * (M / 2) := Nat.mul_le_mul h1 h2
    have hpos : 0 < K := by dsimp [K]; omega
    calc K ^ 2 = K * K := by ring
      _ < K * (K + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hpos
      _ ≤ (R - 1) * (M / 2) := hmul
  apply duplicator_sound (Win R M s W)
  · refine ⟨fun x ⟨h, _⟩ => by simp at h, fun S hS => ?_⟩
    obtain ⟨a, ha⟩ := sourceModel hR hM hMeven hs1 hsM hHoleBound S hS
    exact ⟨a, fun _ hl => by simp at hl, ha⟩
  · intro ρ' ρ hsub ⟨hcon, hsat⟩
    refine ⟨fun x ⟨ht, hf⟩ => hcon x ⟨hsub ht, hsub hf⟩, fun S hS => ?_⟩
    obtain ⟨a, haρ, hau, haS⟩ := hsat S hS
    exact ⟨a, fun l hl => haρ l (hsub hl), hau, haS⟩
  · intro ρ D ⟨_, hwin_sat⟩ hD hfal
    have hgl : (ringGraph R M).length = R * M := by simp [ringGraph]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range, hgl] at hD
    rcases hD with ((h0 | hs) | ⟨w, hw, hcl⟩) | ⟨w, hw, hcl⟩
    · rw [h0] at hfal
      have hf : (0, false) ∈ ρ := hfal (0, true) (by simp)
      obtain ⟨a, haρ, hau, _⟩ := hwin_sat ∅ (by simp)
      have h1 := haρ _ hf
      have h2 := hau.1
      simp_all
    · rw [hs] at hfal
      have hf : (s, true) ∈ ρ := hfal (s, false) (by simp)
      obtain ⟨a, haρ, hau, _⟩ := hwin_sat ∅ (by simp)
      have h1 := haρ _ hf
      have h2 := hau.2
      simp_all
    · rw [← hcl] at hfal
      let i : Fin (R * M) := ⟨w, hw⟩
      have h1K : ({i} : Rows R M).card ≤ K ^ 2 := by simp [K]; nlinarith
      obtain ⟨a, haρ, _, haS⟩ := hwin_sat {i} h1K
      obtain ⟨y, hy, hey⟩ := haS i (by simp)
      have hw_false : (w, true) ∈ ρ := hfal (w, false) (Finset.mem_insert_self _ _)
      have hy_true : (y, false) ∈ ρ :=
        hfal (y, true) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy))
      have h1 := haρ _ hw_false
      have h2 := haρ _ hy_true
      change a y = a w at hey
      simp_all
    · rw [← hcl] at hfal
      let i : Fin (R * M) := ⟨w, hw⟩
      have h1K : ({i} : Rows R M).card ≤ K ^ 2 := by simp [K]; nlinarith
      obtain ⟨a, haρ, _, haS⟩ := hwin_sat {i} h1K
      obtain ⟨y, hy, hey⟩ := haS i (by simp)
      have hw_true : (w, false) ∈ ρ := hfal (w, true) (Finset.mem_insert_self _ _)
      have hy_false : (y, true) ∈ ρ :=
        hfal (y, false) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy))
      have h1 := haρ _ hw_true
      have h2 := haρ _ hy_false
      change a y = a w at hey
      simp_all
  · intro ρ ⟨hcon, hwin_sat⟩ hρcard x
    by_cases hex : (x, true) ∈ ρ ∨ (x, false) ∈ ρ
    · rcases hex with ht | hf
      · exact ⟨true, by rw [Finset.insert_eq_of_mem ht]; exact ⟨hcon, hwin_sat⟩⟩
      · exact ⟨false, by rw [Finset.insert_eq_of_mem hf]; exact ⟨hcon, hwin_sat⟩⟩
    · have hxt : (x, true) ∉ ρ := fun h => hex (Or.inl h)
      have hxf : (x, false) ∉ ρ := fun h => hex (Or.inr h)
      have hconT : ∀ z : ℕ, ¬ ((z, true) ∈ insert (x, true) ρ ∧ (z, false) ∈ insert (x, true) ρ) := by
        intro z ⟨h1, h2⟩
        simp only [Finset.mem_insert, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨rfl, _⟩ | h1
        · rcases h2 with ⟨_, hb⟩ | h2
          · exact absurd hb (by decide)
          · exact hxf h2
        · rcases h2 with ⟨rfl, hb⟩ | h2
          · exact absurd hb (by decide)
          · exact hcon z ⟨h1, h2⟩
      have hconF : ∀ z : ℕ, ¬ ((z, true) ∈ insert (x, false) ρ ∧ (z, false) ∈ insert (x, false) ρ) := by
        intro z ⟨h1, h2⟩
        simp only [Finset.mem_insert, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨_, hb⟩ | h1
        · exact absurd hb (by decide)
        · rcases h2 with ⟨rfl, _⟩ | h2
          · exact hxt h1
          · exact hcon z ⟨h1, h2⟩
      by_contra! hbad
      have hbadT : ∃ S1 : Rows R M, S1.card ≤ K ^ 2 ∧
          ∀ a : ℕ → Bool, (∀ l ∈ insert (x, true) ρ, a l.1 = l.2) → units s a →
            ¬ ∀ i ∈ S1, rowOK a i := by
        have h1 : ¬ Win R M s W (insert (x, true) ρ) := hbad true
        by_contra hnone
        apply h1
        refine ⟨hconT, fun S1 hS1 => ?_⟩
        by_contra hno
        exact hnone ⟨S1, hS1, fun a haρ hau haS => hno ⟨a, haρ, hau, haS⟩⟩
      have hbadF : ∃ S2 : Rows R M, S2.card ≤ K ^ 2 ∧
          ∀ a : ℕ → Bool, (∀ l ∈ insert (x, false) ρ, a l.1 = l.2) → units s a →
            ¬ ∀ i ∈ S2, rowOK a i := by
        have h1 : ¬ Win R M s W (insert (x, false) ρ) := hbad false
        by_contra hnone
        apply h1
        refine ⟨hconF, fun S2 hS2 => ?_⟩
        by_contra hno
        exact hnone ⟨S2, hS2, fun a haρ hau haS => hno ⟨a, haρ, hau, haS⟩⟩
      obtain ⟨S1, hS1, hnoT⟩ := hbadT
      obtain ⟨S2, hS2, hnoF⟩ := hbadF
      let S := S1 ∪ S2
      have hS_card : S.card ≤ 2 * K ^ 2 := (Finset.card_union_le S1 S2).trans (by omega)
      have hS_unsat : ¬ ∃ a : ℕ → Bool, (∀ l ∈ ρ, a l.1 = l.2) ∧ units s a ∧ ∀ i ∈ S, rowOK a i := by
        rintro ⟨a, haρ, hau, haS⟩
        cases hx : a x with
        | true =>
          apply hnoT a
          · intro l hl
            rcases Finset.mem_insert.mp hl with rfl | hl'
            · exact hx
            · exact haρ l hl'
          · exact hau
          · intro i hi; exact haS i (Finset.mem_union_left _ hi)
        | false =>
          apply hnoF a
          · intro l hl
            rcases Finset.mem_insert.mp hl with rfl | hl'
            · exact hx
            · exact haρ l hl'
          · exact hau
          · intro i hi; exact haS i (Finset.mem_union_right _ hi)
      classical
      let pool := S.powerset.filter (fun T =>
        ¬ ∃ a : ℕ → Bool, (∀ l ∈ ρ, a l.1 = l.2) ∧ units s a ∧ ∀ i ∈ T, rowOK a i)
      have hSin : S ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, hS_unsat⟩
      obtain ⟨U, hU, hmin⟩ := Finset.exists_min_image pool Finset.card ⟨S, hSin⟩
      have hU_unsat := (Finset.mem_filter.mp hU).2
      have hU_sub : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
      have hU_gt : K ^ 2 < U.card := by
        by_contra! hle
        exact hU_unsat (hwin_sat U hle)
      have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
      let P : Finset ℕ := {0, s} ∪ ρ.image Prod.fst
      have hP_card : P.card ≤ K + 1 := by
        have h1 := Finset.card_union_le ({0, s} : Finset ℕ) (ρ.image Prod.fst)
        have h2 : ({0, s} : Finset ℕ).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        have h3 : (ρ.image Prod.fst).card ≤ ρ.card := Finset.card_image_le
        dsimp [P, K]
        omega
      let Wset := U.biUnion supp
      have hpeel_fail : (Wset \ P).card < U.card := by
        by_contra! hpeel_ok
        obtain ⟨T, hTne, hTU, m, hm, hmate⟩ := peelRows U supp P hU_ne hpeel_ok
        have hUT_unsat : ¬ ∃ a : ℕ → Bool,
            (∀ l ∈ ρ, a l.1 = l.2) ∧ units s a ∧ ∀ i ∈ U \ T, rowOK a i := by
          rintro ⟨a, haρ, hau, haUT⟩
          obtain ⟨b, hfix, hgood⟩ := repair T (fun i : Fin (R * M) => i.val) tail
            (fun i _ => tail_nonempty i) m hm (fun i => (hmate i).1) a
          have hfixed (z : ℕ) (hz : z ∈ P) : b z = a z := hfix _ (by
            rintro ⟨i, rfl⟩; exact (hmate i).2.1 hz)
          have hkeepRow (j : Fin (R * M)) (hj : j ∈ U \ T) (y : ℕ) (hy : y ∈ supp j) :
              b y = a y := by
            apply hfix
            rintro ⟨i, rfl⟩; exact (hmate i).2.2 j hj hy
          apply hU_unsat
          refine ⟨b, ?_, ⟨?_, ?_⟩, ?_⟩
          · intro l hl
            exact (hfixed l.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl))).trans (haρ l hl)
          · exact (hfixed 0 (by simp [P])).trans hau.1
          · exact (hfixed s (by simp [P])).trans hau.2
          · intro j hj
            by_cases hjT : j ∈ T
            · exact hgood j hjT
            · have hj' := Finset.mem_sdiff.mpr ⟨hj, hjT⟩
              obtain ⟨y, hy, hey⟩ := haUT j hj'
              exact ⟨y, hy, (hkeepRow j hj' y (Finset.mem_insert_of_mem hy)).trans
                (hey.trans (hkeepRow j hj' j (Finset.mem_insert_self _ _)).symm)⟩
        have hUT_in : U \ T ∈ pool := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hU_sub), hUT_unsat⟩
        have hle := hmin _ hUT_in
        have hlt : (U \ T).card < U.card := by
          rw [Finset.card_sdiff_of_subset hTU]
          have := Finset.card_pos.mpr hTne
          have := Finset.card_le_card hTU
          omega
        omega
      let I : Rows R M := Finset.univ.filter (fun i => i.val ∈ Wset)
      let B := I \ U
      let O := Finset.univ \ I
      have hUI : U ⊆ I := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_insert_self _ _⟩⟩
      have hIW : I.card ≤ Wset.card := by
        rw [← Finset.card_image_of_injective I Fin.val_injective]
        apply Finset.card_le_card
        intro v hv
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp hj).2
      have hB : B.card + U.card = I.card := Finset.card_sdiff_add_card_eq_card hUI
      have hO : O.card + I.card = R * M := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
        simpa [O] using h
      have hWP := Finset.card_le_card_sdiff_add_card (s := Wset) (t := P)
      have hB_le : B.card ≤ K := by omega
      have hO_le : O.card ≤ K ^ 2 := by
        by_contra! hO_gt
        have avoid {v w : Fin (R * M)} (hv : v ∈ U) (hw : w.val ∈ supp v) : w ∉ O := by
          intro hwu
          exact (Finset.mem_sdiff.mp hwu).2 (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨v, hv, hw⟩⟩)
        have hinc := cellIncidence (R := R) (M := M) hMpos
        have hsep : K + 1 ≤ ∑ r, (rowSlice B r).card := by
          apply rowSeparator hM hMeven hWR hKM (rowSlice U) (rowSlice B) (rowSlice O)
          · intro r c
            simp only [rowSlice, Finset.mem_filter, Finset.mem_univ, true_and, B, O, Finset.mem_sdiff]
            tauto
          · intro r
            apply Finset.disjoint_left.mpr
            intro c hc ho
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ho).2).2 (hUI (Finset.mem_filter.mp hc).2)
          · intro r c hc ho
            exact avoid (Finset.mem_filter.mp hc).2 (hinc.1 r c) (Finset.mem_filter.mp ho).2
          · intro r s' c hrs hpar hc ho
            exact avoid (Finset.mem_filter.mp hc).2 (hinc.2.1 r s' c hrs hpar) (Finset.mem_filter.mp ho).2
          · intro r s' c hrs hpar hc ho
            exact avoid (Finset.mem_filter.mp hc).2 (hinc.2.2 r s' c hrs hpar) (Finset.mem_filter.mp ho).2
          · rwa [rowSliceSum]
          · rwa [rowSliceSum]
        rw [rowSliceSum] at hsep
        omega
      have hU_le : U.card ≤ 2 * K ^ 2 := (Finset.card_le_card hU_sub).trans hS_card
      dsimp [K] at *
      omega

end PEqualNP.Outside.L_lib_29599_aux

theorem PEqualNP.Outside.L_lib_29599 :
  let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
    ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
      (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
        (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
          (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
        (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
        R (C1.erase (x, true) ∪ C2.erase (x, false))) →
      R C
  let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
    ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))
  let Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
    (List.range (k * m)).map (fun v =>
      ((v / m) * m + (v % m + 1) % m) ::
        ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
         (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))
  ¬ Der (Cls (Ring 13 22) 0 11) 5 ∅ := by
  dsimp only
  exact PEqualNP.Outside.L_lib_29599_aux.ring_lb 13 22 11 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
