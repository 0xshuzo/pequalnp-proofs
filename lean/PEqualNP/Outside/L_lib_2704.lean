import Mathlib

namespace PEqualNP.Outside.L_lib_2704

namespace Previous

namespace Previous

namespace Rado

open Submodule Module

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W] {ι : Type*}

def un (A : ι → Finset W) (s : Finset ι) : Set W := ⋃ j ∈ s, (A j : Set W)

lemma un_finite (A : ι → Finset W) (s : Finset ι) : (un A s).Finite :=
  s.finite_toSet.biUnion fun j _ => (A j).finite_toSet

lemma un_insert [DecidableEq ι] (A : ι → Finset W) (i : ι) (s : Finset ι) :
    un A (insert i s) = (A i : Set W) ∪ un A s := by
  simp only [un, Finset.set_biUnion_insert]

lemma un_union [DecidableEq ι] (A : ι → Finset W) (s t : Finset ι) :
    un A (s ∪ t) = un A s ∪ un A t := by
  simp only [un, Finset.set_biUnion_union]

lemma un_mono (A : ι → Finset W) {s t : Finset ι} (h : s ⊆ t) : un A s ⊆ un A t :=
  Set.biUnion_subset_biUnion_left (fun _ hx => h hx)

lemma un_update_of_not_mem [DecidableEq ι] (A : ι → Finset W) (i : ι) (B : Finset W)
    (s : Finset ι) (h : i ∉ s) : un (Function.update A i B) s = un A s := by
  unfold un
  refine Set.iUnion₂_congr fun j hj => ?_
  rw [Function.update_of_ne (by rintro rfl; exact h hj)]

lemma un_update_of_mem [DecidableEq ι] (A : ι → Finset W) (i : ι) (B : Finset W)
    (s : Finset ι) (h : i ∈ s) :
    un (Function.update A i B) s = (B : Set W) ∪ un A (s.erase i) := by
  conv_lhs => rw [← Finset.insert_erase h]
  rw [un_insert, un_update_of_not_mem _ _ _ _ (Finset.notMem_erase i s),
    Function.update_self]

def Good (K : Type*) [Field K] [Module K W] (A : ι → Finset W) : Prop :=
  ∀ s : Finset ι, s.card ≤ finrank K (span K (un A s))

lemma finrank_span_mono {X Y : Set W} (hY : Y.Finite) (h : X ⊆ Y) :
    finrank K (span K X) ≤ finrank K (span K Y) := by
  haveI := FiniteDimensional.span_of_finite K hY
  exact Submodule.finrank_mono (span_mono h)

lemma bad_erase [DecidableEq ι] [DecidableEq W] (A : ι → Finset W) (hA : Good K A) (i : ι)
    (c : W) (h : ¬ Good K (Function.update A i ((A i).erase c))) :
    ∃ t : Finset ι, i ∉ t ∧
      finrank K (span K ((((A i).erase c : Finset W) : Set W) ∪ un A t)) ≤ t.card := by
  simp only [Good, not_forall, not_le] at h
  obtain ⟨s, hs⟩ := h
  by_cases hi : i ∈ s
  · refine ⟨s.erase i, Finset.notMem_erase i s, ?_⟩
    rw [un_update_of_mem _ _ _ _ hi] at hs
    have := Finset.card_erase_add_one hi
    omega
  · rw [un_update_of_not_mem _ _ _ _ hi] at hs
    exact absurd (hA s) (not_le.mpr hs)

lemma erase_good [DecidableEq ι] [DecidableEq W] (A : ι → Finset W) (hA : Good K A) (i : ι)
    {a b : W} (ha : a ∈ A i) (hb : b ∈ A i) (hab : a ≠ b) :
    Good K (Function.update A i ((A i).erase a)) ∨
      Good K (Function.update A i ((A i).erase b)) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨t1, hi1, h1⟩ := bad_erase A hA i a hcon.1
  obtain ⟨t2, hi2, h2⟩ := bad_erase A hA i b hcon.2
  set X : Set W := (((A i).erase a : Finset W) : Set W) ∪ un A t1 with hX
  set Y : Set W := (((A i).erase b : Finset W) : Set W) ∪ un A t2 with hY
  have hXf : X.Finite := ((A i).erase a).finite_toSet.union (un_finite A t1)
  have hYf : Y.Finite := ((A i).erase b).finite_toSet.union (un_finite A t2)
  haveI : FiniteDimensional K (span K X) := FiniteDimensional.span_of_finite K hXf
  haveI : FiniteDimensional K (span K Y) := FiniteDimensional.span_of_finite K hYf
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (span K X) (span K Y)

  have hU : un A (insert i (t1 ∪ t2)) ⊆ X ∪ Y := by
    rw [un_insert, un_union]
    intro x hx
    rcases hx with hx | hx | hx
    · by_cases hxa : x = a
      · subst hxa
        exact Or.inr (Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hab, ha⟩)))
      · exact Or.inl (Or.inl (by simp [Finset.mem_erase, hxa, hx]))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr (Or.inr hx)
  have hi12 : i ∉ t1 ∪ t2 := by simp [hi1, hi2]
  have hcardU := hA (insert i (t1 ∪ t2))
  rw [Finset.card_insert_of_notMem hi12] at hcardU
  have hsup : finrank K (span K (un A (insert i (t1 ∪ t2)))) ≤ finrank K ↥(span K X ⊔ span K Y) := by
    rw [← Submodule.span_union]
    exact finrank_span_mono (hXf.union hYf) hU

  have hinf : finrank K (span K (un A (t1 ∩ t2))) ≤ finrank K ↥(span K X ⊓ span K Y) := by
    haveI : FiniteDimensional K ↥(span K X ⊓ span K Y) :=
      Submodule.finiteDimensional_inf_left _ _
    refine Submodule.finrank_mono (le_inf (span_mono ?_) (span_mono ?_))
    · exact (un_mono A Finset.inter_subset_left).trans Set.subset_union_right
    · exact (un_mono A Finset.inter_subset_right).trans Set.subset_union_right
  have hcardI := hA (t1 ∩ t2)
  have hc := Finset.card_union_add_card_inter t1 t2
  omega

theorem rado_aux [Fintype ι] [DecidableEq ι] [DecidableEq W] :
    ∀ n : ℕ, ∀ A : ι → Finset W, ∑ j, (A j).card = n → Good K A →
      ∃ f : ι → W, (∀ j, f j ∈ A j) ∧ LinearIndependent K f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn hA
  by_cases hbig : ∃ i, 1 < (A i).card
  · obtain ⟨i, hi⟩ := hbig
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hi
    have key : ∃ c ∈ A i, Good K (Function.update A i ((A i).erase c)) := by
      rcases erase_good A hA i ha hb hab with h | h
      · exact ⟨a, ha, h⟩
      · exact ⟨b, hb, h⟩
    obtain ⟨c, hc, hgood⟩ := key
    set A' := Function.update A i ((A i).erase c) with hA'
    have hlt : ∑ j, (A' j).card < n := by
      rw [← hn]
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
      · by_cases hj : j = i
        · subst hj; simp only [hA', Function.update_self]
          exact Finset.card_erase_le
        · simp only [hA', Function.update_of_ne hj, le_refl]
      · simp only [hA', Function.update_self]
        exact Finset.card_erase_lt_of_mem hc
    obtain ⟨f, hf, hli⟩ := ih _ hlt A' rfl hgood
    refine ⟨f, fun j => ?_, hli⟩
    have := hf j
    by_cases hj : j = i
    · subst hj; simp only [hA', Function.update_self] at this
      exact Finset.mem_of_mem_erase this
    · simpa only [hA', Function.update_of_ne hj] using this
  · push_neg at hbig
    have hone : ∀ j, ∃ v, A j = {v} := by
      intro j
      refine Finset.card_eq_one.mp (le_antisymm (hbig j) ?_)
      have h1 := hA {j}
      have hunj : un A {j} = (A j : Set W) := by simp [un]
      rw [hunj, Finset.card_singleton] at h1
      rw [Nat.one_le_iff_ne_zero] at h1 ⊢
      intro h0
      rw [Finset.card_eq_zero] at h0
      apply h1
      simp [h0]
    choose f hf using hone
    refine ⟨f, fun j => by simp [hf j], ?_⟩
    rw [linearIndependent_iff_card_le_finrank_span]
    have h := hA Finset.univ
    have hr : un A Finset.univ = Set.range f := by
      ext x; simp [un, hf, eq_comm]
    rw [hr, Finset.card_univ] at h
    exact h

end Rado

def availableRows {K : Type} {n k : ℕ}
    (A : Bool → Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) K) (X : Finset (Fin k)) :
    Set ((Fin n ⊕ Fin k) → K) :=
  {w | (∃ i : Fin n, w = A false (.inl i)) ∨ ∃ j ∈ X, ∃ b : Bool, w = A b (.inr j)}

theorem all_cuts_lower {K : Type} [Field K] {n r k : ℕ} (hr : r ≤ n)
    (A : Bool → Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) K)
    (realize : ∀ x : Fin n → Bool,
      (Finset.univ.filter (fun i => x i = true)).card = r →
      ∃ y : Fin k → Bool, Matrix.det (fun i j => A (Sum.elim x y i) i j) ≠ 0)
    (X : Finset (Fin k)) :
    n + X.card ≤ Module.finrank K (Submodule.span K (availableRows A X)) + r := by
  classical
  obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := r) (by simpa using hr)
  let x : Fin n → Bool := fun i => decide (i ∈ T)
  have hcount : (Finset.univ.filter (fun i => x i = true)).card = r := by
    simpa [x] using hT
  obtain ⟨y, hy⟩ := realize x hcount
  let B : Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) K := fun i j => A (Sum.elim x y i) i j
  have hB : LinearIndependent K B := Matrix.linearIndependent_rows_of_det_ne_zero hy
  let embed : (↥(Tᶜ) ⊕ ↥X) → (Fin n ⊕ Fin k) := Sum.map Subtype.val Subtype.val
  have embed_inj : Function.Injective embed := Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
  have hLI := hB.comp embed embed_inj
  have inclusion : Set.range (B ∘ embed) ⊆ availableRows A X := by
    rintro w ⟨v, rfl⟩
    rcases v with i | j
    · left
      refine ⟨i.val, ?_⟩
      have hi : i.val ∉ T := Finset.mem_compl.mp i.property
      simp [B, embed, x, hi]
    · exact Or.inr ⟨j.val, j.property, y j.val, rfl⟩
  have bound := Submodule.finrank_mono (Submodule.span_mono (R := K) inclusion)
  rw [finrank_span_eq_card hLI] at bound
  have b : n - r + X.card ≤ Module.finrank K (Submodule.span K (availableRows A X)) := by
    simpa [Fintype.card_sum, Finset.card_compl, hT] using bound
  omega

open Module Submodule
open Rado

variable {K E I : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
private abbrev Pad (K : Type*) (d : ℕ) := Fin d → K

private noncomputable def padded (A : I → Finset E) (d : ℕ) (i : I) : Finset (E × Pad K d) := by
  classical
  exact ((A i).image (fun v => (v,0))) ∪
    (Finset.univ.image fun j : Fin d => ((0 : E), Pi.basisFun K (Fin d) j))

private theorem prod_top_rank (P : Submodule K E) (d : ℕ) :
    finrank K (P.prod (⊤ : Submodule K (Pad K d))) = finrank K P + d := by
  rw [(P.prodEquiv _).finrank_eq, Module.finrank_prod, finrank_top, Module.finrank_fin_fun]

private theorem padded_rank (A : I → Finset E) (d : ℕ) {s : Finset I} (hs : s.Nonempty) :
    finrank K (span K (un A s)) + d ≤ finrank K (span K (un (padded (K := K) A d) s)) := by
  classical
  let P := span K (un A s)
  let Q := span K (un (padded (K := K) A d) s)
  have hinl : P ≤ Q.comap (LinearMap.inl K E (Pad K d)) := by
    apply span_le.mpr
    intro x hx
    obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp hx
    apply subset_span
    apply Set.mem_iUnion₂.mpr
    exact ⟨i,hi,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,hxi,rfl⟩)⟩
  have hinr : (⊤ : Submodule K (Pad K d)) ≤ Q.comap (LinearMap.inr K E (Pad K d)) := by
    rw [← (Pi.basisFun K (Fin d)).span_eq]
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨i,hi⟩ := hs
    apply subset_span
    apply Set.mem_iUnion₂.mpr
    exact ⟨i,hi,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)⟩
  have hle : P.prod (⊤ : Submodule K (Pad K d)) ≤ Q := by
    rintro ⟨x,y⟩ h
    have hx : (x,(0 : Pad K d)) ∈ Q := hinl (Submodule.mem_prod.mp h).1
    have hy : ((0 : E),y) ∈ Q := hinr (Submodule.mem_top)
    simpa using Q.add_mem hx hy
  rw [← prod_top_rank (K := K) (span K (un A s)) d]
  exact Submodule.finrank_mono hle

theorem transversal_deficit [Fintype I] (A : I → Finset E) (hne : ∀ i, (A i).Nonempty) (p : ℕ)
    (h : ∀ v : I → E, (∀ i, v i ∈ A i) → finrank K (span K (Set.range v)) ≤ p) :
    ∃ s : Finset I, finrank K (span K (un A s)) + (Fintype.card I - s.card) ≤ p := by
  classical
  by_cases hp : Fintype.card I ≤ p
  · have hempty : un A (∅ : Finset I) = ∅ := by ext v; simp [un]
    refine ⟨∅, ?_⟩
    rw [hempty,Submodule.span_empty,finrank_bot]
    simpa using hp
  by_contra! hn
  let d := Fintype.card I - (p+1)
  have good : Good K (padded (K := K) A d) := by
    intro s
    by_cases hs : s.Nonempty
    · have hdim := padded_rank (K := K) A d hs
      have hh := hn s
      have hc := Finset.card_le_univ s
      change s.card ≤ finrank K (span K (un (padded (K := K) A d) s))
      dsimp [d] at hdim ⊢
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  obtain ⟨v,hv,hli⟩ := rado_aux _ _ rfl good
  have exists_rep (i : I) : ∃ x ∈ A i, (v i).1 = x ∨ (v i).1 = 0 := by
    rcases Finset.mem_union.mp (hv i) with horig | hdummy
    · obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp horig
      exact ⟨x,hx,Or.inl (congrArg Prod.fst eq.symm)⟩
    · obtain ⟨_,_,eq⟩ := Finset.mem_image.mp hdummy
      obtain ⟨x,hx⟩ := hne i
      exact ⟨x,hx,Or.inr (congrArg Prod.fst eq.symm)⟩
  choose u hu hvu using exists_rep
  let P := span K (Set.range u)
  have hle : span K (Set.range v) ≤ P.prod (⊤ : Submodule K (Pad K d)) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine Submodule.mem_prod.mpr ⟨?_,Submodule.mem_top⟩
    rcases hvu i with he | he
    · rw [he]
      exact subset_span (Set.mem_range_self i)
    · rw [he]
      exact P.zero_mem
  have hr := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli, prod_top_rank] at hr
  have hp' := h u hu
  change finrank K P ≤ p at hp'
  dsimp [d] at hr
  omega

theorem minor_of_identity_off {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (B : Matrix I I K) (e : J ↪ I)
    (hout : ∀ i, i ∉ Set.range e → B i = (1 : Matrix I I K) i) :
    B.det = (B.submatrix e e).det := by
  classical
  let p := fun i : I => i ∈ Set.range e
  have off (i) (hi : ¬ p i) (j) (hj : p j) : B i j = 0 := by
    have hne : i ≠ j := fun h => hi (h ▸ hj)
    rw [congrFun (hout i hi) j, Matrix.one_apply_ne hne]
  have identity : Matrix.toSquareBlockProp B (fun i => ¬ p i) = 1 := by
    ext i j
    change B i.val j.val = _
    rw [congrFun (hout i.val i.property) j.val]
    simp [Matrix.one_apply, Subtype.ext_iff]
  rw [Matrix.twoBlockTriangular_det B p off, identity, Matrix.det_one, mul_one]
  let : Fintype {i // p i} := Subtype.fintype p
  let f : J ≃ {i // p i} := Equiv.ofInjective e e.injective
  exact (Matrix.det_submatrix_equiv_self f (Matrix.toSquareBlockProp B p)).symm

noncomputable def patch {K I : Type*} [Field K] [DecidableEq I] (D : Matrix I I K)
    (s : Finset I) : Matrix I I K := fun i => if i ∈ s then D i else (1 : Matrix I I K) i

theorem det_patch_image {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (D : Matrix I I K) (e : J ↪ I) :
    (patch D (Finset.univ.image e)).det = (D.submatrix e e).det := by
  classical
  rw [minor_of_identity_off _ e]
  · congr 1
    ext i j
    simp [Matrix.submatrix, patch]
  · intro i hi
    have hout : i ∉ Finset.univ.image e := by
      intro h
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
      exact hi ⟨j,hj⟩
    exact ite_eq_right_iff.mpr (fun h => (hout h).elim)

theorem det_patch_singleton {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (D : Matrix I I K) (i : I) : (patch D {i}).det = D i i := by
  classical
  let e : Fin 1 ↪ I := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  have h := det_patch_image D e
  have hset : Finset.univ.image e = {i} := by
    ext j
    simp [e, eq_comm]
    exact eq_comm
  rw [hset] at h
  exact h.trans (Matrix.det_unique _)

theorem det_patch_pair {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (D : Matrix I I K) {i j : I} (hij : i ≠ j) :
    (patch D {i,j}).det = D i i * D j j - D i j * D j i := by
  classical
  let e : Fin 2 ↪ I := ⟨![i,j], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩
  have h := det_patch_image D e
  have hset : Finset.univ.image e = {i,j} := by
    ext v
    simp [Finset.mem_image, Fin.exists_fin_two, e, eq_comm]
    change (v = i ∨ v = j) ↔ i = v ∨ j = v
    grind
  rw [hset, Matrix.det_fin_two] at h
  exact h

theorem det_patch_triple {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (D : Matrix I I K) {i j l : I} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hi : D i i = 0) (hj : D j j = 0) (hl : D l l = 0) :
    (patch D {i,j,l}).det = D i j * D j l * D l i + D i l * D j i * D l j := by
  classical
  let e : Fin 3 ↪ I := ⟨![i,j,l], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩
  have h := det_patch_image D e
  have hset : Finset.univ.image e = {i,j,l} := by
    ext v
    simp [Finset.mem_image, Fin.exists_fin_succ, e, eq_comm]
    change (v = i ∨ v = j ∨ v = l) ↔ i = v ∨ j = v ∨ l = v
    grind
  rw [hset, Matrix.det_fin_three] at h
  change _ = D i i * D j j * D l l - D i i * D j l * D l j
    - D i j * D j i * D l l + D i j * D j l * D l i
    + D i l * D j i * D l j - D i l * D j j * D l i at h
  simpa only [hi, hj, hl, zero_mul, mul_zero, sub_zero, zero_add] using h

theorem same_shore_entry {K : Type*} [Field K]
    (u v a b c d : K) (hu : u*v = 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0)
    (hthree : u*b*c + a*v*d = 0) : u = 0 ∧ v = 0 := by
  rcases mul_eq_zero.mp hu with h | h
  · refine ⟨h, ?_⟩
    simpa [h, ha, hd] using hthree
  · refine ⟨?_, h⟩
    simpa [h, hb, hc] using hthree

theorem zero_square_on_selected {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (D : Matrix I I K) (T : Finset I) (l : I) (hl : l ∉ T)
    (one : ∀ i ∈ insert l T, (patch D {i}).det = 0)
    (two : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (patch D {i,j}).det = 0)
    (swap : ∀ i ∈ T, (patch D {i,l}).det ≠ 0)
    (three : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (patch D {i,j,l}).det = 0) :
    ∀ i ∈ T, ∀ j ∈ T, D i j = 0 := by
  classical
  have diag (i) (h : i ∈ insert l T) : D i i = 0 := by
    simpa only [det_patch_singleton] using one i h
  have dl := diag l (Finset.mem_insert_self _ _)
  have di (i) (h : i ∈ T) := diag i (Finset.mem_insert_of_mem h)
  have ne (i) (h : i ∈ T) : i ≠ l := fun eq => hl (eq ▸ h)
  have cross (i) (h : i ∈ T) : D i l ≠ 0 ∧ D l i ≠ 0 := by
    have hpair := swap i h
    rw [det_patch_pair D (ne i h), di i h, zero_mul, zero_sub, neg_ne_zero] at hpair
    exact mul_ne_zero_iff.mp hpair
  intro i hi j hj
  by_cases hij : i = j
  · exact hij ▸ di i hi
  have pi := two i hi j hj hij
  rw [det_patch_pair D hij, di i hi, zero_mul, zero_sub, neg_eq_zero] at pi
  have t := three i hi j hj hij
  rw [det_patch_triple D hij (ne i hi) (ne j hj) (di i hi) (di j hj) dl] at t
  have p := same_shore_entry (D i j) (D j i) (D i l) (D j l) (D l i) (D l j) pi
    (cross i hi).1 (cross j hj).1 (cross i hi).2 (cross j hj).2 t
  exact p.1

open scoped symmDiff

theorem equal_weight_iff {I : Type*} [DecidableEq I] (T s : Finset I) :
    (T ∆ s).card = T.card ↔ s.card = 2 * (s.filter (· ∈ T)).card := by
  have d : Disjoint (T \ s) (s \ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro i ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  have h₁ := Finset.card_sdiff_add_card_inter T s
  have h₂ := Finset.card_sdiff_add_card_inter s T
  rw [Finset.inter_comm T s] at h₁
  have f : s.filter (· ∈ T) = s ∩ T := by ext i; simp
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint d, f]
  omega

theorem uniform_rank_drop {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (D : Matrix I I K) (T V : Finset I) (htv : T ⊆ V) (l : I) (hlv : l ∈ V) (hl : l ∉ T)
    (support : ∀ s ⊆ V, (patch D s).det ≠ 0 ↔ (T ∆ s).card = T.card) :
    (patch D T).rank + T.card ≤ Fintype.card I := by
  classical
  have bal (s : Finset I) (hs : s ⊆ V) := (support s hs).trans (equal_weight_iff T s)
  have wit (i) (hi : i ∈ T) : i ≠ l := fun eq => hl (eq ▸ hi)
  have sq : ∀ i ∈ T, ∀ j ∈ T, D i j = 0 := by
    apply zero_square_on_selected D T l hl
    · intro i hi
      have hiv : i ∈ V := (Finset.mem_insert.mp hi).elim (fun eq => eq ▸ hlv) (fun p => htv p)
      by_contra ne
      have q := (bal {i} (by simpa using hiv)).mp ne
      rw [Finset.card_singleton] at q
      omega
    · intro i hi j hj hij
      by_contra ne
      have q := (bal {i,j} (by simp [Finset.insert_subset_iff, htv hi, htv hj])).mp ne
      simp [Finset.filter_insert,Finset.filter_singleton,hi,hj,hij] at q
    · intro i hi
      apply (bal {i,l} (by simp [Finset.insert_subset_iff,htv hi,hlv])).mpr
      simp [Finset.filter_insert,Finset.filter_singleton,hi,hl,wit i hi]
    · intro i hi j hj hij
      by_contra ne
      have q := (bal {i,j,l} (by simp [Finset.insert_subset_iff,htv hi,htv hj,hlv])).mp ne
      simp only [Finset.card_insert_of_notMem (show i ∉ ({j,l} : Finset I) by simp [hij,wit i hi]), Finset.card_pair (wit j hj)] at q
      omega
  have z (i) (hi : i ∈ T) : (patch D T).transpose.row i = 0 := by
    funext j
    change (patch D T) j i = 0
    by_cases hj : j ∈ T
    · simpa [patch,hj] using sq j hj i hi
    · have hne : j ≠ i := fun e => hj (e ▸ hi)
      simp [patch,hj,hne]
  have bound := (patch D T).transpose.rank_le_card_of_support_subset Tᶜ (by
    intro i h
    exact Finset.mem_compl.mpr (fun hi => h (z i hi)))
  rw [Matrix.rank_transpose,Finset.card_compl] at bound
  have hcard := Finset.card_le_univ T
  omega

def chooseRows {K I : Type*} [DecidableEq I] (F G : Matrix I I K) (s : Finset I) :
    Matrix I I K := fun i => if i ∈ s then G i else F i

theorem slice_rank_bound {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (F G : Matrix I I K) (T V : Finset I) (htv : T ⊆ V) (l : I) (hlv : l ∈ V) (hl : l ∉ T)
    (slice : ∀ s ⊆ V, (chooseRows F G s).det ≠ 0 ↔ s.card = T.card) :
    F.rank + T.card ≤ Fintype.card I := by
  classical
  let C := chooseRows F G T
  let O := chooseRows G F T
  have hC : IsUnit C.det := isUnit_iff_ne_zero.mpr ((slice T htv).mpr rfl)
  have hI : C⁻¹.det ≠ 0 := (C.isUnit_nonsing_inv_det hC).ne_zero
  let D := O * C⁻¹
  have mulrow (M N Z : Matrix I I K) (i : I) (he : M i = N i) : (M * Z) i = (N * Z) i := by
    funext j
    simp only [Matrix.mul_apply]
    simp_rw [show ∀ k, M i k = N i k from fun k => congrFun he k]
  have normalize (s : Finset I) : patch D s = chooseRows F G (T ∆ s) * C⁻¹ := by
    funext i
    by_cases hs : i ∈ s
    · have ho : O i = chooseRows F G (T ∆ s) i := by
        by_cases ht : i ∈ T <;> simp [O,chooseRows,Finset.mem_symmDiff,hs,ht]
      simpa [patch,hs,D] using mulrow O (chooseRows F G (T ∆ s)) C⁻¹ i ho
    · have hc : C i = chooseRows F G (T ∆ s) i := by
        by_cases ht : i ∈ T <;> simp [C,chooseRows,Finset.mem_symmDiff,hs,ht]
      simpa [patch,hs,C.mul_nonsing_inv hC] using mulrow C (chooseRows F G (T ∆ s)) C⁻¹ i hc
  have hsupport (s : Finset I) (hs : s ⊆ V) :
      (patch D s).det ≠ 0 ↔ (T ∆ s).card = T.card := by
    have hsub : T ∆ s ⊆ V := by
      intro i hi
      exact (Finset.mem_symmDiff.mp hi).elim (fun p => htv p.1) (fun p => hs p.1)
    rw [normalize,Matrix.det_mul]
    simpa only [ne_eq, mul_eq_zero, hI, or_false] using slice (T ∆ s) hsub
  have bound := uniform_rank_drop D T V htv l hlv hl hsupport
  have emp : chooseRows F G ∅ = F := by funext i; simp [chooseRows]
  rw [normalize T, symmDiff_self, Finset.bot_eq_empty, emp, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hI] at bound
  exact bound

theorem simultaneous_scalar {K J : Type*} [Field K] [Infinite K] [Fintype J]
    (a b : J → K) :
    ∃ t : K, ∀ j : J, a j + t * b j ≠ 0 ↔ a j ≠ 0 ∨ b j ≠ 0 := by
  classical
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (Finset.univ.image (fun j => -(a j) / b j))
  refine ⟨t, fun j => ?_⟩
  by_cases hb : b j = 0
  · simp [hb]
  · have hn : t ≠ -(a j) / b j := fun h => ht (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h.symm⟩)
    have hne : a j + t * b j ≠ 0 := by
      intro h
      apply hn
      apply (eq_div_iff hb).2
      linear_combination h
    simp [hb,hne]

theorem simultaneous_multiaffine {K J : Type*} [Field K] [Infinite K] [Fintype J]
    (k : ℕ) (f : (Fin k → K) → J → K)
    (h : ∀ j x (i : Fin k) (t : K),
      f (Function.update x i t) j =
        f (Function.update x i 0) j + t *
          (f (Function.update x i 1) j - f (Function.update x i 0) j)) :
    ∃ z : Fin k → K, ∀ j : J, f z j ≠ 0 ↔
      ∃ y : Fin k → Bool, f (fun i => if y i then 1 else 0) j ≠ 0 := by
  classical
  induction k generalizing J with
  | zero =>
    refine ⟨0,fun j => ⟨fun h => ⟨fun _ => false, ?_⟩, ?_⟩⟩
    · change f (fun _ => (0 : K)) j ≠ 0
      exact h
    · rintro ⟨y,hy⟩
      rwa [Subsingleton.elim (fun i => if y i then (1 : K) else 0) (0 : Fin 0 → K)] at hy
  | succ k ih =>
    let g (z : Fin k → K) (j : J × Bool) := f (Fin.cons (if j.2 then 1 else 0) z) j.1
    have hcons (a : K) (x : Fin k → K) (i : Fin k) (t : K) :
        (Fin.cons a (Function.update x i t) : Fin (k+1) → K) = Function.update (Fin.cons a x : Fin (k+1) → K) i.succ t := by
      funext v
      refine Fin.cases (by simp [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]) (fun u => ?_) v
      by_cases hu : u = i <;> simp [hu]
    have hg (j : J × Bool) (x : Fin k → K) (i : Fin k) (t : K) :
        g (Function.update x i t) j = g (Function.update x i 0) j
          + t * (g (Function.update x i 1) j - g (Function.update x i 0) j) := by
      simpa only [g,hcons] using h j.1 (Fin.cons (if j.2 then 1 else 0) x) i.succ t
    obtain ⟨z,hz⟩ := ih g hg
    let a (j : J) := g z (j,false)
    let b (j : J) := g z (j,true)
    obtain ⟨t,ht⟩ := simultaneous_scalar a (fun j => b j - a j)
    have hzero (z : Fin k → K) (c t : K) :
        Function.update (Fin.cons c z : Fin (k+1) → K) 0 t = Fin.cons t z := by
      funext v
      exact Fin.cases (by simp) (fun i => by simp) v
    refine ⟨Fin.cons t z, fun j => ?_⟩
    have mix : f (Fin.cons t z) j = a j + t * (b j-a j) := by
      simpa only [a,b,g,hzero, Bool.false_eq_true, ite_false, ite_true] using
        h j (Fin.cons 0 z) 0 t
    have hab : a j ≠ 0 ∨ b j-a j ≠ 0 ↔ a j ≠ 0 ∨ b j ≠ 0 := by
      by_cases ha : a j = 0 <;> simp [ha]
    rw [mix,ht,hab]
    change (g z (j,false) ≠ 0 ∨ g z (j,true) ≠ 0) ↔ _
    rw [hz,hz]
    constructor
    · rintro (⟨y,hy⟩ | ⟨y,hy⟩)
      · refine ⟨Fin.cons false y, ?_⟩
        convert hy using 2
        funext i
        exact Fin.cases (by simp) (fun l => by simp) i
      · refine ⟨Fin.cons true y, ?_⟩
        convert hy using 2
        funext i
        exact Fin.cases (by simp) (fun l => by simp) i
    · rintro ⟨y,hy⟩
      have unpack : (fun i => if y i then (1 : K) else 0) =
          Fin.cons (if y 0 then 1 else 0) (fun i => if y i.succ then 1 else 0) := by
        funext i
        exact Fin.cases (by simp) (fun l => by simp) i
      rw [unpack] at hy
      cases hhead : y 0 with
      | false => exact Or.inl ⟨(fun i => y i.succ), by simpa [g,hhead] using hy⟩
      | true => exact Or.inr ⟨(fun i => y i.succ), by simpa [g,hhead] using hy⟩

def mixedRows {K : Type*} [Field K] {n k : ℕ}
    (A : Bool → Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) K) (z : Fin k → K) :
    Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) K :=
  Sum.elim (fun i => A false (.inl i))
    (fun i => (1-z i) • A false (.inr i) + z i • A true (.inr i))

theorem mixed_rows_boolean {K : Type*} [Field K] {n k : ℕ}
    (A : Bool → Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) K) (y : Fin k → Bool) :
    mixedRows A (fun i => if y i then 1 else 0)
      = fun i j => A (Sum.elim (fun _ => false) y i) i j := by
  ext (i | i) j
  · rfl
  · cases h : y i <;> simp [mixedRows,h]

theorem mixed_rows_update {K : Type*} [Field K] {n k : ℕ}
    (A : Bool → Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) K)
    (z : Fin k → K) (i : Fin k) (t : K) :
    mixedRows A (Function.update z i t) = (mixedRows A z).updateRow (.inr i)
      ((1-t) • A false (.inr i) + t • A true (.inr i)) := by
  funext j
  cases j with
  | inl l =>
    rw [Matrix.updateRow_ne (show (Sum.inl l : Fin n ⊕ Fin k) ≠ .inr i by simp)]
    rfl
  | inr l =>
    by_cases he : l = i
    · subst l
      rw [Matrix.updateRow_self]
      simp only [mixedRows, Sum.elim_inr, Function.update_self]
    · rw [Matrix.updateRow_ne (show (Sum.inr l : Fin n ⊕ Fin k) ≠ .inr i by simpa using he)]
      simp only [mixedRows, Sum.elim_inr, Function.update_of_ne he]

theorem simultaneous_determinants {K J : Type*} [Field K] [Infinite K] [Fintype J] {n k : ℕ}
    (A : J → Bool → Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) K) :
    ∃ z : Fin k → K, ∀ j : J, (mixedRows (A j) z).det ≠ 0 ↔
      ∃ y : Fin k → Bool, Matrix.det (fun i c => A j (Sum.elim (fun _ => false) y i) i c) ≠ 0 := by
  classical
  have h (j : J) (z : Fin k → K) (i : Fin k) (t : K) :
      (mixedRows (A j) (Function.update z i t)).det =
        (mixedRows (A j) (Function.update z i 0)).det + t *
          ((mixedRows (A j) (Function.update z i 1)).det -
           (mixedRows (A j) (Function.update z i 0)).det) := by
    simp only [mixed_rows_update,Matrix.det_updateRow_add,Matrix.det_updateRow_smul]
    ring
  obtain ⟨z, hz⟩ := simultaneous_multiaffine k (fun z j => (mixedRows (A j) z).det) h
  exact ⟨z, fun j => by simpa only [mixed_rows_boolean] using hz j⟩

theorem minor_affine {K U : Type*} [Field K] [Fintype U] [DecidableEq U] {n k : ℕ}
    (A : Bool → Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) K)
    (a : U ↪ Fin n ⊕ Fin k) (b : U → Fin n ⊕ Fin k) (z : Fin k → K) (i : Fin k) (t : K) :
    ((mixedRows A (Function.update z i t)).submatrix a b).det =
      ((mixedRows A (Function.update z i 0)).submatrix a b).det + t *
      (((mixedRows A (Function.update z i 1)).submatrix a b).det -
       ((mixedRows A (Function.update z i 0)).submatrix a b).det) := by
  classical
  let B := (mixedRows A z).submatrix a b
  by_cases hr : ∃ j, a j = Sum.inr i
  · obtain ⟨l,hl⟩ := hr
    let v (c : Bool) : U → K := fun j => A c (.inr i) (b j)
    have he (s : K) : (mixedRows A (Function.update z i s)).submatrix a b =
        B.updateRow l ((1-s) • v false + s • v true) := by
      rw [mixed_rows_update]
      ext j h
      by_cases hj : j = l
      · subst j
        simp only [Matrix.submatrix_apply,hl,Matrix.updateRow_self, Pi.add_apply,Pi.smul_apply, v]
      · have hne : a j ≠ Sum.inr i := fun hh => hj (a.injective (hh.trans hl.symm))
        simp only [B, Matrix.submatrix_apply, Matrix.updateRow_ne hj, Matrix.updateRow_ne hne]
    simp only [he,Matrix.det_updateRow_add,Matrix.det_updateRow_smul]
    ring
  · have he (s : K) : (mixedRows A (Function.update z i s)).submatrix a b = B := by
      rw [mixed_rows_update]
      ext j h
      have hne : a j ≠ Sum.inr i := fun hh => hr ⟨j,hh⟩
      simp only [B,Matrix.submatrix_apply,Matrix.updateRow_ne hne]
    simp only [he,sub_self,mul_zero,add_zero]

theorem select_independent {K I W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (v : I → W) (d : ℕ)
    (hd : Module.finrank K (Submodule.span K (Set.range v)) = d) :
    ∃ e : Fin d ↪ I, LinearIndependent K (v ∘ e) := by
  classical
  subst d
  obtain ⟨f,hf,_,hind⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  choose e he using hf
  have inject : Function.Injective e := by
    intro i j h
    apply hind.injective
    rw [← he i,← he j,h]
  refine ⟨⟨e,inject⟩, ?_⟩
  convert hind using 1
  funext i
  exact he i

theorem exists_full_minor {K I U : Type*} [Field K] [Fintype I] [Fintype U]
    (A : Matrix I U K) :
    ∃ (a : Fin A.rank ↪ I) (b : Fin A.rank ↪ U), (A.submatrix a b).det ≠ 0 := by
  classical
  obtain ⟨a,ha⟩ := select_independent A.row A.rank A.rank_eq_finrank_span_row.symm
  let B := A.submatrix a id
  have hrows : LinearIndependent K B.row := ha
  have hBrank : B.rank = A.rank := by simpa using hrows.rank_matrix
  obtain ⟨b,hb⟩ := select_independent B.col A.rank (B.rank_eq_finrank_span_cols.symm.trans hBrank)
  have hcols : LinearIndependent K (A.submatrix a b).col := hb
  have unit := Matrix.linearIndependent_col_iff_isUnit.mp hcols
  exact ⟨a,b,((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero⟩

def pinVisible {K : Type*} {n k : ℕ}
    (A : Bool → Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) K) (s : Finset (Fin n)) :
    Bool → Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) K := fun b =>
    Sum.elim (fun i => A (decide (i ∈ s)) (.inl i)) (fun j => A b (.inr j))

theorem sliced_pinned_rank {K : Type*} [Field K] [Infinite K] {n k r : ℕ} (hrn : r < n)
    (A : Bool → Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) K)
    (hexact : ∀ x : Fin n → Bool,
      (∃ y : Fin k → Bool, Matrix.det (fun i j => A (Sum.elim x y i) i j) ≠ 0) ↔
        (Finset.univ.filter (fun i => x i = true)).card = r)
    (y : Fin k → Bool) :
    (Matrix.of fun i j => A (Sum.elim (fun _ => false) y i) i j).rank + r ≤ n + k := by
  classical
  let I := Fin n ⊕ Fin k
  let P : Matrix I I K := fun i j => A (Sum.elim (fun _ => false) y i) i j
  obtain ⟨a,b,hm⟩ := exists_full_minor P
  let H (s : Finset (Fin n)) (z : Fin k → K) := mixedRows (pinVisible A s) z
  let f (z : Fin k → K) : Option (Finset (Fin n)) → K
    | none => ((H ∅ z).submatrix a b).det
    | some s => (H s z).det
  have affine (j) (x : Fin k → K) (i : Fin k) (t : K) :
      f (Function.update x i t) j = f (Function.update x i 0) j +
         t * (f (Function.update x i 1) j - f (Function.update x i 0) j) := by
    cases j with
    | none => exact minor_affine (pinVisible A ∅) a b x i t
    | some s => exact minor_affine (pinVisible A s) (Function.Embedding.refl I) id x i t
  obtain ⟨z,hz⟩ := simultaneous_multiaffine k f affine
  have hb (s : Finset (Fin n)) (w : Fin k → Bool) :
      H s (fun i => if w i then 1 else 0) =
      (fun i j => A (Sum.elim (fun i => decide (i ∈ s)) w i) i j) := by
    rw [show H s (fun i => if w i then 1 else 0) =
        mixedRows (pinVisible A s) (fun i => if w i then 1 else 0) from rfl, mixed_rows_boolean]
    funext i
    cases i <;> rfl
  have exactH (s : Finset (Fin n)) : (H s z).det ≠ 0 ↔ s.card = r := by
    have h := hz (some s)
    change (H s z).det ≠ 0 ↔ ∃ w : Fin k → Bool, (H s (fun i => if w i then 1 else 0)).det ≠ 0 at h
    simp only [hb] at h
    simpa using h.trans (hexact (fun i => decide (i ∈ s)))
  have hmz : ((H ∅ z).submatrix a b).det ≠ 0 := by
    apply (hz none).mpr
    refine ⟨y, ?_⟩
    change ((H ∅ (fun i => if y i then 1 else 0)).submatrix a b).det ≠ 0
    rw [hb]
    simpa [P] using hm
  let V : Finset I := (Finset.univ : Finset (Fin n)).disjSum (∅ : Finset (Fin k))
  have hV : V.card = n := by simp [V]
  obtain ⟨T,hTV,hT⟩ := Finset.exists_subset_card_eq (s := V) (n := r) (by omega)
  obtain ⟨l,hlv,hl⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T) (t := V) (by omega)
  have slice (s : Finset I) (hs : s ⊆ V) :
      (chooseRows (H ∅ z) (H Finset.univ z) s).det ≠ 0 ↔ s.card = T.card := by
    have eq : chooseRows (H ∅ z) (H Finset.univ z) s = H s.toLeft z := by
      funext i
      cases i with
      | inl i =>
        by_cases hi : (Sum.inl i : I) ∈ s <;> simp [chooseRows,H,mixedRows,pinVisible,hi]
      | inr j =>
        have hi : (Sum.inr j : I) ∉ s := fun h => Finset.notMem_empty _ (Finset.inr_mem_disjSum.mp (hs h))
        simp [chooseRows,H,mixedRows,pinVisible,hi]
    have remp : s.toRight = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j h
      exact Finset.notMem_empty _ (Finset.inr_mem_disjSum.mp (hs (Finset.mem_toRight.mp h)))
    have hc := s.card_toLeft_add_card_toRight
    rw [remp,Finset.card_empty,Nat.add_zero] at hc
    rw [eq,exactH,hc,hT]
  have hbound := slice_rank_bound (H ∅ z) (H Finset.univ z) T V hTV l hlv hl slice
  have hminor := Matrix.rank_submatrix_le (H ∅ z) a b
  rw [Matrix.rank_of_det_ne_zero hmz, Fintype.card_fin] at hminor
  rw [hT] at hbound
  change P.rank + r ≤ n + k
  have finalRank : (H ∅ z).rank + r ≤ n+k := by simpa only [Fintype.card_sum,Fintype.card_fin] using hbound
  exact (Nat.add_le_add_right hminor r).trans finalRank

theorem card_rank_after_map {K E I : Type*} [Field K] [Field E] [Fintype I]
    (φ : K →+* E) (B : Matrix I I K) : B.rank ≤ (B.map φ).rank := by
  classical
  obtain ⟨a,b,h⟩ := exists_full_minor B
  have hn : ((B.map φ).submatrix a b).det ≠ 0 := by
    change ((B.submatrix a b).map φ).det ≠ 0
    have mapdet : φ (B.submatrix a b).det = ((B.submatrix a b).map φ).det := φ.map_det _
    rw [← mapdet]
    exact fun eq => h (φ.injective (eq.trans φ.map_zero.symm))
  have hb := Matrix.rank_submatrix_le (B.map φ) a b
  simpa only [Matrix.rank_of_det_ne_zero hn,Fintype.card_fin] using hb

theorem infinite_extension (K : Type) [Field K] : Infinite (RatFunc K) := by
  exact Infinite.of_injective (algebraMap (Polynomial K) (RatFunc K))
    (IsFractionRing.injective (Polynomial K) (RatFunc K))

theorem exact_cut_of_pinned_bound {K : Type} [Field K] {n k r : ℕ} (hrn : r ≤ n)
    (A : Bool → Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) K)
    (realize : ∀ x : Fin n → Bool,
      (Finset.univ.filter (fun i => x i = true)).card = r →
      ∃ y : Fin k → Bool, Matrix.det (fun i j => A (Sum.elim x y i) i j) ≠ 0)
    (pinned : ∀ y : Fin k → Bool,
      (Matrix.of fun i j => A (Sum.elim (fun _ => false) y i) i j).rank + r ≤ n + k) :
    ∃ X : Finset (Fin k),
      Module.finrank K (Submodule.span K (availableRows A X)) + r = n + X.card := by
  classical
  let V := Fin n ⊕ Fin k
  let W := V → K
  let F : V → Finset W := Sum.elim (fun i => {A false (.inl i)})
    (fun j => {A false (.inr j), A true (.inr j)})
  have ne (i : V) : (F i).Nonempty := by cases i <;> simp [F]
  have ranks (f : V → W) (hf : ∀ i, f i ∈ F i) :
      Module.finrank K (Submodule.span K (Set.range f)) ≤ n + k - r := by
    let y : Fin k → Bool := fun j => decide (f (.inr j) ≠ A false (.inr j))
    let B : Matrix V V K := fun i j => A (Sum.elim (fun _ => false) y i) i j
    have eqf : B.row = f := by
      funext v
      cases v with
      | inl i =>
        have hh : f (.inl i) = A false (.inl i) := by simpa [F] using hf (.inl i)
        exact hh.symm
      | inr j =>
        have hv : f (.inr j) = A false (.inr j) ∨ f (.inr j) = A true (.inr j) := by
          simpa [F] using hf (Sum.inr j)
        by_cases hj : f (.inr j) = A false (.inr j)
        · simp [B, Matrix.row, y, hj]
        · simpa [B, Matrix.row, y, hj] using (hv.resolve_left hj).symm
    have b : B.rank + r ≤ n + k := pinned y
    rw [← eqf, ← Matrix.rank_eq_finrank_span_row]
    omega
  obtain ⟨U,hU⟩ := transversal_deficit (K := K) F ne (n+k-r) ranks
  let M := Submodule.span K (⋃ v ∈ U, (F v : Set W))
  let extra : ↥(U.toLeftᶜ) → W := fun i => A false (.inl i.val)
  let N := Submodule.span K (Set.range extra)
  have sub : Submodule.span K (availableRows A U.toRight) ≤ M ⊔ N := by
    apply Submodule.span_le.mpr
    intro w hw
    rcases hw with ⟨i,rfl⟩ | ⟨j,hj,b,rfl⟩
    · by_cases hi : i ∈ U.toLeft
      · apply (show M ≤ M ⊔ N from le_sup_left)
        apply Submodule.subset_span
        exact Set.mem_iUnion₂.mpr ⟨Sum.inl i, Finset.mem_toLeft.mp hi, by simp [F]⟩
      · apply (show N ≤ M ⊔ N from le_sup_right)
        apply Submodule.subset_span
        exact ⟨⟨i,Finset.mem_compl.mpr hi⟩,rfl⟩
    · apply (show M ≤ M ⊔ N from le_sup_left)
      apply Submodule.subset_span
      apply Set.mem_iUnion₂.mpr
      exact ⟨Sum.inr j,Finset.mem_toRight.mp hj,by cases b <;> simp [F]⟩

  have hs := Submodule.finrank_sup_add_finrank_inf_eq M N
  have hn : Module.finrank K N ≤ n - U.toLeft.card := by
    have b : Module.finrank K N ≤ Fintype.card ↥(U.toLeftᶜ) := finrank_range_le_card (R := K) extra
    rwa [Fintype.card_coe,Finset.card_compl,Fintype.card_fin] at b
  have hu : U.card ≤ n + k := by simpa [V] using Finset.card_le_univ U
  have hl : U.toLeft.card ≤ n := by simpa using Finset.card_le_univ U.toLeft
  change Module.finrank K M + (Fintype.card V - U.card) ≤ n + k - r at hU
  have cc : Fintype.card V = n+k := by simp [V]
  rw [cc] at hU
  have hc := U.card_toLeft_add_card_toRight
  have hd : Module.finrank K (Submodule.span K (availableRows A U.toRight)) ≤
      Module.finrank K M + (n-U.toLeft.card) := calc
    _ ≤ Module.finrank K (M ⊔ N : Submodule K W) := Submodule.finrank_mono sub
    _ ≤ _ + Module.finrank K (M ⊓ N : Submodule K W) := Nat.le_add_right _ _
    _ = Module.finrank K M + Module.finrank K N := hs
    _ ≤ _ := Nat.add_le_add_left hn _
  have hLo := all_cuts_lower hrn A realize U.toRight
  exact ⟨U.toRight, by omega⟩

theorem rank_over_any_field {K : Type} [Field K] {n k r : ℕ} (hrn : r < n)
    (A : Bool → Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) K)
    (hexact : ∀ x : Fin n → Bool,
      (∃ y : Fin k → Bool, Matrix.det (fun i j => A (Sum.elim x y i) i j) ≠ 0) ↔
        (Finset.univ.filter (fun i => x i = true)).card = r)
    (y : Fin k → Bool) :
    (Matrix.of fun i j => A (Sum.elim (fun _ => false) y i) i j).rank + r ≤ n + k := by
  classical
  let E := RatFunc K
  let φ : K →+* E := algebraMap K E
  let liftA (c : Bool) := (A c).map φ
  let : Infinite E := infinite_extension K
  have heq (x : Fin n → Bool) (w : Fin k → Bool) :
      Matrix.det (fun i j => liftA (Sum.elim x w i) i j) ≠ 0 ↔
      Matrix.det (fun i j => A (Sum.elim x w i) i j) ≠ 0 := by
    let B : Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) K := fun i j => A (Sum.elim x w i) i j
    change (B.map φ).det ≠ 0 ↔ B.det ≠ 0
    have mapdet : φ (B).det = ((B).map φ).det := φ.map_det _
    rw [← mapdet]
    constructor
    · exact fun h eq => h (eq ▸ φ.map_zero)
    · exact fun h eq => h (φ.injective (eq.trans φ.map_zero.symm))
  have hex (x : Fin n → Bool) :
      (∃ w : Fin k → Bool, Matrix.det (fun i j => liftA (Sum.elim x w i) i j) ≠ 0) ↔
      (Finset.univ.filter (fun i => x i = true)).card = r :=
    (exists_congr (fun w => heq x w)).trans (hexact x)
  have bound := sliced_pinned_rank hrn liftA hex y
  let B := Matrix.of fun i j => A (Sum.elim (fun _ => false) y i) i j
  have hle := card_rank_after_map φ B
  change (B.map φ).rank + r ≤ n+k at bound
  exact (Nat.add_le_add_right hle r).trans bound

theorem selector_decisions {K I J : Type} [Field K] [Fintype I] {n : ℕ}
    (A : J → Matrix I I K) (x : Fin n → Bool) (r : ℕ)
    {d e : DecidableEq I} {p q : DecidablePred (fun i => x i = true)}
    (h : (∃ y, @Matrix.det I d _ K _ (A y) ≠ 0) ↔
      (@Finset.filter (Fin n) (fun i => x i = true) p Finset.univ).card = r) :
    (∃ y, @Matrix.det I e _ K _ (A y) ≠ 0) ↔
      (@Finset.filter (Fin n) (fun i => x i = true) q Finset.univ).card = r := by
  have ed : d = e := Subsingleton.elim _ _
  have ep : p = q := Subsingleton.elim _ _
  subst e
  subst q
  exact h

end Previous

open Module Submodule

abbrev Labels (n : ℕ) (J : Type*) := Fin n ⊕ (J × Bool)

def chosen {n : ℕ} {J : Type*} (s : Finset (Fin n)) (y : J → Bool) :
    (↥s ⊕ J) ↪ Labels n J :=
  ⟨Sum.map Subtype.val (fun j => (j,y j)),
   Sum.map_injective.mpr ⟨Subtype.val_injective, fun _ _ h => congrArg Prod.fst h⟩⟩

def wordSet {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (s : Finset (Fin n)) (y : J → Bool) : Finset (Labels n J) :=
  Finset.univ.map (chosen s y)

@[simp] theorem visible_mem {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (s : Finset (Fin n)) (y : J → Bool) (i : Fin n) :
    Sum.inl i ∈ wordSet s y ↔ i ∈ s := by
  constructor
  · rintro h
    obtain ⟨u,_,hu⟩ := Finset.mem_map.mp h
    rcases u with u | j
    · exact (Sum.inl.inj hu) ▸ u.property
    · cases hu
  · intro hi
    exact Finset.mem_map.mpr ⟨Sum.inl ⟨i,hi⟩,Finset.mem_univ _,rfl⟩

@[simp] theorem port_mem {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (s : Finset (Fin n)) (y : J → Bool) (j : J) (b : Bool) :
    Sum.inr (j,b) ∈ wordSet s y ↔ y j = b := by
  constructor
  · rintro h
    obtain ⟨u,_,hu⟩ := Finset.mem_map.mp h
    rcases u with i | u
    · cases hu
    · have hg : (u,y u) = (j,b) := Sum.inr.inj hu
      cases hg
      rfl
  · rintro rfl
    exact Finset.mem_map.mpr ⟨Sum.inr j,Finset.mem_univ _,rfl⟩

theorem wordSet_compl {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (s : Finset (Fin n)) (y : J → Bool) :
    (wordSet s y)ᶜ = wordSet sᶜ (fun j => !(y j)) := by
  ext c
  rcases c with i | ⟨j,b⟩
  · simp
  · cases h : y j <;> cases b <;> simp [h]

theorem chosen_range {n : ℕ} {J W : Type*} [Fintype J] [DecidableEq J]
    (u : Labels n J → W) (s : Finset (Fin n)) (y : J → Bool) :
    Set.range (fun c : ↥(wordSet s y) => u c) = Set.range (u ∘ chosen s y) := by
  ext w
  constructor
  · rintro ⟨⟨c,h⟩,rfl⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨chosen s y i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩,rfl⟩

theorem li_from_word {K J W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [Fintype J] [DecidableEq J] {n : ℕ} (u : Labels n J → W) {s : Finset (Fin n)} {y : J → Bool}
    (h : LinearIndependent K (fun c : ↥(wordSet s y) => u c)) :
    LinearIndependent K (u ∘ chosen s y) := by
  let e (i : ↥s ⊕ J) : ↥(wordSet s y) :=
    ⟨chosen s y i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  exact h.comp e (fun _ _ he => (chosen s y).injective (congrArg Subtype.val he))

def Offers (K : Type*) {n : ℕ} (r : ℕ) (J W : Type*) [Field K] [AddCommGroup W] [Module K W] :=
  ∃ u : Labels n J → W, ∀ s : Finset (Fin n), s.card = r →
    ∃ y : J → Bool, LinearIndependent K (u ∘ chosen s y)

theorem concrete_of_offers {K J W : Type*} [Field K] [Fintype J]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {n r t : ℕ}
    (hJ : Fintype.card J = t) (hW : finrank K W = r+t) (h : Offers K (n:=n) r J W) :
    ∃ (P : Fin n → Fin (r+t) → K) (H : Fin t → Bool → Fin (r+t) → K),
      ∀ I : Finset (Fin n), I.card = r → ∃ y : Fin t → Bool,
        LinearIndependent K (Sum.elim (fun i : ↥I => P i.val) (fun j : Fin t => H j (y j))) := by
  classical
  obtain ⟨u,hu⟩ := h
  let e := Fintype.equivFinOfCardEq hJ
  let f := (Module.finBasisOfFinrankEq K W hW).equivFun
  refine ⟨(fun i => f (u (.inl i))), (fun j b => f (u (.inr (e.symm j,b)))), ?_⟩
  intro I hI
  obtain ⟨y,hy⟩ := hu I hI
  refine ⟨y ∘ e.symm, ?_⟩
  let reindex := Equiv.sumCongr (Equiv.refl ↥I) e.symm
  have h' := hy.comp reindex reindex.injective
  have h'' := (f.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr f.injective)).mpr h'
  convert! h'' using 1
  funext v
  cases v <;> rfl

open Module Submodule

theorem complement_vectors {K B W : Type*} [Field K] [Fintype B] [DecidableEq B]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (v : B → W)
    (sp : span K (Set.range v) = ⊤) (q : ℕ) (hq : q + finrank K W = Fintype.card B) :
    ∃ w : B → Fin q → K, ∀ S : Finset B,
      span K (Set.range (fun b : ↥S => v b)) = ⊤ →
      LinearIndependent K (fun b : ↥(Sᶜ) => w b) := by
  classical
  let L := Fintype.linearCombination K v
  have hmap : LinearMap.range L = ⊤ := (Fintype.range_linearCombination K v).trans sp
  have hdim := L.finrank_range_add_finrank_ker
  rw [hmap,finrank_top,finrank_pi] at hdim
  have dk : finrank K (Module.Dual K L.ker) = q := by rw [Subspace.dual_finrank_eq]; omega
  let E := (Module.finBasisOfFinrankEq K (Module.Dual K L.ker) dk).equivFun
  let ev (b : B) : Module.Dual K L.ker := (LinearMap.proj b).comp L.ker.subtype
  refine ⟨fun b => E (ev b), fun S hs => ?_⟩
  have isolate (b : ↥(Sᶜ)) : ∃ z : L.ker, ∀ c : ↥(Sᶜ), ev c z = if c = b then 1 else 0 := by
    have rv : LinearMap.range (Fintype.linearCombination K (fun j : ↥S => v j)) = ⊤ :=
      (Fintype.range_linearCombination K _).trans hs
    obtain ⟨coeff,hcoeff⟩ := LinearMap.range_eq_top.mp rv (v b)
    let z : B → K := Pi.single b.val 1 - ∑ j : ↥S, coeff j • Pi.single j.val 1
    have hz : z ∈ L.ker := by
      rw [LinearMap.mem_ker]
      change L (Pi.single b.val 1 - ∑ j : ↥S, coeff j • Pi.single j.val 1) = 0
      simp only [L,map_sub,map_sum,map_smul,Fintype.linearCombination_apply_single,one_smul]
      change v b - ∑ j : ↥S, coeff j • v j = 0
      exact sub_eq_zero.mpr hcoeff.symm
    refine ⟨⟨z,hz⟩, fun c => ?_⟩
    change ((Pi.single b.val (1 : K) - ∑ j : ↥S, coeff j • Pi.single j.val 1) : B → K) c.val = _
    have hz' (j : ↥S) : j.val ≠ c.val := fun h => (Finset.mem_compl.mp c.property) (h ▸ j.property)
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply]
    have hsum : (∑ j : ↥S, coeff j • ((Pi.single j.val (1 : K) : B → K) c.val)) = 0 := by
      exact Finset.sum_eq_zero (fun j _ => by simp [Pi.single_eq_of_ne (hz' j).symm])
    rw [hsum,sub_zero]
    by_cases hc : c = b
    · subst c
      simp
    · have hcb : c.val ≠ b.val := fun h => hc (Subtype.ext h)
      simp [hc,Pi.single_eq_of_ne hcb]
  have hli : LinearIndependent K (fun c : ↥(Sᶜ) => ev c) := by
    rw [Fintype.linearIndependent_iff]
    intro coef h c
    obtain ⟨z,hz⟩ := isolate c
    have hz0 := congrArg (fun f : Module.Dual K L.ker => f z) h
    simpa [LinearMap.sum_apply,LinearMap.smul_apply,hz] using hz0
  exact (E.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr E.injective)).mpr hli

open Module Submodule

theorem quotient_of_disjoint_rows {K I W P Q : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] [Fintype P] (v : I → W) (hv : LinearIndependent K v)
    (a : P ↪ I) (b : Q ↪ I) (sep : ∀ i j, a i ≠ b j) (M : Submodule K W)
    (ha : ∀ i, v (a i) ∈ M) (dim : finrank K M = Fintype.card P) :
    LinearIndependent K (fun i => M.mkQ (v (b i))) := by
  classical
  have inM : span K (Set.range (v ∘ a)) ≤ M := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ha i
  have eqM : span K (Set.range (v ∘ a)) = M := by
    apply Submodule.eq_of_le_of_finrank_eq inM
    rw [finrank_span_eq_card (hv.comp a a.injective),dim]
  have sep' : Disjoint (Set.range b) (Set.range a) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨j,rfl⟩ ⟨i,hi⟩
    exact sep i j hi
  have dh : Disjoint (span K (Set.range (v ∘ b))) (LinearMap.ker M.mkQ) := by
    rw [Submodule.ker_mkQ, ← eqM,Set.range_comp,Set.range_comp]
    exact hv.disjoint_span_image sep'
  exact (M.mkQ.linearIndependent_iff_of_disjoint dh).mpr (hv.comp b b.injective)

def rowIndex {n k : ℕ} (s : Finset (Fin n)) (X : Finset (Fin k)) :
    (↥s ⊕ ↥X) ↪ (Fin n ⊕ Fin k) :=
  ⟨Sum.map Subtype.val Subtype.val, Sum.map_injective.mpr ⟨Subtype.val_injective,Subtype.val_injective⟩⟩

theorem cut_separates {n k : ℕ} (s : Finset (Fin n)) (X : Finset (Fin k))
    (i : ↥(sᶜ) ⊕ ↥X) (j : ↥s ⊕ ↥(Xᶜ)) : rowIndex sᶜ X i ≠ rowIndex s Xᶜ j := by
  rcases i with i | i <;> rcases j with j | j
  · intro h
    exact Finset.mem_compl.mp i.property ((Sum.inl.inj h) ▸ j.property)
  · intro h; cases h
  · intro h; cases h
  · intro h
    exact Finset.mem_compl.mp j.property ((Sum.inr.inj h) ▸ i.property)

open Module Submodule

theorem pad_offers {K J W : Type*} [Field K] [Fintype J]
    [AddCommGroup W] [Module K W] {n r : ℕ} (d : ℕ) (h : Offers K (n:=n) r J W) :
    Offers K (n:=n) r (J ⊕ Fin d) (W × (Fin d → K)) := by
  classical
  obtain ⟨u,hu⟩ := h
  let u' : Labels n (J ⊕ Fin d) → W × (Fin d → K)
    | .inl i => (u (.inl i),0)
    | .inr (.inl j,b) => (u (.inr (j,b)),0)
    | .inr (.inr i,_) => (0,Pi.basisFun K (Fin d) i)
  refine ⟨u', ?_⟩
  intro s hs
  obtain ⟨y,hy⟩ := hu s hs
  let y' : J ⊕ Fin d → Bool := Sum.elim y (fun _ => false)
  refine ⟨y', ?_⟩
  have hp := linearIndependent_inl_union_inr' hy (Pi.basisFun K (Fin d)).linearIndependent
  let e := (Equiv.sumAssoc ↥s J (Fin d)).symm
  have re := hp.comp e e.injective
  convert! re using 1
  funext i
  rcases i with i | (j | j) <;> rfl

theorem concrete_of_smaller {K J W : Type*} [Field K] [Fintype J]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {n r t : ℕ}
    (ht : Fintype.card J ≤ t) (hw : Module.finrank K W = r + Fintype.card J)
    (h : Offers K (n:=n) r J W) :
    ∃ (P : Fin n → Fin (r+t) → K) (H : Fin t → Bool → Fin (r+t) → K),
      ∀ I : Finset (Fin n), I.card = r → ∃ y : Fin t → Bool,
        LinearIndependent K (Sum.elim (fun i : ↥I => P i.val) (fun j : Fin t => H j (y j))) := by
  classical
  let d := t - Fintype.card J
  apply concrete_of_offers (J := J ⊕ Fin d) (W := W × (Fin d → K))
  · simp [d, Nat.add_sub_of_le ht]
  · rw [Module.finrank_prod,Module.finrank_fin_fun,hw]
    dsimp [d]
    omega
  · exact pad_offers d h

open Module Submodule

theorem presentation_of_selector {K : Type} [Field K] {n r k : ℕ} (hr : r < n)
    (A : Bool → Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) K)
    (hex : ∀ x : Fin n → Bool, (∃ y : Fin k → Bool,
      Matrix.det (fun i j => A (Sum.elim x y i) i j) ≠ 0) ↔
      (Finset.univ.filter (fun i => x i = true)).card = r) :
    ∃ (P : Fin n → Fin (r+k/2) → K) (H : Fin (k/2) → Bool → Fin (r+k/2) → K),
      ∀ I : Finset (Fin n), I.card = r → ∃ y : Fin (k/2) → Bool,
        LinearIndependent K (Sum.elim (fun i : ↥I => P i.val) (fun j : Fin (k/2) => H j (y j))) := by
  classical
  obtain ⟨X,hX⟩ := Previous.exact_cut_of_pinned_bound hr.le A
    (fun x => (hex x).mpr) (Previous.rank_over_any_field hr A hex)
  let V := Fin n ⊕ Fin k
  let W := V → K
  let M : Submodule K W := span K (Previous.availableRows A X)
  change finrank K M + r = n + X.card at hX
  let u : Labels n ↥X → M := Sum.elim
    (fun i => ⟨A false (.inl i),subset_span (Or.inl ⟨i,rfl⟩)⟩)
    (fun p => ⟨A p.2 (.inr p.1.val),subset_span (Or.inr ⟨p.1.val,p.1.property,p.2,rfl⟩)⟩)
  let out : Labels n ↥(Xᶜ) → W ⧸ M := Sum.elim
    (fun i => M.mkQ (A true (.inl i)))
    (fun p => M.mkQ (A p.2 (.inr p.1.val)))
  have pair (s : Finset (Fin n)) (hs : s.card = r) :
      ∃ y : Fin k → Bool,
       span K (Set.range (fun b : ↥(wordSet sᶜ (fun j : ↥X => y j)) => u b)) = ⊤ ∧
       LinearIndependent K (out ∘ chosen s (fun j : ↥(Xᶜ) => y j)) := by
    let x : Fin n → Bool := fun i => decide (i ∈ s)
    have hc : (Finset.univ.filter (fun i => x i = true)).card = r := by simpa [x] using hs
    obtain ⟨y,hy⟩ := (hex x).mpr hc
    let B : Matrix V V K := fun i j => A (Sum.elim x y i) i j
    have hli : LinearIndependent K B.row := Matrix.linearIndependent_rows_of_det_ne_zero hy
    let a := rowIndex sᶜ X
    let b := rowIndex s Xᶜ
    have eqA : M.subtype ∘ (u ∘ chosen sᶜ (fun j : ↥X => y j)) = B.row ∘ a := by
      funext i
      rcases i with i | i
      · have hi := Finset.mem_compl.mp i.property
        simp [a,rowIndex,chosen,B,u,x,hi,Matrix.row,Function.comp_def]
      · rfl
    have eqB : out ∘ chosen s (fun j : ↥(Xᶜ) => y j) = fun c => M.mkQ (B.row (b c)) := by
      funext i
      rcases i with i | i
      · simp [b,rowIndex,chosen,B,out,x,i.property,Matrix.row,Function.comp_def]
      · rfl
    have dim : finrank K M = Fintype.card (↥(sᶜ) ⊕ ↥X) := by
      rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,Finset.card_compl,Fintype.card_fin,hs]
      omega
    have mem (i) : B.row (a i) ∈ M := by
      rw [← show _ = B.row (a i) from congrFun eqA i]
      exact (u (chosen sᶜ (fun j : ↥X => y j) i)).property
    refine ⟨y,?_,?_⟩
    · rw [chosen_range]
      apply LinearIndependent.span_eq_top_of_card_eq_finrank' _ dim.symm
      apply LinearIndependent.of_comp M.subtype
      rw [eqA]
      exact hli.comp a a.injective
    · rw [eqB]
      exact quotient_of_disjoint_rows B.row hli a b (cut_separates s X) M mem dim
  by_cases small : X.card ≤ k/2
  · obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (n := r) (by simpa using hr.le)
    obtain ⟨y,hspan,_⟩ := pair s hs
    have hu : span K (Set.range u) = ⊤ := by
      apply top_unique
      rw [← hspan]
      exact span_mono (by rintro w ⟨v,rfl⟩; exact ⟨_,rfl⟩)
    have total : r + X.card + finrank K M = Fintype.card (Labels n ↥X) := by
      simp only [Labels,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe]
      omega
    obtain ⟨w,hw⟩ := complement_vectors u hu (r+X.card) total
    apply concrete_of_smaller (J:=↥X) (W:=Fin (r+X.card) → K) (by simpa using small) (by simp)
    refine ⟨w,fun S hS => ?_⟩
    obtain ⟨y,spanIn,_⟩ := pair S hS
    have hdual := hw _ spanIn
    rw [wordSet_compl,compl_compl] at hdual
    exact ⟨(fun j => !(y j.val)),li_from_word w hdual⟩
  · have size : (Xᶜ).card = k-X.card := by simp [Finset.card_compl]
    have dQ := M.finrank_quotient_add_finrank
    have dW : finrank K W = n+k := by simp [W,V]
    change finrank K (W ⧸ M) + finrank K M = finrank K W at dQ
    have bound := Finset.card_le_univ X
    simp only [Fintype.card_fin] at bound
    apply concrete_of_smaller (J:=↥(Xᶜ)) (W:=W ⧸ M)
    · rw [Fintype.card_coe,size]
      omega
    · rw [Fintype.card_coe,size]
      omega
    · exact ⟨out,fun s hs => by obtain ⟨y,_,hy⟩ := pair s hs; exact ⟨_,hy⟩⟩

open Module

def Selector (K : Type*) (n r : ℕ) (J W : Type*) [Field K] [AddCommGroup W] [Module K W] :=
  ∃ A : Bool → (Fin n ⊕ J) → W, ∀ x : Fin n → Bool,
    (∃ y : J → Bool, LinearIndependent K (fun i => A (Sum.elim x y i) i)) ↔
      (Finset.univ.filter (fun i => x i = true)).card = r

theorem product_indep_iff {K U T P Q : Type*} [Field K]
    [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q] (p : U → P) (q : T → Q) :
    LinearIndependent K (Sum.elim (fun u => (p u, (0 : Q))) (fun t => ((0 : P),q t))) ↔
      LinearIndependent K p ∧ LinearIndependent K q := by
  constructor
  · intro h
    exact ⟨LinearIndependent.of_comp (LinearMap.inl K P Q) (h.comp Sum.inl Sum.inl_injective),
      LinearIndependent.of_comp (LinearMap.inr K P Q) (h.comp Sum.inr Sum.inr_injective)⟩
  · rintro ⟨hp,hq⟩
    exact linearIndependent_inl_union_inr' hp hq

theorem pad_selector {K J W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {n r : ℕ} (d : ℕ) (hs : Selector K n r J W) :
    Selector K n r (J ⊕ Fin d) (W × (Fin d → K)) := by
  classical
  obtain ⟨A,hA⟩ := hs
  let A' (b : Bool) : (Fin n ⊕ (J ⊕ Fin d)) → W × (Fin d → K)
    | .inl i => (A b (.inl i),0)
    | .inr (.inl j) => (A b (.inr j),0)
    | .inr (.inr j) => (0,Pi.basisFun K (Fin d) j)
  refine ⟨A',fun x => ?_⟩
  rw [← hA x]
  have eq (y : J ⊕ Fin d → Bool) :
      (fun i => A' (Sum.elim x y i) i) ∘ (Equiv.sumAssoc (Fin n) J (Fin d)) =
        Sum.elim (fun i => (A (Sum.elim x (fun j => y (.inl j)) i) i, (0 : Fin d → K)))
          (fun j => ((0 : W),Pi.basisFun K (Fin d) j)) := by
    funext i
    rcases i with (j |j) | j <;> rfl
  have iffli (y : J ⊕ Fin d → Bool) : LinearIndependent K (fun i => A' (Sum.elim x y i) i) ↔
      LinearIndependent K (fun i => A (Sum.elim x (fun j => y (.inl j)) i) i) := by
    rw [← linearIndependent_equiv (Equiv.sumAssoc (Fin n) J (Fin d)),eq, product_indep_iff]
    exact and_iff_left (Pi.basisFun K (Fin d)).linearIndependent
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨_,(iffli y).mp hy⟩
  · rintro ⟨y,hy⟩
    exact ⟨Sum.elim y (fun _ => false),(iffli _).mpr hy⟩

theorem selector_matrix {K J W : Type*} [Field K] [Fintype J]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {n r k : ℕ}
    (hc : Fintype.card J = k) (hw : finrank K W = n+k) (h : Selector K n r J W) :
    ∃ A : Bool → Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) K, ∀ x : Fin n → Bool,
      (∃ y : Fin k → Bool, Matrix.det (fun i j => A (Sum.elim x y i) i j) ≠ 0) ↔
        (Finset.univ.filter (fun i => x i = true)).card = r := by
  classical
  obtain ⟨F,hF⟩ := h
  let V := Fin n ⊕ Fin k
  let e := Fintype.equivFinOfCardEq hc
  let re := Equiv.sumCongr (Equiv.refl (Fin n)) e
  have dim : finrank K W = finrank K (V → K) := by simpa [V] using hw
  let L : W ≃ₗ[K] (V → K) := LinearEquiv.ofFinrankEq _ _ dim
  let A (b : Bool) (i : V) := L (F b (re.symm i))
  refine ⟨A,fun x => ?_⟩
  rw [← hF x]
  have criterion (y : Fin k → Bool) :
      Matrix.det (fun i j => A (Sum.elim x y i) i j) ≠ 0 ↔
          LinearIndependent K (fun i => F (Sum.elim x (y ∘ e) i) i) := by
    let B : Matrix V V K := fun i j => A (Sum.elim x y i) i j
    change B.det ≠ 0 ↔ _
    rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_row_iff_isUnit,
      ← linearIndependent_equiv re]
    have ident : B.row ∘ re = L.toLinearMap ∘ (fun i => F (Sum.elim x (y ∘ e) i) i) := by
      funext i
      rcases i with i | j <;> simp [B,A,re,Matrix.row,Function.comp_def]
    rw [ident]
    exact L.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr L.injective)
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y ∘ e,(criterion y).mp hy⟩
  · rintro ⟨y,hy⟩
    refine ⟨y ∘ e.symm,(criterion _).mpr ?_⟩
    simpa [Function.comp_def] using hy

open Module Submodule

def bankEquiv {J : Type*} {n : ℕ} (s : Finset (Fin n)) :
    ((↥s ⊕ J) ⊕ (↥(sᶜ) ⊕ J)) ≃ (Fin n ⊕ (J ⊕ J)) where
  toFun
    | .inl (.inl i) => .inl i.val
    | .inl (.inr j) => .inr (.inl j)
    | .inr (.inl i) => .inl i.val
    | .inr (.inr j) => .inr (.inr j)
  invFun
    | .inl i => if h : i ∈ s then .inl (.inl ⟨i,h⟩) else .inr (.inl ⟨i,Finset.mem_compl.mpr h⟩)
    | .inr (.inl j) => .inl (.inr j)
    | .inr (.inr j) => .inr (.inr j)
  left_inv := by
    rintro ((i|j)|(i|j))
    · simp [i.property]
    · rfl
    · simp [Finset.mem_compl.mp i.property]
    · rfl
  right_inv := by
    rintro (i|(j|j))
    · by_cases hi : i ∈ s <;> simp [hi]
    · rfl
    · rfl

def banks {K J P Q : Type*} [Field K] [AddCommGroup P] [Module K P]
    [AddCommGroup Q] [Module K Q] {n : ℕ} (u : Labels n J → P) (w : Labels n J → Q)
    (b : Bool) : (Fin n ⊕ (J ⊕ J)) → P × Q
  | .inl i => if b then (u (.inl i),0) else (0,w (.inl i))
  | .inr (.inl j) => (u (.inr (j,b)),0)
  | .inr (.inr j) => (0,w (.inr (j,b)))

theorem independent_banks {K J P Q : Type*} [Field K] [AddCommGroup P] [Module K P]
    [AddCommGroup Q] [Module K Q] {n : ℕ} (u : Labels n J → P) (w : Labels n J → Q)
    (x : Fin n → Bool) (y : J ⊕ J → Bool) :
    let s := Finset.univ.filter (fun i => x i = true)
    LinearIndependent K (fun i => banks (K:=K) u w (Sum.elim x y i) i) ↔
      LinearIndependent K (u ∘ chosen s (fun j => y (.inl j))) ∧
      LinearIndependent K (w ∘ chosen sᶜ (fun j => y (.inr j))) := by
  classical
  dsimp only
  let s := Finset.univ.filter (fun i => x i = true)
  let e := bankEquiv (J:=J) s
  have rows : (fun i => banks (K:=K) u w (Sum.elim x y i) i) ∘ e =
     Sum.elim (fun j => ((u ∘ chosen s (fun j => y (.inl j))) j, (0 : Q)))
       (fun j => ((0 : P),(w ∘ chosen sᶜ (fun j => y (.inr j))) j)) := by
    funext i
    rcases i with (i |j) | (i |j)
    · have hi : x i = true := (Finset.mem_filter.mp i.property).2
      simp [e,bankEquiv,banks,chosen,hi]
    · rfl
    · have hi : x i = false := by
        have hn := Finset.mem_compl.mp i.property
        simpa [s] using hn
      simp [e,bankEquiv,banks,chosen,hi]
    · rfl
  rw [← linearIndependent_equiv e,rows]
  exact product_indep_iff _ _

open Module Submodule

theorem selector_of_presentation {K : Type} [Field K] {n r k : ℕ} (hr : r < n)
    (p : Fin n → Fin (r+k/2) → K) (h : Fin (k/2) → Bool → Fin (r+k/2) → K)
    (pres : ∀ s : Finset (Fin n), s.card = r → ∃ y : Fin (k/2) → Bool,
       LinearIndependent K (Sum.elim (fun i : ↥s => p i.val) (fun j => h j (y j)))) :
    ∃ A : Bool → Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) K, ∀ x : Fin n → Bool,
      (∃ y : Fin k → Bool, Matrix.det (fun i j => A (Sum.elim x y i) i j) ≠ 0) ↔
        (Finset.univ.filter (fun i => x i = true)).card = r := by
  classical
  let t := k/2
  let J := Fin t
  let P := Fin (r+t) → K
  let Q := Fin (n-r+t) → K
  let u : Labels n J → P := Sum.elim p (fun b => h b.1 b.2)
  have bases (s : Finset (Fin n)) (hs : s.card = r) :
      ∃ y : J → Bool, LinearIndependent K (u ∘ chosen s y) := by
    obtain ⟨y,hy⟩ := pres s hs
    refine ⟨y,?_⟩
    convert! hy using 1
    funext i
    cases i <;> rfl
  have spans (s : Finset (Fin n)) (hs : s.card = r) (y : J → Bool)
      (hy : LinearIndependent K (u ∘ chosen s y)) :
      span K (Set.range (fun i : ↥(wordSet s y) => u i)) = ⊤ := by
    rw [chosen_range]
    exact hy.span_eq_top_of_card_eq_finrank' (by simp [hs,P,J])
  obtain ⟨s0,_,hs0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := r) (by simpa using hr.le)
  obtain ⟨y0,hy0⟩ := bases s0 hs0
  have hu : span K (Set.range u) = ⊤ := by
    apply top_unique
    rw [← spans s0 hs0 y0 hy0]
    exact span_mono (by rintro _ ⟨j,rfl⟩; exact ⟨_,rfl⟩)
  have total : n-r+t + finrank K P = Fintype.card (Labels n J) := by
    simp [P,J,Labels]
    omega
  obtain ⟨w,hw⟩ := complement_vectors u hu (n-r+t) total
  have selector : Selector K n r (J ⊕ J) (P × Q) := by
    refine ⟨banks (K:=K) u w,fun x => ?_⟩
    let s := Finset.univ.filter (fun i => x i = true)
    change (∃ y, LinearIndependent K (fun i => banks (K:=K) u w (Sum.elim x y i) i)) ↔ s.card = r
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨hp,hq⟩ := (independent_banks u w x y).mp hy
      have left : s.card+t ≤ r+t := by
        have cc : Fintype.card (↥s ⊕ J) ≤ finrank K P := hp.fintype_card_le_finrank
        simpa only [Fintype.card_sum,Fintype.card_coe,P,J,Module.finrank_fin_fun,Fintype.card_fin] using cc
      have right : (n-s.card)+t ≤ n-r+t := by
        have cc : Fintype.card (↥(sᶜ) ⊕ J) ≤ finrank K Q := hq.fintype_card_le_finrank
        simpa only [Fintype.card_sum,Fintype.card_coe,Q,J,Module.finrank_fin_fun,
          Finset.card_compl,Fintype.card_fin] using cc
      have bound : s.card ≤ n := by simpa using Finset.card_le_univ s
      omega
    · intro hs
      obtain ⟨y,hy⟩ := bases s hs
      have dual := hw _ (spans s hs y hy)
      rw [wordSet_compl] at dual
      let z : J ⊕ J → Bool := Sum.elim y (fun j => !(y j))
      exact ⟨z,(independent_banks u w x z).mpr ⟨hy,li_from_word w dual⟩⟩
  let d := k-2*t
  have hports : Fintype.card ((J ⊕ J) ⊕ Fin d) = k := by
    simp [J,d,t]
    omega
  have hspace : finrank K ((P × Q) × (Fin d → K)) = n+k := by
    simp [P,Q,d,t,Module.finrank_prod]
    omega
  exact selector_matrix hports hspace (pad_selector d selector)

end Previous

open Module Submodule Finset

def geom (q r : ℕ) : ℕ := ∑ j ∈ range r, q ^ j

theorem geom_succ (q r : ℕ) : geom q (r+1) = geom q r + q^r := by
  exact sum_range_succ _ _

theorem geom_mono (q : ℕ) : Monotone (geom q) :=
  monotone_nat_of_le_succ (fun i => by rw [geom_succ]; omega)

theorem pow_ge_count {q : ℕ} (hq : 2 ≤ q) (t : ℕ) : t+1 ≤ q^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul ih hq]

theorem geom_cost {q : ℕ} (hq : 2 ≤ q) (s : ℕ) :
    1 + s*q ≤ geom q (s+1) := by
  induction s with
  | zero => simp [geom]
  | succ s ih =>
    rw [geom_succ q (s+1), Nat.succ_mul]
    have hp : 1 ≤ q^s := Nat.one_le_pow _ _ (by omega)
    have he : q ≤ q^(s+1) := by
      rw [pow_succ]; simpa using Nat.mul_le_mul_right q hp
    omega

variable {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Finite W]

noncomputable def points (M : Submodule K W) : Finset (Projectivization K W) := by
  classical
  letI := Fintype.ofFinite (Projectivization K M)
  exact univ.map ⟨Projectivization.map M.subtype M.injective_subtype,
    Projectivization.map_injective M.subtype M.injective_subtype⟩

theorem card_points (M : Submodule K W) :
    (points M).card = geom (Fintype.card K) (finrank K M) := by
  classical
  letI := Fintype.ofFinite (Projectivization K M)
  simp only [points, card_map, card_univ]
  rw [Fintype.card_eq_nat_card, Projectivization.card_of_finrank K M rfl]
  simp [geom, Nat.card_eq_fintype_card]

theorem mem_points (M : Submodule K W) (p : Projectivization K W) :
    p ∈ points M ↔ p.rep ∈ M := by
  classical
  letI := Fintype.ofFinite (Projectivization K M)
  constructor
  · intro hp
    obtain ⟨u, _, hu⟩ := mem_map.mp hp
    change Projectivization.map M.subtype M.injective_subtype u = p at hu
    induction u using Projectivization.ind with
    | h x hx =>
      subst p
      rw [Projectivization.map_mk]
      obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep (K:=K) (x:W)
        (by simpa using hx)
      change (Projectivization.mk K (x:W) _).rep ∈ M
      rw [← ha]
      exact M.smul_mem (a:K) x.property
  · intro h
    let x : M := ⟨p.rep,h⟩
    have hx : x ≠ 0 := fun he => p.rep_ne_zero (congrArg Subtype.val he)
    apply Finset.mem_map.mpr
    refine ⟨Projectivization.mk K x hx,mem_univ _,?_⟩
    exact p.mk_rep

theorem points_disjoint {M N : Submodule K W} (h : Disjoint M N) :
    Disjoint (points M) (points N) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  exact p.rep_ne_zero ((Submodule.disjoint_def.mp h) p.rep
    ((mem_points _ _).mp hp) ((mem_points _ _).mp hq))

theorem count_directions {ι : Type*} [Fintype ι] (p : ι → W)
    (h0 : ∀ i, p i ≠ 0)
    (h2 : ∀ i j, i ≠ j → ∀ c : K, c • p j ≠ p i) :
    Fintype.card ι ≤ geom (Fintype.card K) (finrank K W) := by
  classical
  let f (i : ι) := Projectivization.mk K (p i) (h0 i)
  have inj : Function.Injective f := by
    intro i j he
    by_contra hn
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp he
    exact h2 i j hn c hc
  letI := Fintype.ofFinite (Projectivization K W)
  have h := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_eq_nat_card (α:=Projectivization K W),
    Projectivization.card_of_finrank K W rfl, Nat.card_eq_fintype_card] at h

open Module Submodule Finset

variable {K W J : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [DecidableEq J]

def line (K : Type*) [Field K] {W : Type*} [AddCommGroup W] [Module K W] (a b : W) :=
  Submodule.span K ({a,b} : Set W)

theorem left_mem (a b : W) : a ∈ line K a b := subset_span (by simp)
theorem right_mem (a b : W) : b ∈ line K a b := subset_span (by simp)

theorem line_le {a b : W} {M : Submodule K W} : line K a b ≤ M ↔ a ∈ M ∧ b ∈ M := by
  simp [line, Submodule.span_le, Set.insert_subset_iff]

theorem dim_line_le (a b : W) : finrank K (line K a b) ≤ 2 := by
  classical
  have he : ({a,b}:Set W) = Set.range ![a,b] := by simp [Set.pair_comm]
  rw [line,he]
  simpa only [Fintype.card_fin, Set.finrank] using finrank_range_le_card (R:=K) ![a,b]

def family (K : Type*) [Field K] {W J : Type*} [AddCommGroup W] [Module K W]
    (h : J → Bool → W) (B : Finset J) : Submodule K W :=
  B.sup (fun j => line K (h j false) (h j true))

@[simp] theorem family_single (h : J → Bool → W) (i : J) :
    family K h {i} = line K (h i false) (h i true) := Finset.sup_singleton

@[simp] theorem family_empty (h : J → Bool → W) : family K h ∅ = ⊥ := Finset.sup_empty

theorem family_mem (h : J → Bool → W) {B : Finset J} {j : J} (hj : j ∈ B) (b : Bool) :
    h j b ∈ family K h B := by
  apply (Finset.le_sup (f:=fun j => line K (h j false) (h j true)) hj)
  cases b
  · exact left_mem _ _
  · exact right_mem _ _

def Pres {n : ℕ} (K : Type*) [Field K] {J W : Type*} [AddCommGroup W] [Module K W]
    (p : Fin n → W) (h : J → Bool → W) : Prop :=
  ∀ s : Finset (Fin n), s.card = 2 → ∃ y : J → Bool,
    LinearIndependent K (Sum.elim (fun i : ↥s => p i.val) (fun j => h j (y j)))

theorem rank_witness {n : ℕ} {p : Fin n → W} {h : J → Bool → W}
    (pres : Pres K p h) {i j : Fin n} (hne : i ≠ j) (B : Finset J) :
    B.card + 2 ≤ finrank K ↥(family K h B ⊔ line K (p i) (p j)) := by
  classical
  let s : Finset (Fin n) := {i,j}
  have hs : s.card = 2 := by simp [s,hne]
  obtain ⟨y,hy⟩ := pres s hs
  let re : ↥s ⊕ ↥B → ↥s ⊕ J := Sum.map id Subtype.val
  have hinj : Function.Injective re := Sum.map_injective.mpr ⟨Function.injective_id,Subtype.val_injective⟩
  have hl := hy.comp re hinj
  let M := family K h B ⊔ line K (p i) (p j)
  let f := Sum.elim (fun a : ↥s => p a.val) (fun a : J => h a (y a)) ∘ re
  have hm : span K (Set.range f) ≤ M := by
    apply span_le.mpr
    rintro _ ⟨a,rfl⟩
    cases a with
    | inl a =>
      have ha : a.val = i ∨ a.val = j := Finset.mem_insert.mp a.property |>.imp_right Finset.mem_singleton.mp
      change p a.val ∈ M
      apply (le_sup_right : line K (p i) (p j) ≤ M)
      rcases ha with ha | ha
      · rw [ha]; exact left_mem _ _
      · rw [ha]; exact right_mem _ _
    | inr a =>
      exact (le_sup_left : family K h B ≤ M) (family_mem h a.property (y a.val))
  have hh := (finrank_span_eq_card hl).symm.le.trans (Submodule.finrank_mono hm)
  simpa [hs,add_comm] using hh

theorem rank_sup_le (M N : Submodule K W) :
    finrank K ↥(M ⊔ N) ≤ finrank K M + finrank K N := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq M N
  omega

theorem quotient_separates {n : ℕ} (hn : 2 ≤ n) (p : Fin n → W) (M : Submodule K W)
    (sep : ∀ i j, i ≠ j → finrank K M + 2 ≤ finrank K ↥(M ⊔ line K (p i) (p j))) :
    (∀ i, M.mkQ (p i) ≠ 0) ∧
    (∀ i j, i ≠ j → ∀ c : K, c • M.mkQ (p j) ≠ M.mkQ (p i)) := by
  classical
  have aux (i j : Fin n) (hne : i ≠ j) (c : K) (hc : c • M.mkQ (p j) = M.mkQ (p i)) : False := by
    have hd : p i - c • p j ∈ M := by
      apply (Submodule.Quotient.mk_eq_zero M).mp
      change M.mkQ (p i - c • p j) = 0
      rw [map_sub,map_smul,hc,sub_self]
    let N := M ⊔ K ∙ p j
    have hj : p j ∈ N := (le_sup_right : K ∙ p j ≤ N) (mem_span_singleton_self _)
    have hi : p i ∈ N := by
      simpa using N.add_mem ((le_sup_left : M ≤ N) hd) (N.smul_mem c hj)
    have hle : M ⊔ line K (p i) (p j) ≤ N := sup_le le_sup_left (line_le.mpr ⟨hi,hj⟩)
    have hs := (sep i j hne).trans (Submodule.finrank_mono hle)
    have hb := rank_sup_le M (K ∙ p j)
    have hp : finrank K (K ∙ p j) ≤ 1 := (finrank_span_le_card (R:=K) ({p j} : Set W)).trans (by simp)
    change _ ≤ finrank K ↥(M ⊔ K ∙ p j) at hs
    omega
  refine ⟨?_,fun i j he c => aux i j he c⟩
  intro i hi
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have hab : a ≠ b := by intro he; have := congrArg Fin.val he; simp [a,b] at this
  obtain ⟨j,hj⟩ : ∃ j, i ≠ j := by
    by_cases he : i = a
    · exact ⟨b,he ▸ hab⟩
    · exact ⟨a,he⟩
  exact aux i j hj 0 (by simp [hi])

open Module Submodule Finset

theorem maximal_blocks {J K W : Type*} [Fintype J] [DecidableEq J] [Field K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (U : Finset J → Submodule K W) (hmono : Monotone U)
    (hjoin : ∀ B C, U (B ∪ C) = U B ⊔ U C)
    (hone : ∀ i, finrank K (U {i}) ≤ 2)
    (hstrict : ∀ B : Finset J, B.Nonempty → B.card+1 ≤ finrank K (U B)) :
    ∃ parts : Finset (Finset J),
      parts.biUnion id = univ ∧
      (↑parts : Set (Finset J)).PairwiseDisjoint id ∧
      (↑parts : Set (Finset J)).PairwiseDisjoint U ∧
      ∀ B ∈ parts, B.Nonempty ∧ finrank K (U B) = B.card+1 := by
  classical
  let near (B : Finset J) := B.Nonempty ∧ finrank K (U B) = B.card+1
  let parts : Finset (Finset J) := univ.filter (fun B => near B ∧ ∀ C, near C → B ⊆ C → C ⊆ B)
  have in_parts (B : Finset J) : B ∈ parts ↔
      near B ∧ ∀ C, near C → B ⊆ C → C ⊆ B := by simp [parts]
  have cover (i : J) : ∃ B ∈ parts, i ∈ B := by
    let choices : Finset (Finset J) := univ.filter (fun B => i ∈ B ∧ near B)
    have single : near {i} := by
      refine ⟨singleton_nonempty _,?_⟩
      have h := hstrict {i} (singleton_nonempty _)
      simpa using (show finrank K (U {i}) = 2 by simpa using (hone i).antisymm (by simpa using h))
    have hc : choices.Nonempty := ⟨{i},by simpa [choices] using single⟩
    obtain ⟨B,hB,hmax⟩ := exists_max_image choices card hc
    have hb : i ∈ B ∧ near B := by simpa [choices] using hB
    refine ⟨B,(in_parts B).mpr ⟨hb.2,?_⟩,hb.1⟩
    intro C hC hBC
    have hc' : C ∈ choices := by simpa [choices] using And.intro (hBC hb.1) hC
    exact (eq_of_subset_of_card_le hBC (hmax C hc')).ge
  have merge (B C : Finset J) (hb : B ∈ parts) (hc : C ∈ parts)
      (hu : near (B ∪ C)) : B = C := by
    apply Subset.antisymm
    · exact subset_union_left.trans (((in_parts C).mp hc).2 _ hu subset_union_right)
    · exact subset_union_right.trans (((in_parts B).mp hb).2 _ hu subset_union_left)
  have near_union (B C : Finset J) (hb : B ∈ parts) (hc : C ∈ parts)
      (hi : (B ∩ C).card+1 ≤ finrank K ↥(U B ⊓ U C)) : near (B ∪ C) := by
    obtain ⟨⟨hb0,hb1⟩,_⟩ := (in_parts B).mp hb
    obtain ⟨⟨_,hc1⟩,_⟩ := (in_parts C).mp hc
    have hne : (B ∪ C).Nonempty := hb0.mono subset_union_left
    refine ⟨hne,?_⟩
    have hlow := hstrict _ hne
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (U B) (U C)
    have hcard := card_union_add_card_inter B C
    rw [← hjoin] at hdim
    omega
  have pair : (↑parts : Set (Finset J)).PairwiseDisjoint id := by
    intro B hb C hc hne
    change Disjoint B C
    by_contra hn
    obtain ⟨i,hiB,hiC⟩ := Finset.not_disjoint_iff.mp hn
    have hi : (B ∩ C).Nonempty := ⟨i,mem_inter.mpr ⟨hiB,hiC⟩⟩
    have hle : U (B ∩ C) ≤ U B ⊓ U C :=
      le_inf (hmono inter_subset_left) (hmono inter_subset_right)
    exact hne (merge B C hb hc (near_union B C hb hc
      ((hstrict _ hi).trans (Submodule.finrank_mono hle))))
  refine ⟨parts,?_,pair,?_,fun B hB => ((in_parts B).mp hB).1⟩
  · ext i
    simpa using cover i
  · intro B hb C hc hne
    by_contra hn
    have hnebot : U B ⊓ U C ≠ ⊥ := fun he => hn (disjoint_iff.mpr he)
    have hpos : 0 < finrank K ↥(U B ⊓ U C) :=
      Nat.pos_of_ne_zero (fun h => hnebot (Submodule.finrank_eq_zero.mp h))
    have hzero : B ∩ C = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (pair hb hc hne)
    exact hne (merge B C hb hc (near_union B C hb hc (by rw [hzero,card_empty]; omega)))

open Module Submodule Finset

theorem mem_mk_points {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [Finite W] (M : Submodule K W) (x : W) (hx : x ≠ 0) :
    Projectivization.mk K x hx ∈ points M ↔ x ∈ M := by
  rw [mem_points]
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep (K:=K) x hx
  rw [← ha]
  exact M.smul_mem_iff' a

theorem upper_capacity {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [Finite W] [FiniteDimensional K W] {n t : ℕ} (hn : 3 ≤ n) (hW : finrank K W = t+2)
    (p : Fin n → W) (h : Fin t → Bool → W) (pres : Pres K p h) :
    n + t * Fintype.card K ≤ geom (Fintype.card K) (t+2) := by
  classical
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  let U := family K h
  have hm : Monotone U := fun _ _ hab => Finset.sup_mono hab
  have hu : ∀ B C, U (B ∪ C) = U B ⊔ U C := fun _ _ => Finset.sup_union
  have h1 : ∀ i, finrank K (U {i}) ≤ 2 := by
    intro i
    change finrank K (family K h {i}) ≤ 2
    rw [family_single]
    exact dim_line_le (K:=K) (h i false) (h i true)
  have pair (B : Finset (Fin t)) (i j : Fin n) (ne : i ≠ j) :
      B.card+2 ≤ finrank K ↥(U B ⊔ line K (p i) (p j)) := rank_witness pres ne B
  let i₀ : Fin n := ⟨0,by omega⟩
  let i₁ : Fin n := ⟨1,by omega⟩
  have hi : i₀ ≠ i₁ := by intro e; have := congrArg Fin.val e; simp [i₀,i₁] at this
  have hlo (B : Finset (Fin t)) : B.card ≤ finrank K (U B) := by
    have a := (pair B i₀ i₁ hi).trans (rank_sup_le _ _)
    have b := dim_line_le (K:=K) (p i₀) (p i₁)
    omega
  have projected (B : Finset (Fin t)) (he : finrank K (U B) = B.card) :=
    quotient_separates (K:=K) (by omega : 2 ≤ n) p (U B)
      (fun i j ne => he ▸ pair B i j ne)
  by_cases tight : ∃ B : Finset (Fin t), B.Nonempty ∧ finrank K (U B) = B.card
  · obtain ⟨B,hB,hd⟩ := tight
    obtain ⟨h0,h2⟩ := projected B hd
    letI : Finite (W ⧸ U B) := Finite.of_surjective _ (U B).mkQ_surjective
    have hc := count_directions (fun i => (U B).mkQ (p i)) h0 h2
    rw [Fintype.card_fin] at hc
    have hquot := (U B).finrank_quotient_add_finrank
    rw [hW,hd] at hquot
    have hb : 0 < B.card := Finset.card_pos.mpr hB
    have bound := hc.trans (geom_mono q (show finrank K (W ⧸ U B) ≤ t+1 by omega))
    have grow := pow_ge_count hq t
    have hp : t*q ≤ q^(t+1) := by rw [pow_succ]; exact Nat.mul_le_mul_right q (by omega)
    change n + t*q ≤ geom q ((t+1)+1)
    rw [geom_succ]
    omega
  have hs (B : Finset (Fin t)) (hb : B.Nonempty) : B.card+1 ≤ finrank K (U B) := by
    have hne : finrank K (U B) ≠ B.card := fun he => tight ⟨B,hb,he⟩
    have := hlo B
    omega
  obtain ⟨parts,hcover,hindices,hspaces,hblock⟩ := maximal_blocks U hm hu h1 hs
  obtain ⟨p0,p2⟩ := projected ∅ (by change finrank K (family K h ∅) = 0; rw [family_empty,finrank_bot])
  have nz (i : Fin n) : p i ≠ 0 := fun hi => p0 i (by simp [hi])
  let f (i : Fin n) : Projectivization K W := Projectivization.mk K (p i) (nz i)
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hn
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp he
    apply p2 i j hn c
    rw [← map_smul,hc]
  letI := Fintype.ofFinite (Projectivization K W)
  let vis := univ.image f
  have hv : vis.card = n := by simp [vis,card_image_of_injective _ hinj]
  have single (B : Finset (Fin t)) (hB : B ∈ parts) : ((points (U B)) ∩ vis).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_inter.mp ha).2
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_inter.mp hb).2
    by_contra he
    have ne : i ≠ j := fun e => he (congrArg f e)
    have pia := (mem_mk_points (U B) (p i) (nz i)).mp (mem_inter.mp ha).1
    have pja := (mem_mk_points (U B) (p j) (nz j)).mp (mem_inter.mp hb).1
    have hh := pair B i j ne
    rw [sup_eq_left.mpr (line_le.mpr ⟨pia,pja⟩),(hblock B hB).2] at hh
    omega
  let unused (B : Finset (Fin t)) := points (U B) \ vis
  have cost (B : Finset (Fin t)) (hB : B ∈ parts) : B.card*q ≤ (unused B).card := by
    have eq := card_sdiff_add_card_inter (points (U B)) vis
    rw [card_points,(hblock B hB).2] at eq
    have c := geom_cost hq B.card
    have s := single B hB
    change _ ≤ (points (U B) \ vis).card
    change _ = geom q _ at eq
    omega
  have d : (↑parts : Set (Finset (Fin t))).PairwiseDisjoint unused := by
    intro B hb C hc hne
    exact (points_disjoint (hspaces hb hc hne)).mono sdiff_subset sdiff_subset
  have dt : (parts.biUnion unused) ⊆ univ \ vis := by
    intro x hx
    obtain ⟨B,_,hx⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
  have total := card_le_card dt
  rw [card_biUnion d] at total
  have cardB : ∑ B ∈ parts, B.card = t := by
    have he := card_biUnion hindices
    rw [hcover] at he
    simpa using he.symm
  have hb : t*q ≤ (univ \ vis).card := by
    rw [← cardB,Finset.sum_mul]
    exact (Finset.sum_le_sum cost).trans total
  have all := Finset.card_sdiff_add_card_eq_card (subset_univ vis)
  have ctot : (univ : Finset (Projectivization K W)).card = geom q (t+2) := by
    rw [card_univ,Fintype.card_eq_nat_card,Projectivization.card_of_finrank K W hW]
    simp [geom,q,Nat.card_eq_fintype_card]
  rw [hv,ctot] at all
  change n+t*q ≤ geom q (t+2)
  omega

open Module Submodule Finset

abbrev Space (K : Type*) (t : ℕ) := Fin (2+t) → K

def axis (K : Type*) [Field K] {t : ℕ} (a : ℕ) : Space K t :=
  fun i => if i.val = a then 1 else 0

def chain (K : Type*) [Field K] {t : ℕ} (j : Fin t) (b : Bool) : Space K t :=
  if b then axis K j.val + axis K (j.val+2) else axis K (j.val+1)

theorem chain_dim {K : Type*} [Field K] {t : ℕ} (j : Fin t) :
    finrank K (family K (chain K) {j}) = 2 := by
  classical
  let a := chain K j false
  let b := chain K j true
  let m : Fin (2+t) := ⟨j.val+1,by omega⟩
  let l : Fin (2+t) := ⟨j.val,by omega⟩
  have ha : a ≠ 0 := by
    intro he
    have hh := congrFun he m
    simpa [a,chain,axis,m] using hh
  have hind : LinearIndependent K ![a,b] := by
    apply (LinearIndependent.pair_iff' ha).mpr
    intro c he
    have hh := congrFun he l
    simpa [a,b,chain,axis,l] using hh
  have hd := finrank_span_eq_card hind
  have eq : Set.range ![a,b] = ({a,b} : Set (Space K t)) := by simp [Set.pair_comm]
  rw [eq,Fintype.card_fin] at hd
  rw [family_single]
  exact hd

theorem chain_large {K : Type*} [Field K] {t : ℕ} (B : Finset (Fin t)) (hb : 2 ≤ B.card) :
    B.card+2 ≤ finrank K (family K (chain K) B) := by
  classical
  have non : B.Nonempty := Finset.card_pos.mp (by omega)
  let l := B.min' non
  let r := B.max' non
  have hl : l ∈ B := B.min'_mem non
  have hr : r ∈ B := B.max'_mem non
  have low (a : ↥B) : l.val ≤ a.val.val := Finset.min'_le B _ a.property
  have high (a : ↥B) : a.val.val ≤ r.val := Finset.le_max' B _ a.property
  have hlt : l.val < r.val := by
    by_contra! hbad
    have c : B.card ≤ 1 := Finset.card_le_one.mpr (by
      intro a ha b hbb
      exact Fin.ext (by have := low ⟨a,ha⟩; have := high ⟨a,ha⟩;
                        have := low ⟨b,hbb⟩; have := high ⟨b,hbb⟩; dsimp at *; omega))
    omega
  let f : ↥B ⊕ Bool → Space K t := Sum.elim (fun a => chain K a.val false)
    (fun b => if b then chain K r true else chain K l true)
  have hf : LinearIndependent K f := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have row (k : Fin (2+t)) :
        (∑ a : ↥B, c (.inl a) * axis K (a.val.val+1) k) +
        (c (.inr true) * (axis K r.val k + axis K (r.val+2) k) +
         c (.inr false) * (axis K l.val k + axis K (l.val+2) k)) = 0 := by
      have eq := congrFun hc k
      simpa [f,Fintype.sum_sum_type,Fintype.sum_bool,Finset.sum_apply,chain,Pi.smul_apply,
        smul_eq_mul] using eq
    have zL : c (.inr false) = 0 := by
      let k : Fin (2+t) := ⟨l.val,by omega⟩
      have hh := row k
      have hz (a : ↥B) : axis K (a.val.val+1) k = 0 := by
        have := low a
        simp [axis,k,show l.val ≠ a.val.val+1 by omega]
      simp only [hz,mul_zero,Finset.sum_const_zero,zero_add] at hh
      simpa [axis,k,show l.val ≠ r.val by omega,show l.val ≠ r.val+2 by omega] using hh
    have zR : c (.inr true) = 0 := by
      let k : Fin (2+t) := ⟨r.val+2,by omega⟩
      have hh := row k
      have hz (a : ↥B) : axis K (a.val.val+1) k = 0 := by
        have := high a
        simp [axis,k,show r.val+2 ≠ a.val.val+1 by omega]
      simp only [hz,mul_zero,Finset.sum_const_zero,zero_add] at hh
      simpa [axis,k,zL] using hh
    cases i with
    | inr b => cases b <;> assumption
    | inl a =>
      let k : Fin (2+t) := ⟨a.val.val+1,by omega⟩
      have hh := row k
      simp only [zR,zL,zero_mul,add_zero,zero_add] at hh
      rw [Finset.sum_eq_single a] at hh
      · simpa [axis,k] using hh
      · intro b _ hne
        have he : a.val.val ≠ b.val.val := fun hh => hne (Subtype.ext (Fin.ext hh.symm))
        simp [axis,k,he]
      · simp
  have bound := finrank_span_eq_card hf
  have hsub : span K (Set.range f) ≤ family K (chain K) B := by
    apply span_le.mpr
    rintro _ ⟨v,rfl⟩
    cases v with
    | inl a => exact family_mem _ a.property false
    | inr b => cases b
               · exact family_mem _ hl true
               · exact family_mem _ hr true
  simpa using bound.symm.le.trans (Submodule.finrank_mono hsub)

theorem chain_disjoint {K : Type*} [Field K] {t : ℕ} {i j : Fin t} (hij : i ≠ j) :
    Disjoint (family K (chain K) {i}) (family K (chain K) {j}) := by
  have eq : ({i,j}:Finset (Fin t)) = {i} ∪ {j} := by simp
  have big := chain_large (K:=K) {i,j} (by simp [hij])
  rw [Finset.card_pair hij,eq] at big
  have un : family K (chain K) ({i} ∪ {j}) =
      family K (chain K) {i} ⊔ family K (chain K) {j} := Finset.sup_union
  rw [un] at big
  have d := Submodule.finrank_sup_add_finrank_inf_eq (family K (chain K) {i})
    (family K (chain K) {j})
  rw [chain_dim,chain_dim] at d
  exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega))

open Module Submodule Finset

theorem select_visible {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [Finite W] [FiniteDimensional K W] {n t : ℕ} (hW : finrank K W = t+2)
    (L : Fin t → Submodule K W) (dim : ∀ j, finrank K (L j) = 2)
    (cap : n+t*Fintype.card K ≤ geom (Fintype.card K) (t+2)) :
    ∃ f : Fin n ↪ Projectivization K W,
      ∀ j a b, (f a).rep ∈ L j → (f b).rep ∈ L j → a = b := by
  classical
  let q := Fintype.card K
  letI := Fintype.ofFinite (Projectivization K W)
  have lc (j : Fin t) : (points (L j)).card = q+1 := by
    rw [card_points,dim]
    simp [geom,q,Finset.sum_range_succ,Nat.add_comm]
  have has (j : Fin t) : (points (L j)).Nonempty := card_pos.mp (by rw [lc]; omega)
  choose a ha using has
  let cut (j : Fin t) := (points (L j)).erase (a j)
  let dropped := univ.biUnion cut
  have cutcard (j : Fin t) : (cut j).card = q := by
    rw [show (cut j).card = (points (L j)).card - 1 from card_erase_of_mem (ha j),lc]
    omega
  have total : dropped.card ≤ t*q := by
    have hh := (card_biUnion_le (s:=(univ : Finset (Fin t))) (t:=cut))
    change (univ.biUnion cut).card ≤ t*q
    simpa [cutcard] using hh
  let avail : Finset (Projectivization K W) := univ \ dropped
  have he := card_sdiff_add_card_eq_card (subset_univ dropped)
  have ct : (univ : Finset (Projectivization K W)).card = geom q (t+2) := by
    rw [card_univ,Fintype.card_eq_nat_card,Projectivization.card_of_finrank K W hW]
    simp [geom,q,Nat.card_eq_fintype_card]
  rw [ct] at he
  have enough : Fintype.card (Fin n) ≤ Fintype.card ↥avail := by
    rw [Fintype.card_fin,Fintype.card_coe]
    change n ≤ (univ \ dropped).card
    change n+t*q ≤ geom q (t+2) at cap
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le enough
  let f : Fin n ↪ Projectivization K W := e.trans (Function.Embedding.subtype _)
  have only (i : Fin n) (j : Fin t) (hm : (f i).rep ∈ L j) : f i = a j := by
    have hv := (e i).property
    have hnot : f i ∉ dropped := (mem_sdiff.mp hv).2
    by_contra hn
    apply hnot
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_erase.mpr ⟨hn,(mem_points _ _).mpr hm⟩⟩
  exact ⟨f,fun j i k hi hk => f.injective ((only i j hi).trans (only k j hk).symm)⟩

open Module Submodule Finset

open Previous.Previous

theorem two_indep {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {n : ℕ}
    (f : Fin n ↪ Projectivization K W) (I : Finset (Fin n)) (hi : I.card = 2) :
    LinearIndependent K (fun a : ↥I => (f a.val).rep) := by
  classical
  let e := Fintype.equivFinOfCardEq (show Fintype.card ↥I = 2 by simpa using hi)
  let g (z : Fin 2) := f (e.symm z).val
  have hne : g 0 ≠ g 1 := by
    intro he
    have he' := e.symm.injective (Subtype.ext (f.injective he))
    exact (by decide : (0:Fin 2) ≠ 1) he'
  have h := Projectivization.linearIndependent_pair_iff_ne.mpr hne
  have h' : LinearIndependent K (fun z : Fin 2 => (g z).rep) := by
    convert! h using 1
    funext z
    fin_cases z <;> rfl
  simpa [g,Function.comp_def] using h'.comp e e.injective

theorem complete_visible {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {n t : ℕ} (h : Fin t → Bool → W)
    (f : Fin n ↪ Projectivization K W)
    (dim : ∀ j, finrank K (family K h {j}) = 2)
    (large : ∀ B : Finset (Fin t), 2 ≤ B.card → B.card+2 ≤ finrank K (family K h B))
    (isolated : ∀ j a b, (f a).rep ∈ family K h {j} → (f b).rep ∈ family K h {j} → a = b) :
    Pres K (fun i => (f i).rep) h := by
  classical
  intro I hI
  let A : ↥I ⊕ Fin t → Finset W := Sum.elim (fun a => {(f a.val).rep})
    (fun j => {h j false,h j true})
  have good : Rado.Good K A := by
    intro S
    let M := span K (Rado.un A S)
    have inc (i) (hi : i ∈ S) : (↑(A i) : Set W) ⊆ M := by
      intro v hv
      apply subset_span
      exact Set.mem_iUnion₂.mpr ⟨i,hi,hv⟩
    have lvis (a : ↥I) (ha : a ∈ S.toLeft) : (f a.val).rep ∈ M :=
      inc (.inl a) (mem_toLeft.mp ha) (by simp [A])
    have hid (B : Finset (Fin t)) (hb : B ⊆ S.toRight) : family K h B ≤ M := by
      apply Finset.sup_le
      intro j hj
      apply line_le.mpr
      have H := inc (.inr j) (mem_toRight.mp (hb hj))
      exact ⟨H (by simp [A]),H (by simp [A])⟩
    have hvl : S.toLeft.card ≤ finrank K M := by
      have hli := (two_indep f I hI).comp (Subtype.val : ↥S.toLeft → ↥I) Subtype.val_injective
      have hle : span K (Set.range ((fun a : ↥I => (f a.val).rep) ∘
          (Subtype.val : ↥S.toLeft → ↥I))) ≤ M := by
        apply span_le.mpr
        rintro _ ⟨a,rfl⟩
        exact lvis _ a.property
      simpa only [Fintype.card_coe] using (finrank_span_eq_card hli).symm.le.trans (Submodule.finrank_mono hle)
    have card := Finset.card_toLeft_add_card_toRight (u:=S)
    have hvc : S.toLeft.card ≤ 2 := (card_le_univ _).trans (by simp [hI])
    change S.card ≤ finrank K M
    by_cases hlarge : 2 ≤ S.toRight.card
    · have hh := (large _ hlarge).trans (Submodule.finrank_mono (hid _ Subset.rfl))
      omega
    by_cases hz : S.toRight.card = 0
    · omega
    have hs : S.toRight.card = 1 := by omega
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hs
    have hle := hid {j} (by rw [hj])
    have hdim := (dim j).ge.trans (Submodule.finrank_mono hle)
    by_contra! hbad
    have heq : family K h {j} = M := Submodule.eq_of_le_of_finrank_le hle (by rw [dim]; omega)
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < S.toLeft.card by omega)
    apply hab
    exact Subtype.ext (isolated j a.val b.val (heq ▸ lvis a ha) (heq ▸ lvis b hb))
  obtain ⟨v,hv,ind⟩ := Rado.rado_aux _ A rfl good
  have left (a : ↥I) : v (.inl a) = (f a.val).rep := by simpa [A] using hv (.inl a)
  have right (j : Fin t) : ∃ b, h j b = v (.inr j) := by
    have hh : v (.inr j) = h j false ∨ v (.inr j) = h j true :=
      Finset.mem_insert.mp (hv (.inr j)) |>.imp_right Finset.mem_singleton.mp
    rcases hh with hh | hh
    · exact ⟨false,hh.symm⟩
    · exact ⟨true,hh.symm⟩
  choose y hy using right
  refine ⟨y,?_⟩
  convert! ind using 1
  funext a
  cases a with
  | inl a => exact (left a).symm
  | inr j => exact hy j

end PEqualNP.Outside.L_lib_2704

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_2704 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (K : Type) [Field K] [Fintype K] (n k : Nat), 3 ≤ n →
  let t := k/2
  let V := Sum (Fin n) (Fin k)
  (∃ A : Bool → Matrix V V K, ∀ x : Fin n → Bool,
    (∃ y : Fin k → Bool,
      Matrix.det (fun i j : V => A (Sum.elim x y i) i j) ≠ 0) ↔
      (Finset.univ.filter (fun i => x i = true)).card = 2) ↔
  n + t * Fintype.card K ≤ ∑ j ∈ Finset.range (t+2), (Fintype.card K)^j) := by
  classical
  dsimp only
  intro K _ _ n k hn
  let t := k/2
  let W := PEqualNP.Outside.L_lib_2704.Space K t
  have hr : 2 < n := by omega
  have hd : Module.finrank K W = t+2 := by simp [W,PEqualNP.Outside.L_lib_2704.Space,Nat.add_comm]
  constructor
  · rintro ⟨A,hex⟩
    obtain ⟨p,h,rep⟩ := PEqualNP.Outside.L_lib_2704.Previous.presentation_of_selector hr A (fun x =>
      PEqualNP.Outside.L_lib_2704.Previous.Previous.selector_decisions
        (fun (y : Fin k → Bool) (i j : Fin n ⊕ Fin k) => A (Sum.elim x y i) i j) x 2 (hex x))
    exact PEqualNP.Outside.L_lib_2704.upper_capacity hn hd p h rep
  · intro cap
    let h := @PEqualNP.Outside.L_lib_2704.chain K _ t
    have dim (j : Fin t) : Module.finrank K (PEqualNP.Outside.L_lib_2704.family K h {j}) = 2 := PEqualNP.Outside.L_lib_2704.chain_dim j
    obtain ⟨f,hf⟩ := PEqualNP.Outside.L_lib_2704.select_visible (n:=n) hd (fun j => PEqualNP.Outside.L_lib_2704.family K h {j}) dim cap
    have rep := PEqualNP.Outside.L_lib_2704.complete_visible h f dim PEqualNP.Outside.L_lib_2704.chain_large hf
    obtain ⟨A,hex⟩ := PEqualNP.Outside.L_lib_2704.Previous.selector_of_presentation (k:=k) hr
      (fun i => (f i).rep) h rep
    refine ⟨A,fun x => ?_⟩
    exact PEqualNP.Outside.L_lib_2704.Previous.Previous.selector_decisions
      (fun (y : Fin k → Bool) (i j : Fin n ⊕ Fin k) => A (Sum.elim x y i) i j) x 2 (hex x)
