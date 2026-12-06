import Mathlib

namespace PEqualNP.Outside.L_lib_2686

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

end PEqualNP.Outside.L_lib_2686

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_2686 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (K : Type) [Field K] (n r k : Nat), 0 < r → r < n →
  let V := Sum (Fin n) (Fin k)
  ∀ A : Bool → Matrix V V K,
    (∀ x : Fin n → Bool,
      (∃ y : Fin k → Bool, Matrix.det (fun i j : V => A (Sum.elim x y i) i j) ≠ 0) ↔
        (Finset.univ.filter (fun i => x i = true)).card = r) →
    ∃ X : Finset (Fin k),
      let rows : Set (V → K) := {w |
        (∃ i : Fin n, w = A false (Sum.inl i)) ∨
        ∃ j ∈ X, ∃ b : Bool, w = A b (Sum.inr j)}
      Module.finrank K (Submodule.span K rows) + r = n + X.card) := by
  classical
  dsimp only
  intro K _ n r k _ hr A hex
  have norm (x : Fin n → Bool) :
      (∃ y : Fin k → Bool, Matrix.det (fun i j => A (Sum.elim x y i) i j) ≠ 0) ↔
        (Finset.univ.filter (fun i => x i = true)).card = r := by
    exact PEqualNP.Outside.L_lib_2686.selector_decisions
      (fun (y : Fin k → Bool) (i j : Fin n ⊕ Fin k) => A (Sum.elim x y i) i j) x r (hex x)
  exact PEqualNP.Outside.L_lib_2686.exact_cut_of_pinned_bound hr.le A (fun x => (norm x).mpr)
    (PEqualNP.Outside.L_lib_2686.rank_over_any_field hr A norm)
