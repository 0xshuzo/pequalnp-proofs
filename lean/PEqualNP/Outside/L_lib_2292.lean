import Mathlib

namespace PEqualNP.Outside.L_lib_2292_aux

noncomputable section

open Finset

open Classical

variable {n : ℕ}

abbrev U (n : ℕ) := Finset (Fin n)
abbrev Cost (n : ℕ) := Fin n → Bool → ℕ

variable [DecidableEq (Fin n)] [DecidableEq (U n)]

def ideal (le : Fin n → Fin n → Prop) (B J : U n) : Prop :=
  J ⊆ B ∧ ∀ x ∈ B, ∀ y ∈ J, le x y → x ∈ J

def score (c : Cost n) (B J : U n) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∑ x ∈ B, c x (decide (x ∈ J))

def opt (le : Fin n → Fin n → Prop) (c : Cost n) (mu : ℕ) : Finset (U n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter fun I => ideal le univ I ∧ score c univ I = mu

def col (O : Finset (U n)) (x : Fin n) : Finset (U n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  O.filter fun I => x ∈ I

def block (O : Finset (U n)) (x : Fin n) : U n :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter fun y => col O x = col O y

def blocks (O : Finset (U n)) : Finset (U n) :=
  univ.image (block O)

omit [DecidableEq (Fin n)] [DecidableEq (U n)] in
private theorem opt_mem {le : Fin n → Fin n → Prop} {c : Cost n} {mu : ℕ} {I : U n} :
    I ∈ opt le c mu ↔ ideal le univ I ∧ score c univ I = mu := by
  simp [opt]

omit [DecidableEq (Fin n)] in
private theorem col_eq_iff {O : Finset (U n)} {x y : Fin n} :
    col O x = col O y ↔ ∀ I ∈ O, (x ∈ I ↔ y ∈ I) := by
  simp only [col, Finset.ext_iff, mem_filter]
  constructor
  · intro h I hI
    simpa only [hI, true_and] using h I
  · intro h I
    by_cases hI : I ∈ O
    · simpa only [hI, true_and] using h I hI
    · simp only [hI, false_and]

omit [DecidableEq (Fin n)] [DecidableEq (U n)] in
private theorem mem_block {O : Finset (U n)} {x y : Fin n} :
    y ∈ block O x ↔ col O x = col O y := by
  simp [block]

omit [DecidableEq (U n)] in
private theorem ideal_restrict {le : Fin n → Fin n → Prop} {I B : U n}
    (h : ideal le univ I) : ideal le B (I ∩ B) :=
  ⟨inter_subset_right, fun x hx y hy hxy =>
    mem_inter.mpr ⟨h.2 x (mem_univ _) y (mem_inter.mp hy).1 hxy, hx⟩⟩

omit [DecidableEq (U n)] in
private theorem splice_ideal {le : Fin n → Fin n → Prop} {E A B J : U n}
    (hE : ideal le univ E) (hA : ideal le univ A) (hB : B = A \ E)
    (hJ : ideal le B J) : ideal le univ (E ∪ J) := by
  refine ⟨subset_univ _, ?_⟩
  intro x hx y hy hxy
  rcases mem_union.mp hy with hy | hy
  · exact mem_union_left _ (hE.2 _ hx _ hy hxy)
  · by_cases hxE : x ∈ E
    · exact mem_union_left _ hxE
    · have hyA := (mem_sdiff.mp (hB ▸ hJ.1 hy)).1
      have hxB : x ∈ B := hB.symm ▸ mem_sdiff.mpr ⟨hA.2 _ hx _ hyA hxy, hxE⟩
      exact mem_union_right _ (hJ.2 _ hxB _ hy hxy)

omit [DecidableEq (Fin n)] [DecidableEq (U n)] in
private theorem score_congr (c : Cost n) {B I J : U n}
    (h : ∀ x ∈ B, (x ∈ I ↔ x ∈ J)) : score c B I = score c B J := by
  apply sum_congr rfl
  intro x hx
  rw [propext (h x hx)]

private theorem score_restrict (c : Cost n) (B I : U n) :
    score c B (I ∩ B) = score c B I :=
  score_congr c fun x hx => by simp [hx]

omit [DecidableEq (U n)] in
private theorem score_split (c : Cost n) (B I : U n) :
    score c univ I = score c B I + score c (univ \ B) I := by
  unfold score
  rw [← sum_union disjoint_sdiff]
  congr 1
  ext x
  simp

private theorem score_splice (c : Cost n) {B R J : U n} (hJ : J ⊆ B) :
    score c univ ((R \ B) ∪ J) + score c B (R ∩ B) =
      score c univ R + score c B J := by
  have inside : score c B ((R \ B) ∪ J) = score c B J :=
    score_congr c fun x hx => by simp [hx]
  have outside : score c (univ \ B) ((R \ B) ∪ J) = score c (univ \ B) R := by
    apply score_congr c
    intro x hx
    have hn := (mem_sdiff.mp hx).2
    simp [hn, show x ∉ J from fun hj => hn (hJ hj)]
  rw [score_split c B ((R \ B) ∪ J), score_split c B R, inside, outside, score_restrict]
  omega

private theorem opt_closed {le : Fin n → Fin n → Prop} {c : Cost n} {mu : ℕ}
    (hmin : ∀ I, ideal le univ I → mu ≤ score c univ I)
    {I J : U n} (hI : I ∈ opt le c mu) (hJ : J ∈ opt le c mu) :
    I ∩ J ∈ opt le c mu ∧ I ∪ J ∈ opt le c mu := by
  obtain ⟨hIi, hIs⟩ := opt_mem.mp hI
  obtain ⟨hJi, hJs⟩ := opt_mem.mp hJ
  have hm : ideal le univ (I ∩ J) := ⟨subset_univ _, fun x hx y hy hxy =>
    mem_inter.mpr ⟨hIi.2 x hx y (mem_inter.mp hy).1 hxy, hJi.2 x hx y (mem_inter.mp hy).2 hxy⟩⟩
  have hu : ideal le univ (I ∪ J) := by
    refine ⟨subset_univ _, ?_⟩
    intro x hx y hy hxy
    rcases mem_union.mp hy with hy | hy
    · exact mem_union_left _ (hIi.2 x hx y hy hxy)
    · exact mem_union_right _ (hJi.2 x hx y hy hxy)
  have hs : score c univ (I ∩ J) + score c univ (I ∪ J) =
      score c univ I + score c univ J := by
    simp only [score, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hi : x ∈ I <;> by_cases hj : x ∈ J <;> simp [hi, hj, Nat.add_comm]
  have hms := hmin _ hm
  have hus := hmin _ hu
  exact ⟨opt_mem.mpr ⟨hm, by omega⟩, opt_mem.mpr ⟨hu, by omega⟩⟩

private theorem extremes {O Q : Finset (U n)}
    (closed : ∀ I ∈ O, ∀ J ∈ O, I ∩ J ∈ O ∧ I ∪ J ∈ O)
    (hQ : Q ⊆ O) (nonempty : Q.Nonempty) :
    (∃ A ∈ O, ∀ x, x ∈ A ↔ ∀ I ∈ Q, x ∈ I) ∧
    (∃ E ∈ O, ∀ x, x ∈ E ↔ ∃ I ∈ Q, x ∈ I) := by
  induction Q using Finset.induction_on with
  | empty => exact (not_nonempty_empty nonempty).elim
  | @insert J Q hJ ih =>
    have ho : J ∈ O := hQ (mem_insert_self _ _)
    by_cases hn : Q.Nonempty
    · obtain ⟨⟨A, hA, ha⟩, ⟨E, hE, he⟩⟩ := ih (fun _ hx => hQ (mem_insert_of_mem hx)) hn
      refine ⟨⟨J ∩ A, (closed _ ho _ hA).1, ?_⟩, ⟨J ∪ E, (closed _ ho _ hE).2, ?_⟩⟩
      · intro x
        simp only [mem_inter, ha, forall_mem_insert]
      · intro x
        simp only [mem_union, he, exists_mem_insert]
    · have he : Q = ∅ := not_nonempty_iff_eq_empty.mp hn
      subst Q
      exact ⟨⟨J, ho, by simp⟩, ⟨J, ho, by simp⟩⟩

private theorem block_score_eq (c : Cost n) {B I K : U n}
    (hOutside : ∀ y, y ∉ B → (y ∈ I ↔ y ∈ K))
    (hScore : score c univ I = score c univ K) :
    score c B (I ∩ B) = score c B (K ∩ B) := by
  have h := score_congr c (B := univ \ B) (fun y hy => hOutside y (mem_sdiff.mp hy).2)
  rw [score_split c B I, score_split c B K, h] at hScore
  simp only [score_restrict]
  omega

private theorem block_reference {le : Fin n → Fin n → Prop} {c : Cost n} {mu : ℕ}
    (hO : (opt le c mu).Nonempty) (hmin : ∀ I, ideal le univ I → mu ≤ score c univ I)
    (x : Fin n) :
    let O := opt le c mu
    let B := block O x
    ∃ R ∈ O, (∀ J, ideal le B J → ideal le univ ((R \ B) ∪ J)) ∧
      ∀ I ∈ O, score c B (I ∩ B) = score c B (R ∩ B) := by
  let O := opt le c mu
  let B := block O x
  let yes := col O x
  let no := O.filter (fun I => x ∉ I)
  change ∃ R ∈ O, (∀ J, ideal le B J → ideal le univ ((R \ B) ∪ J)) ∧
    ∀ I ∈ O, score c B (I ∩ B) = score c B (R ∩ B)
  have closed : ∀ I ∈ O, ∀ J ∈ O, I ∩ J ∈ O ∧ I ∪ J ∈ O :=
    fun _ hI _ hJ => opt_closed hmin hI hJ
  have yes_mem {I} : I ∈ yes ↔ I ∈ O ∧ x ∈ I :=
    @mem_filter (U n) (fun J => x ∈ J) (fun J => Classical.propDecidable (x ∈ J)) O I
  have no_mem {I} : I ∈ no ↔ I ∈ O ∧ x ∉ I := mem_filter
  have flags {I : U n} (hI : I ∈ O) {y : Fin n} (hy : y ∈ B) : x ∈ I ↔ y ∈ I :=
    col_eq_iff.mp (mem_block.mp hy) I hI
  have opt_ideal {I} (hI : I ∈ O) : ideal le univ I := (opt_mem.mp hI).1
  have opt_score {I} (hI : I ∈ O) : score c univ I = mu := (opt_mem.mp hI).2
  have build {A E R : U n} (hA : ideal le univ A) (hE : ideal le univ E)
      (hb : B = A \ E) (hr : R \ B = E) (hR : R ∈ O)
      (costs : ∀ I ∈ O, score c B (I ∩ B) = score c B (R ∩ B)) :
      ∃ R ∈ O, (∀ J, ideal le B J → ideal le univ ((R \ B) ∪ J)) ∧
        ∀ I ∈ O, score c B (I ∩ B) = score c B (R ∩ B) := by
    refine ⟨R, hR, ?_, costs⟩
    intro J hJ
    rw [hr]
    exact splice_ideal hE hA hb hJ
  by_cases hYes : yes.Nonempty
  · obtain ⟨A, hA, aMem⟩ := (extremes closed (fun _ hi => (yes_mem.mp hi).1) hYes).1
    by_cases hNo : no.Nonempty
    · obtain ⟨D, hD, dMem⟩ := (extremes closed (fun _ hi => (no_mem.mp hi).1) hNo).2
      let E := A ∩ D
      have hE : E ∈ O := (closed A hA D hD).1
      have xA : x ∈ A := (aMem x).mpr fun _ hI => (yes_mem.mp hI).2
      have xE : x ∉ E := by
        intro h
        obtain ⟨I, hI, hxI⟩ := (dMem x).mp (mem_inter.mp h).2
        exact (no_mem.mp hI).2 hxI
      have hb : B = A \ E := by
        ext y
        rw [mem_block, col_eq_iff, mem_sdiff]
        constructor
        · intro h
          have hyA : y ∈ A := (aMem y).mpr fun I hI =>
            (h I (yes_mem.mp hI).1).mp (yes_mem.mp hI).2
          refine ⟨hyA, ?_⟩
          intro hyE
          obtain ⟨I, hI, hyI⟩ := (dMem y).mp (mem_inter.mp hyE).2
          exact (no_mem.mp hI).2 ((h I (no_mem.mp hI).1).mpr hyI)
        · rintro ⟨hyA, hyE⟩ I hI
          constructor
          · intro hxI
            exact (aMem y).mp hyA I (yes_mem.mpr ⟨hI, hxI⟩)
          · intro hyI
            by_contra hxI
            exact hyE (mem_inter.mpr ⟨hyA, (dMem y).mpr ⟨I, no_mem.mpr ⟨hI, hxI⟩, hyI⟩⟩)
      have hExt : E \ B = E := by
        rw [hb]
        ext y
        simp only [mem_sdiff]
        tauto
      have hCosts : score c B (A ∩ B) = score c B (E ∩ B) := by
        apply block_score_eq c _ ((opt_score hA).trans (opt_score hE).symm)
        intro y hy
        exact ⟨fun hyA => by
          by_contra hyE
          exact hy (hb.symm ▸ mem_sdiff.mpr ⟨hyA, hyE⟩),
          fun hyE => (mem_inter.mp hyE).1⟩
      apply build (opt_ideal hA) (opt_ideal hE) hb hExt hE
      intro I hI
      by_cases hxI : x ∈ I
      · refine (score_congr c ?_).trans hCosts
        intro y hy
        have hyI := (flags hI hy).mp hxI
        have hyA := (flags hA hy).mp xA
        simp [hy, hyI, hyA]
      · apply score_congr c
        intro y hy
        have hyI : y ∉ I := fun h => hxI ((flags hI hy).mpr h)
        have hyE : y ∉ E := fun h => xE ((flags hE hy).mpr h)
        simp [hyI, hyE]
    · have xAll (I : U n) (hI : I ∈ O) : x ∈ I :=
        Classical.byContradiction fun h => hNo ⟨I, no_mem.mpr ⟨hI, h⟩⟩
      have hb : B = A := by
        ext y
        rw [mem_block, col_eq_iff]
        exact ⟨fun h => (aMem y).mpr fun I hi =>
          (h I (yes_mem.mp hi).1).mp (yes_mem.mp hi).2,
          fun h I hi => iff_of_true (xAll I hi)
            ((aMem y).mp h I (yes_mem.mpr ⟨hi, xAll I hi⟩))⟩
      apply build (opt_ideal hA) (E := ∅) ⟨empty_subset _, by simp⟩
        (by simp [hb]) (by simp [hb]) hA
      intro I hI
      apply score_congr c
      intro y hy
      have hyI := (flags hI hy).mp (xAll I hI)
      have hyA : y ∈ A := hb ▸ hy
      simp [hy, hyI, hyA]
  · obtain ⟨E, hE, eMem⟩ := (extremes closed (subset_rfl : O ⊆ O) hO).2
    have xNone (I : U n) (hI : I ∈ O) : x ∉ I :=
      fun h => hYes ⟨I, yes_mem.mpr ⟨hI, h⟩⟩
    have hb : B = univ \ E := by
      ext y
      rw [mem_block, col_eq_iff, mem_sdiff]
      constructor
      · intro h
        refine ⟨mem_univ _, ?_⟩
        intro hy
        obtain ⟨I, hI, hyI⟩ := (eMem y).mp hy
        exact xNone I hI ((h I hI).mpr hyI)
      · rintro ⟨_, hy⟩ I hI
        exact iff_of_false (xNone I hI) (fun hyI => hy ((eMem y).mpr ⟨I, hI, hyI⟩))
    have hExt : E \ B = E := by rw [hb]; ext y; simp
    apply build (A := univ) ⟨subset_rfl, fun _ hx _ _ _ => hx⟩
      (opt_ideal hE) hb hExt hE
    intro I hI
    apply score_congr c
    intro y hy
    have hyI : y ∉ I := fun hyI => xNone I hI ((flags hI hy).mpr hyI)
    have hyE : y ∉ E := fun hyE => xNone E hE ((flags hE hy).mpr hyE)
    simp [hyI, hyE]

private theorem blocks_cover (O : Finset (U n)) : (blocks O).biUnion id = univ := by
  ext y
  refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
  exact mem_biUnion.mpr
    ⟨block O y, mem_image.mpr ⟨y, mem_univ _, rfl⟩, mem_block.mpr rfl⟩

private theorem blocks_disjoint (O : Finset (U n)) :
    Set.PairwiseDisjoint (↑(blocks O) : Set (U n)) id := by
  intro B hB D hD hBD
  apply disjoint_left.mpr
  intro y hyB hyD
  obtain ⟨b, _, rfl⟩ := mem_image.mp (show B ∈ blocks O from hB)
  obtain ⟨d, _, rfl⟩ := mem_image.mp (show D ∈ blocks O from hD)
  have eq := (mem_block.mp hyB).trans (mem_block.mp hyD).symm
  apply hBD
  ext z
  rw [mem_block, mem_block, eq]

private theorem score_parts (O : Finset (U n)) (c : Cost n) (I : U n) :
    score c univ I = ∑ B ∈ blocks O, score c B I := by
  unfold score
  rw [← blocks_cover O]
  exact sum_biUnion (blocks_disjoint O)

omit [DecidableEq (U n)] in
private theorem difference_splice {B E I K : U n}
    (hBE : Disjoint E B) (hI : I ⊆ B) (hK : K ⊆ B) :
    (((E ∪ I) \ (E ∪ K)) ∪ ((E ∪ K) \ (E ∪ I))) = (I \ K) ∪ (K \ I) := by
  ext y
  by_cases hy : y ∈ E
  · have hyB := fun hb => disjoint_left.mp hBE hy hb
    simp [hy, show y ∉ I from fun h => hyB (hI h), show y ∉ K from fun h => hyB (hK h)]
  · simp [hy]

def works (le : Fin n → Fin n → Prop) (c : Cost n) (s : ℕ) (r : ℚ)
    (w : Fin n → ℚ) (B : U n) (b : ℕ) : Prop :=
  ∀ I K : U n, ideal le B I → score c B I ≤ b + s → ideal le B K →
    score c B K ≤ b + s → I ≠ K → r ≤ ∑ x ∈ (I \ K) ∪ (K \ I), w x

theorem decomposition {le : Fin n → Fin n → Prop} {c : Cost n} {mu : ℕ}
    (hWitness : ∃ I, ideal le univ I ∧ score c univ I = mu)
    (hMin : ∀ I, ideal le univ I → mu ≤ score c univ I) :
    let O := opt le c mu
    ∃ (base : U n → ℕ) (ext : U n → U n), (∑ B ∈ blocks O, base B) = mu ∧
      (∀ B ∈ blocks O, Disjoint (ext B) B ∧
        (∃ J : U n, ideal le B J ∧ score c B J = base B) ∧
        (∀ J : U n, ideal le B J → base B ≤ score c B J ∧ ideal le univ (ext B ∪ J) ∧
          score c univ (ext B ∪ J) + base B = mu + score c B J)) ∧
      ∀ (s : ℕ) (r : ℚ) (w : Fin n → ℚ), 0 < r → (∀ x, 0 ≤ w x) →
        (works le c s r w univ mu ↔ ∀ B ∈ blocks O, works le c s r w B (base B)) := by
  let O := opt le c mu
  obtain ⟨I₀, hI₀⟩ := hWitness
  have hm₀ : I₀ ∈ O := opt_mem.mpr hI₀
  have refs (B : U n) (hB : B ∈ blocks O) :
      ∃ R ∈ O, (∀ J, ideal le B J → ideal le univ ((R \ B) ∪ J)) ∧
        ∀ I ∈ O, score c B (I ∩ B) = score c B (R ∩ B) := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hB
    exact block_reference ⟨I₀, hm₀⟩ hMin x
  let ref (B : U n) : U n := if h : B ∈ blocks O then Classical.choose (refs B h) else ∅
  have ref_spec (B : U n) (hB : B ∈ blocks O) :
      ref B ∈ O ∧ (∀ J, ideal le B J → ideal le univ ((ref B \ B) ∪ J)) ∧
        ∀ I ∈ O, score c B (I ∩ B) = score c B (ref B ∩ B) := by
    simpa only [ref, dite_eq_left hB] using Classical.choose_spec (refs B hB)
  let base (B : U n) := score c B (ref B ∩ B)
  let outside (B : U n) := ref B \ B
  have total : (∑ B ∈ blocks O, base B) = mu := by
    rw [← hI₀.2, score_parts O]
    apply sum_congr rfl
    intro B hB
    have h := (ref_spec B hB).2.2 I₀ hm₀
    rw [score_restrict] at h
    exact h.symm
  have localData (B : U n) (hB : B ∈ blocks O) :
      Disjoint (outside B) B ∧
      (∃ J, ideal le B J ∧ score c B J = base B) ∧
      ∀ J, ideal le B J → base B ≤ score c B J ∧ ideal le univ (outside B ∪ J) ∧
        score c univ (outside B ∪ J) + base B = mu + score c B J := by
    obtain ⟨hOpt, hJoin, _⟩ := ref_spec B hB
    have hR := opt_mem.mp hOpt
    refine ⟨disjoint_sdiff.symm, ⟨ref B ∩ B, ideal_restrict hR.1, rfl⟩, ?_⟩
    intro J hJ
    have hIdeal := hJoin J hJ
    have hScore : score c univ (outside B ∪ J) + base B = mu + score c B J := by
      rw [← hR.2]
      exact score_splice c hJ.1
    have hb : mu ≤ score c univ (outside B ∪ J) := hMin _ hIdeal
    exact ⟨by omega, hIdeal, hScore⟩
  refine ⟨base, outside, total, localData, ?_⟩
  intro s r w _ hr
  constructor
  · intro global B hB I K hI hi hK hk hne
    obtain ⟨hd, _, hSplice⟩ := localData B hB
    obtain ⟨_, hI', eI⟩ := hSplice I hI
    obtain ⟨_, hK', eK⟩ := hSplice K hK
    have hne' : outside B ∪ I ≠ outside B ∪ K := by
      intro he
      apply hne
      ext y
      by_cases hy : y ∈ outside B
      · have hyB : y ∉ B := fun hb => disjoint_left.mp hd hy hb
        exact iff_of_false (fun h => hyB (hI.1 h)) (fun h => hyB (hK.1 h))
      · have h : y ∈ outside B ∪ I ↔ y ∈ outside B ∪ K := he ▸ Iff.rfl
        simpa [hy] using h
    have checked := global _ _ hI' (by omega) hK' (by omega) hne'
    rwa [difference_splice hd hI.1 hK.1] at checked
  · intro allLocal I K hI hi hK hk hne
    have different : ∃ y, ¬ (y ∈ I ↔ y ∈ K) := by
      by_contra h
      apply hne
      ext y
      exact Classical.byContradiction (fun hy => h ⟨y, hy⟩)
    obtain ⟨y, hy⟩ := different
    let B := block O y
    have hB : B ∈ blocks O := mem_image.mpr ⟨y, mem_univ _, rfl⟩
    have hyB : y ∈ B := mem_block.mpr rfl
    have sizeBound (J : U n) (hJ : ideal le univ J) (hs : score c univ J ≤ mu + s) :
        score c B (J ∩ B) ≤ base B + s := by
      have leParts : ∑ D ∈ (blocks O).erase B, base D ≤
          ∑ D ∈ (blocks O).erase B, score c D J := by
        apply sum_le_sum
        intro D hD
        have h := (localData D (mem_of_mem_erase hD)).2.2 (J ∩ D) (ideal_restrict hJ)
        simpa only [score_restrict] using h.1
      rw [score_parts O, ← add_sum_erase _ _ hB] at hs
      have hBase : base B + ∑ D ∈ (blocks O).erase B, base D = mu :=
        (add_sum_erase _ _ hB).trans total
      rw [score_restrict]
      omega
    have hneB : I ∩ B ≠ K ∩ B := by
      intro h
      apply hy
      have hh : y ∈ I ∩ B ↔ y ∈ K ∩ B := h ▸ Iff.rfl
      simpa [hyB] using hh
    have hLocal := allLocal B hB (I ∩ B) (K ∩ B)
      (ideal_restrict hI) (sizeBound I hI hi) (ideal_restrict hK) (sizeBound K hK hk) hneB
    have hSub : ((I ∩ B) \ (K ∩ B)) ∪ ((K ∩ B) \ (I ∩ B)) ⊆ (I \ K) ∪ (K \ I) := by
      intro x hx
      simp only [mem_union, mem_sdiff, mem_inter] at hx ⊢
      tauto
    exact hLocal.trans (sum_le_sum_of_subset_of_nonneg hSub fun x _ _ => hr x)

end

end PEqualNP.Outside.L_lib_2292_aux

theorem PEqualNP.Outside.L_lib_2292 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (n : Nat) (le : Fin n → Fin n → Prop),
    (∀ x, le x x) → (∀ x y z, le x y → le y z → le x z) →
    (∀ x y, le x y → le y x → x = y) →
    let U := Finset (Fin n)
    let all := (Finset.univ : U)
    let ideal := fun (B J : U) => J ⊆ B ∧ ∀ x ∈ B, ∀ y ∈ J, le x y → x ∈ J
    ∀ (c : Fin n → Bool → Nat) (mu : Nat),
      let score := fun (B J : U) => ∑ x ∈ B, c x (decide (x ∈ J))
      (∃ I : U, ideal all I ∧ score all I = mu) →
      (∀ I : U, ideal all I → mu ≤ score all I) →
      let opt := (Finset.univ : Finset U).filter (fun I => ideal all I ∧ score all I = mu)
      let col := fun (x : Fin n) => opt.filter (fun I => x ∈ I)
      let blocks := all.image (fun x => all.filter (fun y => col x = col y))
      ∃ (base : U → Nat) (ext : U → U), (∑ B ∈ blocks, base B) = mu ∧
        (∀ B ∈ blocks, Disjoint (ext B) B ∧
          (∃ J : U, ideal B J ∧ score B J = base B) ∧
          (∀ J : U, ideal B J → base B ≤ score B J ∧ ideal all (ext B ∪ J) ∧
            score all (ext B ∪ J) + base B = mu + score B J)) ∧
        ∀ (s : Nat) (r : ℚ) (w : Fin n → ℚ), 0 < r → (∀ x, 0 ≤ w x) →
          let works := fun (B : U) (b : Nat) => ∀ I K : U,
            ideal B I → score B I ≤ b+s → ideal B K → score B K ≤ b+s → I ≠ K →
            r ≤ ∑ x ∈ (I \ K) ∪ (K \ I), w x
          (works all mu ↔ ∀ B ∈ blocks, works B (base B)) := by
  dsimp only
  intro n le _ _ _ c mu witness minimal
  exact @PEqualNP.Outside.L_lib_2292_aux.decomposition n
    (fun x y => Classical.propDecidable (x = y))
    (fun X Y => Classical.propDecidable (X = Y)) le c mu witness minimal
