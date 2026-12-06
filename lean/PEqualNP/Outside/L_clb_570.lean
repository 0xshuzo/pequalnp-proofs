import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_570_aux

open Finset Filter
open scoped Classical Topology

noncomputable section

private def IsSunflower {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (K : Finset α) : Prop :=
  (∀ A ∈ F, K ⊆ A) ∧ ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A ∩ B = K

private lemma exists_sunflower {α : Type*} [DecidableEq α] :
    ∀ (l p : ℕ) (M : Finset (Finset α)),
      2 ≤ p →
      (∀ A ∈ M, A.card ≤ l) →
      l.factorial * (p - 1) ^ l < M.card →
      ∃ F ⊆ M, ∃ K : Finset α, F.card = p ∧ IsSunflower F K := by
  intro l
  induction l with
  | zero =>
    intro p M _ hcard hlt
    have hsub : M ⊆ {∅} := by
      intro A hA
      rw [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcard A hA))
    have hle : M.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    simp at hlt
    omega
  | succ r ih =>
    intro p M hp hcard hlt
    let disjFams := M.powerset.filter (fun D => ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B)
    have hne : disjFams.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset M), ?_⟩⟩
      intro A hA; exact (Finset.notMem_empty A hA).elim
    obtain ⟨D, hDmem, hDmax⟩ := Finset.exists_max_image disjFams Finset.card hne
    have hDsub : D ⊆ M := Finset.mem_powerset.mp (Finset.mem_filter.mp hDmem).1
    have hDdisj : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B := (Finset.mem_filter.mp hDmem).2
    by_cases hDp : p ≤ D.card
    · obtain ⟨F, hFD, hFcard⟩ := Finset.exists_subset_card_eq hDp
      refine ⟨F, hFD.trans hDsub, ∅, hFcard, fun _ _ => Finset.empty_subset _, ?_⟩
      intro A hA B hB hneAB
      exact Finset.disjoint_iff_inter_eq_empty.mp (hDdisj A (hFD hA) B (hFD hB) hneAB)
    · have hDlt : D.card ≤ p - 1 := by omega
      let U := D.biUnion id
      have hcov : ∀ B ∈ M, B.Nonempty → ∃ v ∈ U, v ∈ B := by
        intro B hBM hBne
        by_contra hno
        push Not at hno
        have hBnotD : B ∉ D := by
          intro hBD
          obtain ⟨v, hvB⟩ := hBne
          exact hno v (Finset.mem_biUnion.mpr ⟨B, hBD, hvB⟩) hvB
        have hdisjB : ∀ A ∈ D, Disjoint A B := by
          intro A hAD
          rw [Finset.disjoint_left]
          intro v hvA hvB
          exact hno v (Finset.mem_biUnion.mpr ⟨A, hAD, hvA⟩) hvB
        have hins : insert B D ∈ disjFams := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hBM hDsub), ?_⟩
          intro X hX Y hY hXY
          rcases Finset.mem_insert.mp hX with rfl | hXD <;> rcases Finset.mem_insert.mp hY with rfl | hYD
          · exact (hXY rfl).elim
          · exact (hdisjB Y hYD).symm
          · exact hdisjB X hXD
          · exact hDdisj X hXD Y hYD hXY
        have hge := hDmax (insert B D) hins
        rw [Finset.card_insert_of_notMem hBnotD] at hge
        omega
      let Mv (v : α) := (M.filter (fun B => v ∈ B)).image (fun B => B.erase v)
      have hMv_card : ∀ v : α, (Mv v).card = (M.filter (fun B => v ∈ B)).card := by
        intro v
        refine Finset.card_image_of_injOn ?_
        intro A hA B hB hEq
        have hvA : v ∈ A := (Finset.mem_filter.mp hA).2
        have hvB : v ∈ B := (Finset.mem_filter.mp hB).2
        have := congrArg (insert v) hEq
        rwa [Finset.insert_erase hvA, Finset.insert_erase hvB] at this
      have hsum_ge : (M.erase ∅).card ≤ ∑ v ∈ U, (Mv v).card := by
        have hsubU : M.erase ∅ ⊆ U.biUnion (fun v => M.filter (fun B => v ∈ B)) := by
          intro B hB
          have hBM : B ∈ M := Finset.mem_of_mem_erase hB
          have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hB)
          obtain ⟨v, hvU, hvB⟩ := hcov B hBM hBne
          exact Finset.mem_biUnion.mpr ⟨v, hvU, Finset.mem_filter.mpr ⟨hBM, hvB⟩⟩
        calc (M.erase ∅).card
          _ ≤ (U.biUnion (fun v => M.filter (fun B => v ∈ B))).card := Finset.card_le_card hsubU
          _ ≤ ∑ v ∈ U, (M.filter (fun B => v ∈ B)).card := Finset.card_biUnion_le
          _ = ∑ v ∈ U, (Mv v).card := Finset.sum_congr rfl (fun v _ => (hMv_card v).symm)
      have hexV : ∃ v ∈ U, r.factorial * (p - 1) ^ r < (Mv v).card := by
        by_contra hall
        push Not at hall
        have hsum_le : ∑ v ∈ U, (Mv v).card ≤ U.card * (r.factorial * (p - 1) ^ r) := by
          calc ∑ v ∈ U, (Mv v).card
            _ ≤ ∑ _v ∈ U, (r.factorial * (p - 1) ^ r) := Finset.sum_le_sum hall
            _ = U.card * (r.factorial * (p - 1) ^ r) := by simp
        have hfact : (r + 1).factorial * (p - 1) ^ (r + 1) =
            ((p - 1) * (r + 1)) * (r.factorial * (p - 1) ^ r) := by
          rw [Nat.factorial_succ, pow_succ']; ring
        by_cases hem : ∅ ∈ M
        · have hemD : ∅ ∈ D := by
            by_contra hnot
            have hins : insert ∅ D ∈ disjFams := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hem hDsub), ?_⟩
              intro X hX Y hY hXY
              rcases Finset.mem_insert.mp hX with rfl | hXD <;> rcases Finset.mem_insert.mp hY with rfl | hYD
              · exact (hXY rfl).elim
              · exact Finset.disjoint_empty_left Y
              · exact Finset.disjoint_empty_right X
              · exact hDdisj X hXD Y hYD hXY
            have hge := hDmax (insert ∅ D) hins
            rw [Finset.card_insert_of_notMem hnot] at hge
            omega
          have hUeq : U = (D.erase ∅).biUnion id := by
            ext x
            simp only [U, Finset.mem_biUnion, id_eq, Finset.mem_erase]
            constructor
            · rintro ⟨A, hAD, hxA⟩
              exact ⟨A, ⟨fun h => by subst h; exact Finset.notMem_empty x hxA, hAD⟩, hxA⟩
            · rintro ⟨A, ⟨_, hAD⟩, hxA⟩
              exact ⟨A, hAD, hxA⟩
          have hUcard : U.card ≤ (p - 2) * (r + 1) := by
            rw [hUeq]
            calc ((D.erase ∅).biUnion id).card
              _ ≤ ∑ A ∈ D.erase ∅, A.card := Finset.card_biUnion_le
              _ ≤ ∑ _A ∈ D.erase ∅, (r + 1) := Finset.sum_le_sum (fun A hA => hcard A (hDsub (Finset.mem_of_mem_erase hA)))
              _ = (D.erase ∅).card * (r + 1) := by simp
              _ ≤ (p - 2) * (r + 1) := by
                have hcD : (D.erase ∅).card = D.card - 1 := Finset.card_erase_of_mem hemD
                exact Nat.mul_le_mul_right _ (by omega)
          have hMcard : M.card = (M.erase ∅).card + 1 := (Finset.card_erase_add_one hem).symm
          have hpos : 1 ≤ (r + 1) * (r.factorial * (p - 1) ^ r) := by
            have h1 : 1 ≤ r.factorial := Nat.factorial_pos r
            have h2 : 1 ≤ (p - 1) ^ r := Nat.one_le_pow r (p - 1) (by omega)
            have h3 : 1 ≤ r + 1 := by omega
            have h12 : 1 ≤ r.factorial * (p - 1) ^ r := (by omega : 1 ≤ 1 * 1).trans (Nat.mul_le_mul h1 h2)
            exact (by omega : 1 ≤ 1 * 1).trans (Nat.mul_le_mul h3 h12)
          have hbound : M.card ≤ (r + 1).factorial * (p - 1) ^ (r + 1) := by
            rw [hMcard, hfact]
            have hstep1 : (M.erase ∅).card ≤ (p - 2) * (r + 1) * (r.factorial * (p - 1) ^ r) :=
              hsum_ge.trans (hsum_le.trans (Nat.mul_le_mul_right _ hUcard))
            have hpm : p - 1 = (p - 2) + 1 := by omega
            rw [hpm]
            nlinarith
          omega
        · have hUcard : U.card ≤ (p - 1) * (r + 1) := by
            calc U.card
              _ ≤ ∑ A ∈ D, A.card := Finset.card_biUnion_le
              _ ≤ ∑ _A ∈ D, (r + 1) := Finset.sum_le_sum (fun A hA => hcard A (hDsub hA))
              _ = D.card * (r + 1) := by simp
              _ ≤ (p - 1) * (r + 1) := Nat.mul_le_mul_right _ hDlt
          have hMeq : M.erase ∅ = M := Finset.erase_eq_of_notMem hem
          rw [hMeq] at hsum_ge
          have hbound : M.card ≤ (r + 1).factorial * (p - 1) ^ (r + 1) := by
            rw [hfact]
            exact hsum_ge.trans (hsum_le.trans (Nat.mul_le_mul_right _ hUcard))
          omega
      obtain ⟨v, _, hvgt⟩ := hexV
      have hMv_sz : ∀ C ∈ Mv v, C.card ≤ r := by
        intro C hC
        obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp hC
        have hBM : B ∈ M := (Finset.mem_filter.mp hBf).1
        have hvB : v ∈ B := (Finset.mem_filter.mp hBf).2
        have hBc := hcard B hBM
        have her := Finset.card_erase_of_mem hvB
        omega
      obtain ⟨F', hF'sub, K', hF'card, hF'sf⟩ := ih p (Mv v) hp hMv_sz hvgt
      have hvNotF' : ∀ C ∈ F', v ∉ C := by
        intro C hC
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp (hF'sub hC)
        exact Finset.notMem_erase v B
      let F := F'.image (insert v)
      have hFsub : F ⊆ M := by
        intro A hA
        obtain ⟨C, hCF', rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp (hF'sub hCF')
        rw [Finset.insert_erase (Finset.mem_filter.mp hBf).2]
        exact (Finset.mem_filter.mp hBf).1
      have hFcard : F.card = p := by
        rw [← hF'card]
        refine Finset.card_image_of_injOn ?_
        intro C1 hC1 C2 hC2 hEq
        have := congrArg (fun S => S.erase v) hEq
        simpa [Finset.erase_insert (hvNotF' C1 hC1), Finset.erase_insert (hvNotF' C2 hC2)] using this
      refine ⟨F, hFsub, insert v K', hFcard, ?_, ?_⟩
      · intro A hA
        obtain ⟨C, hCF', rfl⟩ := Finset.mem_image.mp hA
        exact Finset.insert_subset_insert v (hF'sf.1 C hCF')
      · intro A hA B hB hAB
        obtain ⟨C1, hC1, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨C2, hC2, rfl⟩ := Finset.mem_image.mp hB
        have hneC : C1 ≠ C2 := fun h => hAB (by rw [h])
        have hinter_ins : insert v C1 ∩ insert v C2 = insert v (C1 ∩ C2) := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]; tauto
        rw [hinter_ins, hF'sf.2 C1 hC1 C2 hC2 hneC]

def weight {A : Type} (p : ℝ) (E h : Finset A) :=
  p^h.card * (1-p)^(E.card-h.card)

def prob {A : Type} (p : ℝ) (E : Finset A) (P : Finset A→Prop) :=
  ∑ h ∈ E.powerset, if P h then weight p E h else 0

lemma weight_nonneg {A : Type} (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (E h : Finset A) :
    0 ≤ weight p E h := mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hq) _)

lemma prob_nonneg {A : Type} {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (E : Finset A) (P : Finset A→Prop) :
    0 ≤ prob p E P := by
  apply sum_nonneg
  intro h _
  split <;> first | exact weight_nonneg p hp hq E h | exact le_refl _

lemma sum_insert_powerset {A R : Type} [DecidableEq A] [AddCommMonoid R]
    (E : Finset A) (a : A) (ha : a∉E) (F : Finset A→R) :
    (∑ h ∈ (insert a E).powerset, F h) =
      (∑ h ∈ E.powerset, F h) + ∑ h ∈ E.powerset, F (insert a h) := by
  rw [powerset_insert,sum_union, sum_image]
  · intro U hU V hV e
    have haU := fun t => ha (mem_powerset.mp hU t)
    have haV := fun t => ha (mem_powerset.mp hV t)
    simpa only [erase_insert haU,erase_insert haV] using congrArg (fun h : Finset A => h.erase a) e
  · apply disjoint_left.mpr
    intro h hh hi
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    exact ha (mem_powerset.mp hh (mem_insert_self _ _))

lemma sum_weight_restrict {A : Type} [DecidableEq A] (p : ℝ) (Q S : Finset A)
    (hD : Disjoint Q S) (F : Finset A→ℝ) :
    (∑ h ∈ (Q∪S).powerset, (F (h∩Q))*weight p (Q∪S) h) =
      ∑ h ∈ Q.powerset, F h * weight p Q h := by
  induction S using Finset.induction_on with
  | empty =>
    rw [union_empty]
    exact sum_congr rfl fun h hh => by rw [inter_eq_left.mpr (mem_powerset.mp hh)]
  | @insert a S ha ih =>
    have hA : a∉Q := fun h => disjoint_left.mp hD h (mem_insert_self _ _)
    have hs : Disjoint Q S := hD.mono_right (subset_insert _ _)
    have hn : a∉Q∪S := by simp [ha,hA]
    have E : Q∪insert a S = insert a (Q∪S) := by ext x; simp [or_left_comm]
    rw [E,sum_insert_powerset _ _ hn,←sum_add_distrib,← ih hs]
    apply sum_congr rfl
    intro h hh
    have hhS := mem_powerset.mp hh
    have hna : a∉h := fun he => hn (hhS he)
    have eH : insert a h ∩ Q = h ∩ Q := by
      ext x
      simp only [mem_inter,mem_insert]
      constructor
      · intro ⟨hx,hq⟩
        exact ⟨hx.resolve_left (fun e => hA (e ▸ hq)),hq⟩
      · rintro ⟨hx,hq⟩
        exact ⟨Or.inr hx,hq⟩
    have hC := card_le_card hhS
    unfold weight
    rw [eH,card_insert_of_notMem hn,card_insert_of_notMem hna,
      show (Q∪S).card+1-h.card=(Q∪S).card-h.card+1 by omega,
      show (Q∪S).card+1-(h.card+1)=(Q∪S).card-h.card by omega,pow_succ,pow_succ p]
    ring

lemma restrict {A : Type} [DecidableEq A] (p : ℝ) {Q E : Finset A}
    (hQ : Q⊆E) (P : Finset A→Prop) :
    prob p E (fun h => P (h∩Q)) = prob p Q P := by
  have hd : Disjoint Q (E\Q) := disjoint_left.mpr (fun a ha hb => (mem_sdiff.mp hb).2 ha)
  have e : Q ∪ (E\Q)=E := by
    apply subset_antisymm
    · exact union_subset hQ sdiff_subset
    · intro x hx
      by_cases h : x∈Q
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
  let F (h : Finset A) : ℝ := if P h then 1 else 0
  have V := sum_weight_restrict p Q (E\Q) hd F
  rw [e] at V
  simpa only [prob,F,ite_mul,one_mul,zero_mul] using V

lemma prob_one {A : Type} [DecidableEq A] (p : ℝ) (E : Finset A) :
    prob p E (fun _=>True)=1 := by
  rw [restrict p (empty_subset E) (fun _=>True)]
  simp [prob,weight]

lemma prob_compl {A : Type} [DecidableEq A] (p : ℝ) (E : Finset A) (P : Finset A→Prop) :
    prob p E (fun h=>¬ P h)=1-prob p E P := by
  have h : prob p E P + prob p E (fun h=>¬ P h) = prob p E (fun _=>True) := by
    unfold prob
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : P x <;> simp [h]
  rw [prob_one] at h
  linarith

lemma prob_le {A : Type} {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (E : Finset A) {P Q : Finset A→Prop}
    (h : ∀ x⊆E, P x → Q x) : prob p E P ≤ prob p E Q := by
  apply sum_le_sum
  intro x hx
  by_cases hxP : P x
  · simp [hxP,h x (mem_powerset.mp hx) hxP]
  · by_cases hxQ : Q x <;> simp [hxP,hxQ,weight_nonneg p hp hq]

lemma prob_union {A I : Type} {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (E : Finset A)
    (I₀ : Finset I) (P : I→Finset A→Prop) :
    prob p E (fun h=>∃ i∈I₀, P i h) ≤ ∑ i ∈ I₀, prob p E (P i) := by
  unfold prob
  rw [sum_comm]
  apply sum_le_sum
  intro h _
  by_cases he : ∃ i∈I₀, P i h
  · obtain ⟨i,hi,hp'⟩ := he
    rw [if_pos ⟨i,hi,hp'⟩]
    calc
      _ = (if P i h then weight p E h else 0) := (if_pos hp').symm
      _ ≤ _ := single_le_sum (f:=fun j=>if P j h then weight p E h else 0)
        (fun j _ => by by_cases hj : P j h <;> simp [hj,weight_nonneg p hp hq]) hi
  · rw [if_neg he]
    exact sum_nonneg (fun j _=> by split <;> simp [weight_nonneg p hp hq])

lemma prob_or {A : Type} {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (E : Finset A)
    (P Q : Finset A→Prop) : prob p E (fun h=>P h∨Q h) ≤ prob p E P+prob p E Q := by
  unfold prob
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro h _
  by_cases hP : P h <;> by_cases hQ : Q h <;> simp [hP,hQ,weight_nonneg p hp hq]

lemma prob_eq_on {α : Type} (p : ℝ) (E : Finset α) {P Q : Finset α → Prop}
    (h : ∀ U ⊆ E, P U ↔ Q U) : prob p E P = prob p E Q := by
  unfold prob
  exact sum_congr rfl (fun U hU => by rw [propext (h U (mem_powerset.mp hU))])

lemma prob_subset_event {α : Type} [DecidableEq α] (p : ℝ) {E Q : Finset α}
    (h : Q ⊆ E) : prob p E (fun U => Q ⊆ U) = p^Q.card := by
  calc
    _ = prob p E (fun U => Q ⊆ U∩Q) := prob_eq_on _ _ (fun U _ =>
      ⟨fun h => subset_inter h subset_rfl,fun h => h.trans inter_subset_left⟩)
    _ = prob p Q (fun U => Q ⊆ U) := restrict p h _
    _ = prob p Q (fun U => U=Q) := prob_eq_on _ _ (fun U hU =>
      ⟨fun h => subset_antisymm hU h,fun h => h ▸ subset_rfl⟩)
    _ = _ := by
      unfold prob
      rw [sum_eq_single Q]
      · simp [weight]
      · intro U _ hn
        rw [if_neg hn]
      · intro hn
        exact (hn (mem_powerset.mpr subset_rfl)).elim

lemma union_powersets {α : Type} [DecidableEq α] (E Q : Finset α) :
    ((E.powerset ×ˢ Q.powerset).image (fun x => x.1∪x.2)) = (E∪Q).powerset := by
  ext U
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂⟩ := mem_product.mp hx
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp h₁) (mem_powerset.mp h₂))
  · intro h
    refine mem_image.mpr ⟨(U∩E,U∩Q),mem_product.mpr
      ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩,?_⟩
    apply subset_antisymm (union_subset inter_subset_left inter_subset_left)
    intro u hu
    exact (mem_union.mp ((mem_powerset.mp h) hu)).elim
      (fun he => mem_union_left _ (mem_inter.mpr ⟨hu,he⟩))
      (fun hq => mem_union_right _ (mem_inter.mpr ⟨hu,hq⟩))

lemma union_restrict {α : Type} [DecidableEq α] {E Q X Y : Finset α} (h : Disjoint E Q)
    (hx : X ⊆ E) (hy : Y ⊆ Q) : (X∪Y)∩E=X := by
  ext z
  simp only [mem_inter,mem_union]
  constructor
  · rintro ⟨hz,he⟩
    exact hz.resolve_right (fun hy' => disjoint_left.mp h he (hy hy'))
  · intro hz
    exact ⟨Or.inl hz,hx hz⟩

lemma prob_prod {α : Type} [DecidableEq α] (p : ℝ) (E Q : Finset α) (h : Disjoint E Q)
    (P R : Finset α → Prop) :
    prob p (E∪Q) (fun U => P (U∩E) ∧ R (U∩Q)) = prob p E P * prob p Q R := by
  unfold prob
  rw [← union_powersets E Q]
  have hinj : Set.InjOn (fun x : Finset α × Finset α => x.1∪x.2) (↑(E.powerset ×ˢ Q.powerset)) := by
    intro x hx y hy e
    obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
    obtain ⟨hy₁,hy₂⟩ := mem_product.mp hy
    have e₁ := congrArg (·∩E) e
    rw [union_restrict h (mem_powerset.mp hx₁) (mem_powerset.mp hx₂),
      union_restrict h (mem_powerset.mp hy₁) (mem_powerset.mp hy₂)] at e₁
    have e₂ := congrArg (·∩Q) e
    change (x.1∪x.2)∩Q=(y.1∪y.2)∩Q at e₂
    rw [union_comm x.1 x.2,union_comm y.1 y.2,
      union_restrict h.symm (mem_powerset.mp hx₂) (mem_powerset.mp hx₁),
      union_restrict h.symm (mem_powerset.mp hy₂) (mem_powerset.mp hy₁)] at e₂
    exact Prod.ext e₁ e₂
  rw [sum_image hinj,Finset.sum_product,Finset.sum_mul]
  apply sum_congr rfl
  intro X hX
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro Y hY
  have hx := mem_powerset.mp hX
  have hy := mem_powerset.mp hY
  have e₁ := union_restrict h hx hy
  have e₂ : (X∪Y)∩Q=Y := by rw [union_comm]; exact union_restrict h.symm hy hx
  have e₃ : weight p (E∪Q) (X∪Y) = weight p E X * weight p Q Y := by
    have s₁ := card_le_card hx
    have s₂ := card_le_card hy
    unfold weight
    rw [card_union_of_disjoint h,card_union_of_disjoint (h.mono hx hy),
      show E.card+Q.card-(X.card+Y.card)=E.card-X.card+(Q.card-Y.card) by omega,pow_add,pow_add]
    ring
  change @ite ℝ (P ((X∪Y)∩E) ∧ R ((X∪Y)∩Q)) (Classical.propDecidable _)
    (weight p (E∪Q) (X∪Y)) 0 = _
  rw [e₁,e₂,e₃]
  by_cases hx' : P X <;> by_cases hy' : R Y <;> simp [hx',hy']

lemma pow_rev {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) {a b : ℕ} (hab : a ≤ b) : p^b ≤ p^a := by
  have e : p^b=p^a*p^(b-a) := by rw [← pow_add,Nat.add_sub_of_le hab]
  rw [e]
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=b-a) hp h1) (pow_nonneg hp a))

lemma no_petal {α : Type} [DecidableEq α] {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (F : Finset (Finset α)) (E : Finset α) (d : ℕ)
    (hs : ∀ A ∈ F, A ⊆ E ∧ A.card ≤ d)
    (hd : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) :
    prob p E (fun U => ∀ A ∈ F, ¬A ⊆ U) ≤ (1-p^d)^F.card := by
  induction F using Finset.induction_on generalizing E with
  | empty => simp [prob_one]
  | @insert A F ha ih =>
    let E' := E\A
    obtain ⟨haE,haD⟩ := hs A (mem_insert_self _ _)
    have hdA (B : Finset α) (hB : B ∈ F) : Disjoint A B :=
      hd A (mem_insert_self _ _) B (mem_insert_of_mem hB) (fun e => ha (e.symm ▸ hB))
    have hs' (B : Finset α) (hB : B ∈ F) : B ⊆ E' ∧ B.card ≤ d := by
      obtain ⟨h₁,h₂⟩ := hs B (mem_insert_of_mem hB)
      exact ⟨fun z hz => mem_sdiff.mpr ⟨h₁ hz,fun e => disjoint_left.mp (hdA B hB) e hz⟩,h₂⟩
    have hm := ih E' hs' (fun A hA B hB ne => hd A (mem_insert_of_mem hA) B (mem_insert_of_mem hB) ne)
    have hsplit : A∪E'=E := union_sdiff_of_subset haE
    have hd' : Disjoint A E' := disjoint_left.mpr (fun z hz h => (mem_sdiff.mp h).2 hz)
    have hcut {B U V : Finset α} (h : B ⊆ V) : (B ⊆ U∩V ↔ B ⊆ U) :=
      ⟨fun hs => hs.trans inter_subset_left,fun hs => subset_inter hs h⟩
    have conv :
        prob p E (fun U => ∀ B ∈ insert A F, ¬B ⊆ U) =
          prob p A (fun U => ¬A ⊆ U)*prob p E' (fun U => ∀ B ∈ F, ¬B ⊆ U) := by
      rw [← prob_prod p A E' hd']
      rw [hsplit]
      apply prob_eq_on
      intro U _
      constructor
      · intro H
        exact ⟨fun h => H A (mem_insert_self _ _) ((hcut subset_rfl).mp h),
          fun B hB h => H B (mem_insert_of_mem hB) ((hcut (hs' B hB).1).mp h)⟩
      · rintro ⟨h₁,h₂⟩ B hB hU
        rcases mem_insert.mp hB with rfl|hB
        · exact h₁ ((hcut subset_rfl).mpr hU)
        · exact h₂ B hB ((hcut (hs' B hB).1).mpr hU)
    have hA : prob p A (fun U => ¬A ⊆ U) ≤ 1-p^d := by
      rw [prob_compl,prob_subset_event p subset_rfl]
      exact sub_le_sub_left (pow_rev hp hq haD) _
    rw [conv,card_insert_of_notMem ha,pow_succ']
    exact mul_le_mul hA hm (prob_nonneg hp hq _ _) (sub_nonneg.mpr (pow_le_one₀ hp hq))


abbrev BitField := ZMod 2
abbrev V (n : ℕ) := Fin n → BitField
abbrev Codes (m d : ℕ) := Fin m → V d
abbrev Input (m : ℕ) := Finset (Fin m)

def avg (A : Type) [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card A

def chance (A : Type) [Fintype A] (p : A → Prop) : ℝ :=
  avg A (fun a => if p a then 1 else 0)

lemma chance_nonneg (A : Type) [Fintype A] (p : A → Prop) : 0 ≤ chance A p := by
  unfold chance avg
  positivity

lemma chance_eq (A : Type) [Fintype A] {p q : A → Prop} (h : ∀ a, p a ↔ q a) :
    chance A p=chance A q := by
  have he : p=q := funext (fun a => propext (h a))
  rw [he]

lemma chance_le (A : Type) [Fintype A] {p q : A→Prop} (h : ∀ a,p a → q a) :
    chance A p ≤ chance A q := by
  unfold chance avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum (fun a _ => by by_cases p a <;> by_cases q a <;> simp_all)

lemma chance_none (A : Type) [Fintype A] : chance A (fun _ => False)=0 := by
  simp [chance,avg]

lemma chance_all (A : Type) [Fintype A] [Nonempty A] :
    chance A (fun _ => True)=1 := by
  simp [chance,avg,ne_of_gt (Fintype.card_pos (α:=A))]

lemma chance_or (A : Type) [Fintype A] (p q : A→Prop) :
    chance A (fun a => p a ∨ q a) ≤ chance A p+chance A q := by
  unfold chance avg
  rw [←add_div,←sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum (fun a _ => by by_cases p a <;> by_cases q a <;> norm_num [*])

lemma chance_union (A I : Type) [Fintype A] (S : Finset I) (p : I→A→Prop) :
    chance A (fun a => ∃ i∈S,p i a) ≤ ∑ i∈S,chance A (p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [chance,avg]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have he : (fun a => ∃ j∈insert i S,p j a)=(fun a => p i a ∨ ∃ j∈S,p j a) := by
      funext a
      simp
    rw [he]
    exact (chance_or _ _ _).trans (add_le_add_right ih _)

lemma chance_single (A : Type) [Fintype A] (a : A) :
    chance A (fun b => b=a) = (Fintype.card A : ℝ)⁻¹ := by
  classical
  simp [chance,avg,one_div]

lemma avg_mono (A : Type) [Fintype A] {f g : A→ℝ} (h : ∀ a,f a ≤ g a) :
    avg A f ≤ avg A g := by
  exact div_le_div_of_nonneg_right (sum_le_sum (fun a _ => h a)) (by positivity)

lemma avg_sum {A I : Type} [Fintype A] (S : Finset I) (f : I→A→ℝ) :
    avg A (fun a => ∑ i∈S,f i a)=∑ i∈S,avg A (f i) := by
  unfold avg
  rw [Finset.sum_comm,Finset.sum_div]

lemma avg_mul_left (A : Type) [Fintype A] (f : A→ℝ) (c : ℝ) :
    avg A (fun a => c*f a) = c*avg A f := by
  unfold avg
  rw [←mul_div_assoc,Finset.mul_sum]

lemma chance_swap (A : Type) [Fintype A] {I : Type} (S : Finset I)
    (c : I→ℝ) (p : A→I→Prop) :
    avg A (fun a => ∑ i∈S,if p a i then c i else 0)=∑ i∈S,c i*chance A (fun a => p a i) := by
  rw [avg_sum]
  apply sum_congr rfl
  intro i _
  unfold chance
  rw [←avg_mul_left]
  unfold avg
  congr 1
  exact sum_congr rfl (fun a _ => by by_cases h : p a i <;> simp [h])

def pairWithKernel {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A→+B)
    (hf : Function.Surjective f) : A ≃ B × ↥f.ker := by
  let lift : B→A := fun b => Classical.choose (hf b)
  have hl (b : B) : f (lift b)=b := Classical.choose_spec (hf b)
  refine
    { toFun := fun a => (f a,⟨a-lift (f a),by simp [hl]⟩)
      invFun := fun p => p.2.val+lift p.1
      left_inv := fun a => sub_add_cancel _ _
      right_inv := ?_ }
  rintro ⟨b,z⟩
  have hz : f z.val=0 := z.property
  have hb : f (z.val+lift b)=b := by simp [hz,hl]
  apply Prod.ext
  · exact hb
  · apply Subtype.ext
    change z.val+lift b-lift (f (z.val+lift b))=z.val
    rw [hb,add_sub_cancel_right]

lemma chance_linear {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (f : A→+B) (hf : Function.Surjective f) (P : B→Prop) :
    chance A (fun a => P (f a)) = chance B P := by
  classical
  let K := ↥f.ker
  letI : Fintype K := Fintype.ofFinite K
  let e := pairWithKernel f hf
  have he (a : A) : (e a).1=f a := rfl
  unfold chance avg
  have hsum : (∑ a : A,if P (f a) then (1:ℝ) else 0)=
      (Fintype.card K:ℝ)*(∑ b : B,if P b then (1:ℝ) else 0) := by
    calc
      _ = ∑ p : B × K,if P p.1 then (1:ℝ) else 0 :=
        e.sum_comp (fun p => if P p.1 then (1:ℝ) else 0)
      _ = _ := by
        rw [Fintype.sum_prod_type,Finset.mul_sum]
        apply sum_congr rfl
        intro x _
        by_cases hx : P x <;> simp [hx]
  change (∑ a : A,if P (f a) then (1:ℝ) else 0) / _ =
    (∑ b : B,if P b then (1:ℝ) else 0) / _
  rw [hsum,Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul]
  have hK : (Fintype.card K:ℝ)≠0 := by exact_mod_cast (Fintype.card_ne_zero (α:=K))
  rw [mul_comm (Fintype.card K : ℝ),mul_div_mul_right _ _ hK]

def selected {m : ℕ} {S : Input m} (c : S → BitField) : Input m :=
  S.filter (fun i => ∃ hi : i∈S,c ⟨i,hi⟩=1)

lemma ztwo_cases (b : BitField) : b=0 ∨ b=1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

def functionSet {m : ℕ} (S : Input m) : (S → BitField) ≃ ↥S.powerset :=
  { toFun := fun c => ⟨selected c,mem_powerset.mpr (filter_subset _ _)⟩
    invFun := fun J i => if i.val∈J.val then 1 else 0
    left_inv := by
      intro c
      funext i
      have h : i.val ∈ selected c ↔ c i=1 := by
        simp only [selected,mem_filter]
        exact ⟨fun ⟨_,h,e⟩ => e,fun e => ⟨i.property,i.property,e⟩⟩
      simp only [h]
      rcases ztwo_cases (c i) with he|he <;> simp [he]
    right_inv := by
      intro J
      apply Subtype.ext
      ext i
      constructor
      · intro hi
        obtain ⟨_,_,hl⟩ := mem_filter.mp hi
        by_contra h
        simp [h] at hl
      · intro hi
        have he := (mem_powerset.mp J.property) hi
        exact mem_filter.mpr ⟨he,he,by simp [hi]⟩ }

lemma chance_subsets {m : ℕ} {S : Input m} (p : Input m→Prop) :
    chance (S → BitField) (fun c => p (selected c)) =
      prob (1/2) S p := by
  let e := functionSet S
  have hcard : Fintype.card (S→BitField)=2^S.card := by simp [Fintype.card_fun,ZMod.card]
  unfold chance avg prob
  change (∑ c : S→BitField,if p (selected c) then (1:ℝ) else 0)/_ = _
  change (∑ c : S→BitField,if p (e c).val then (1:ℝ) else 0)/_ = _
  rw [hcard,e.sum_comp (fun J => if p J.val then (1:ℝ) else 0),Finset.sum_div]
  rw [←Finset.sum_attach S.powerset]
  apply sum_congr rfl
  intro J _
  have hj := card_le_card (mem_powerset.mp J.property)
  have hw : weight (1/2) S J.val = ((2:ℝ)^S.card)⁻¹ := by
    unfold weight
    rw [show 1-(1/2:ℝ)=1/2 by norm_num,←pow_add,Nat.add_sub_of_le hj]
    simp [div_pow,one_div]
  rw [hw]
  push_cast
  split <;> simp [one_div]

def dot (n : ℕ) : V n →ₗ[BitField] V n →ₗ[BitField] BitField :=
  dotProductBilin BitField BitField

def evalRows {m d : ℕ} (A : Codes m d) (S : Input m) : V d →ₗ[BitField] (S → BitField) :=
  LinearMap.pi (fun i => dot d (A i))

def reads {m d : ℕ} (A : Codes m d) (b : BitField) (y : V d) : Input m :=
  univ.filter (fun i => dot d (A i) y=b)

def IndependentSmall {m d : ℕ} (A : Codes m d) (k : ℕ) : Prop :=
  ∀ S : Input m,S.card ≤ k → LinearIndependent BitField (fun i : S => A i)

lemma reads_uniform {m d : ℕ} (A : Codes m d) {k : ℕ} (hA : IndependentSmall A k)
    (b : BitField) {S : Input m} (hs : S.card ≤ k) (P : Input m→Prop) :
    chance (V d) (fun y => P (reads A b y ∩ S))=prob (1/2) S P := by
  have hsurj : Function.Surjective (evalRows A S) := by
    let T : Matrix S (Fin d) BitField := Matrix.of (fun i j => A i j)
    have hI : LinearIndependent BitField T.row := hA S hs
    exact hI.mulVec_surjective
  let f : V d →+ (S→BitField) := (evalRows A S).toAddMonoidHom
  obtain h0|h1 := ztwo_cases b
  · have hshift (c : S → BitField) : c + 1 + 1=c := by
      funext i
      change c i+1+1=c i
      rw [add_assoc,show (1:BitField)+1=0 by decide +kernel,add_zero]
    have hE (y : V d) : reads A b y ∩ S=selected (f y+1) := by
      ext i
      simp only [reads,mem_inter,mem_filter,mem_univ,true_and,selected,h0]
      constructor
      · rintro ⟨he,hi⟩
        exact ⟨hi,hi,by change dot d (A i) y+1=1; rw [he,zero_add]⟩
      · rintro ⟨hi,_,he⟩
        exact ⟨add_right_cancel (show dot d (A i) y+1=0+1 from he),hi⟩
    simp_rw [hE]
    rw [chance_linear f hsurj (fun c => P (selected (c+1)))]
    let E : (S→BitField) ≃ (S→BitField) := ⟨(·+1),(·+1),hshift,hshift⟩
    have he : chance (S → BitField) (fun c => P (selected (E c)))=chance (S→BitField) (fun c => P (selected c)) := by
      unfold chance avg
      congr 1
      exact E.sum_comp (fun c => if P (selected c) then (1:ℝ) else 0)
    exact he.trans (chance_subsets P)
  · have hE (y : V d) : reads A b y∩S=selected (f y) := by
      ext i
      simp only [reads,mem_inter,mem_filter,mem_univ,true_and,selected,h1]
      exact ⟨fun ⟨h,hi⟩ => ⟨hi,hi,h⟩,fun ⟨hi,_,h⟩ => ⟨h,hi⟩⟩
    simp_rw [hE]
    rw [chance_linear f hsurj (fun c => P (selected c)),chance_subsets]

lemma tally_weight {A : Type} [DecidableEq A] (E : Finset A) (p z : ℝ) :
    (∑ J∈E.powerset, z^J.card*weight p E J) = (1-p+p*z)^E.card := by
  induction E using Finset.induction_on with
  | empty => simp [weight]
  | @insert a E ha ih =>
    rw [sum_insert_powerset _ _ ha,←sum_add_distrib,card_insert_of_notMem ha,pow_succ,←ih,sum_mul]
    apply sum_congr rfl
    intro J hj
    have hj' := mem_powerset.mp hj
    have hAJ : a∉J := fun e => ha (hj' e)
    have hcard := card_le_card hj'
    unfold weight
    rw [card_insert_of_notMem ha,card_insert_of_notMem hAJ,
      show E.card+1-J.card=E.card-J.card+1 by omega,
      show E.card+1-(J.card+1)=E.card-J.card by omega,
      pow_succ z,pow_succ p,pow_succ (1-p)]
    ring

lemma dot_point (n : ℕ) (a : V n) (i : Fin n) (b : BitField) :
    dot n a (Pi.single i b : V n)=a i*b := by
  change dotProduct a (Pi.single i b)=_
  simp

lemma dot_flip (n : ℕ) (a b : V n) : dot n a b=dot n b a := by
  change dotProduct a b=dotProduct b a
  exact dotProduct_comm _ _

def measureRows {m d : ℕ} (y : V d) (S : Input m) : Codes m d →ₗ[BitField] (S → BitField) :=
  LinearMap.pi (fun i => ((dot d).flip y).comp (LinearMap.proj i.val))

lemma vector_measure_surj {m d : ℕ} (y : V d) (S : Input m) (hy : y≠0) :
    Function.Surjective (measureRows y S) := by
  obtain ⟨j,hj⟩ : ∃ j,y j≠0 := by
    by_contra! he
    exact hy (funext he)
  intro c
  let A (i : Fin m) : V d :=
    if h : i∈S then Pi.single j (c ⟨i,h⟩ / y j) else 0
  refine ⟨A,funext (fun i => ?_)⟩
  change dot d (A i.val) y=c i
  simp only [A,dif_pos i.property]
  rw [dot_flip,dot_point,mul_comm,div_mul_cancel₀ _ hj]

lemma chance_measure {m d : ℕ} (y : V d) (S : Input m) (hy : y≠0) (b : BitField) :
    chance (Codes m d) (fun A => ∀ i∈S,dot d (A i) y=b) = (1/2:ℝ)^S.card := by
  let f := (measureRows y S).toAddMonoidHom
  have h (A : Codes m d) : (∀ i∈S,dot d (A i) y=b) ↔ f A=(fun _ => b) := by
    constructor
    · intro h; exact funext (fun i => h i.val i.property)
    · intro h i hi; exact congrFun h ⟨i,hi⟩
  rw [chance_eq _ h,chance_linear f (vector_measure_surj y S hy) (fun c => c=(fun _ => b)),
    chance_single]
  have he : Fintype.card (S→BitField)=2^S.card := by simp [ZMod.card]
  rw [he,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,one_div]

def HasVector {m d : ℕ} (A : Codes m d) (b : BitField) (S : Input m) : Prop :=
  ∃ y : V d,(b=0 → y≠0) ∧ ∀ i∈S,dot d (A i) y=b

lemma chance_bad_on_rows {m d : ℕ} (b : BitField) (S : Input m) :
    chance (Codes m d) (fun A => HasVector A b S) ≤ (2:ℝ)^d*(1/2)^S.card := by
  let Q (y : V d) (A : Codes m d) := (b=0 → y≠0) ∧ ∀ i∈S,dot d (A i) y=b
  have e : (fun A : Codes m d => HasVector A b S)=(fun A => ∃ y∈(univ : Finset (V d)),Q y A) := by
    funext A
    simp [Q,HasVector]
  rw [e]
  calc
    _ ≤ ∑ y : V d,chance (Codes m d) (Q y) := chance_union _ _ _ _
    _ ≤ ∑ _y : V d,(1/2:ℝ)^S.card := by
      apply sum_le_sum
      intro y _
      by_cases hy : y=0
      · subst y
        by_cases hs : S.Nonempty
        · obtain ⟨i,hi⟩ := hs
          rw [chance_eq _ (q:=fun _ => False) ?_,chance_none]
          · positivity
          · intro A
            exact ⟨fun h => h.1 (by simpa using (h.2 i hi).symm) rfl,False.elim⟩
        · have he := Finset.not_nonempty_iff_eq_empty.mp hs
          rw [he,card_empty,pow_zero,←chance_all (Codes m d)]
          exact chance_le _ (fun _ _ => trivial)
      · rw [←chance_measure y S hy b]
        exact chance_le _ (fun _ h => h.2)
    _ = _ := by simp [ZMod.card,nsmul_eq_mul]

lemma average_miss {m d : ℕ} (b : BitField) (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    avg (Codes m d) (fun A => prob p univ (HasVector A b)) ≤ (2:ℝ)^d*(1-p/2)^m := by
  change avg (Codes m d) (fun A => ∑ S ∈ (univ : Input m).powerset,
         if HasVector A b S then weight p univ S else 0) ≤ _
  rw [chance_swap]
  calc
    _ ≤ ∑ S∈(univ : Input m).powerset, weight p univ S*((2:ℝ)^d*(1/2)^S.card) := by
      apply sum_le_sum
      exact fun S _ => mul_le_mul_of_nonneg_left (chance_bad_on_rows b S) (weight_nonneg p hp hq _ _)
    _ = _ := by
      calc
        _ = (2:ℝ)^d * ∑ S∈(univ : Input m).powerset,(1/2:ℝ)^S.card*weight p univ S := by
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro S _
          ring
        _ = _ := by rw [tally_weight,card_univ,Fintype.card_fin]; congr 2 <;> ring

def combination {m d : ℕ} (S : Input m) (c : S → BitField) : Codes m d →ₗ[BitField] V d where
  toFun A := ∑ i,c i • A i.val
  map_add' A B := by simp [smul_add,sum_add_distrib]
  map_smul' a A := by simp [Finset.smul_sum,smul_smul,mul_comm a]

lemma combination_surj {m d : ℕ} (S : Input m) (c : S → BitField) (hc : c≠0) :
    Function.Surjective (combination (d:=d) S c) := by
  obtain ⟨i,hi⟩ : ∃ i,c i≠0 := by
    by_contra! h
    exact hc (funext h)
  have hi' : c i=1 := (ztwo_cases (c i)).resolve_left hi
  intro x
  refine ⟨(fun j => if j=i.val then x else 0),?_⟩
  change (∑ j : S,c j • (if j.val=i.val then x else 0))=x
  rw [Finset.sum_eq_single i]
  · simp [hi']
  · intro j _ hji
    rw [if_neg (fun h => hji (Subtype.ext h)),smul_zero]
  · simp

lemma dependence_chance {m d : ℕ} (S : Input m) :
    chance (Codes m d) (fun A => ¬LinearIndependent BitField (fun i : S => A i)) ≤
      (2:ℝ)^S.card*(2:ℝ)⁻¹^d := by
  calc
    _ ≤ chance (Codes m d) (fun A => ∃ c∈(univ : Finset (S → BitField)),
      c≠0 ∧ combination S c A=0) := by
      apply chance_le
      intro A h
      rw [Fintype.linearIndependent_iff] at h
      push Not at h
      obtain ⟨c,hz,i,hi⟩ := h
      exact ⟨c,mem_univ _,fun e => hi (congrFun e i),hz⟩
    _ ≤ ∑ c : S → BitField,chance (Codes m d) (fun A => c≠0 ∧ combination S c A=0) :=
      chance_union _ _ _ _
    _ ≤ ∑ _c : S → BitField,(2:ℝ)⁻¹^d := by
      apply sum_le_sum
      intro c _
      by_cases hc : c=0
      · simp [hc,chance_none]
      · rw [chance_eq _ (fun A => and_iff_right hc)]
        have e := chance_linear ((combination (d:=d) S c).toAddMonoidHom)
          (combination_surj S c hc) (fun y => y=0)
        change (chance (Codes m d) (fun A => ((combination S c).toAddMonoidHom) A=0)) ≤ _
        rw [e]
        rw [chance_single]
        simp [ZMod.card,inv_pow]
    _ = _ := by simp [ZMod.card,nsmul_eq_mul]

lemma small_sets_bound {m k : ℕ} (hm : 1 ≤ m) :
    ((univ : Input m).powerset.filter (fun S => S.card ≤ k)).card ≤ (k+1)*m^k := by
  let E := (univ : Input m)
  have hsub : (E.powerset.filter (fun S => S.card ≤ k)) ⊆
      (range (k+1)).biUnion (fun i => E.powersetCard i) := by
    intro S hS
    obtain ⟨hS,hk⟩ := mem_filter.mp hS
    exact mem_biUnion.mpr ⟨S.card,mem_range.mpr (Nat.lt_succ_of_le hk),
      mem_powersetCard.mpr ⟨mem_powerset.mp hS,rfl⟩⟩
  calc
    _ ≤ ((range (k+1)).biUnion (fun i => E.powersetCard i)).card := card_le_card hsub
    _ ≤ ∑ i∈range (k+1),(E.powersetCard i).card := card_biUnion_le
    _ ≤ ∑ _i∈range (k+1),m^k := by
      apply sum_le_sum
      intro i hi
      rw [card_powersetCard,show E.card=m by simp [E]]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hm (Nat.le_of_lt_succ (mem_range.mp hi)))
    _ = _ := by simp

lemma bad_code_chance {m d k : ℕ} (hm : 1 ≤ m) :
    chance (Codes m d) (fun A => ¬IndependentSmall A k) ≤
      ((k+1)*m^k:ℕ)*(2:ℝ)^k*(2:ℝ)⁻¹^d := by
  let B := (univ : Input m).powerset.filter (fun S => S.card ≤ k)
  have hh := small_sets_bound (k:=k) hm
  calc
    _ ≤ chance (Codes m d) (fun A => ∃ S∈B,¬LinearIndependent BitField (fun i : S => A i)) := by
      apply chance_le
      intro A hA
      unfold IndependentSmall at hA
      push Not at hA
      obtain ⟨S,hk,hS⟩ := hA
      exact ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S),hk⟩,hS⟩
    _ ≤ ∑ S∈B,chance (Codes m d) (fun A => ¬LinearIndependent BitField (fun i : S => A i)) :=
      chance_union _ _ _ _
    _ ≤ ∑ _S∈B,(2:ℝ)^k*(2:ℝ)⁻¹^d := by
      apply sum_le_sum
      intro S hS
      exact (dependence_chance S).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (mem_filter.mp hS).2) (by positivity))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)

lemma chance_large {A : Type} [Fintype A] (f : A → ℝ) (hf : ∀ a,0 ≤ f a) (c : ℝ) (hc : 0 ≤ c) :
    c*chance A (fun a => c < f a) ≤ avg A f := by
  rw [chance,←avg_mul_left]
  apply avg_mono
  intro a
  by_cases h : c < f a
  · simpa [h] using h.le
  · simpa [h] using hf a

lemma choose_code {m d k : ℕ} (b : BitField) (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (hm : 1 ≤ m)
    (hD : ((k+1)*m^k:ℕ)*(2:ℝ)^k*(2:ℝ)⁻¹^d ≤ 1/4)
    (hM : (2:ℝ)^d*(1-p/2)^m ≤ 1/16) :
    ∃ A : Codes m d,IndependentSmall A k ∧ prob p univ (HasVector A b) ≤ 1/4 := by
  let f (A : Codes m d) := prob p univ (HasVector A b)
  have hD' := (bad_code_chance (d:=d) (k:=k) hm).trans hD
  have hM' := (chance_large f (fun _ => prob_nonneg hp hq _ _) (1/4) (by norm_num)).trans
    ((average_miss b p hp hq).trans hM)
  by_contra! h
  have hfull : chance (Codes m d) (fun _ => True) ≤
      chance (Codes m d) (fun A => (¬IndependentSmall A k)∨1/4 < f A) :=
    chance_le _ (fun A _ => or_iff_not_imp_left.mpr (fun hn => h A (not_not.mp hn)))
  rw [chance_all] at hfull
  have he := hfull.trans (chance_or _ _ _)
  linarith only [hD',hM',he]

open PEqualNP.CircuitLowerBounds

abbrev Family (m : ℕ) := Finset (Input m)

def cover {m : ℕ} (F : Family m) (X : Input m) : Prop :=
  ∃ S∈F,S ⊆ X

def small {m : ℕ} (l : ℕ) (F : Family m) : Prop := ∀ S∈F,S.card ≤ l

def cap (l t : ℕ) := l.factorial*(t-1)^l

def leakage (l t : ℕ) : ℝ := (1-(1/2:ℝ)^l)^t

lemma cap_pos (l t : ℕ) (ht : 2 ≤ t) : 1 ≤ cap l t := by
  unfold cap
  exact Nat.mul_pos (Nat.factorial_pos _) (pow_pos (by omega) _)

lemma leak_nonneg (l t : ℕ) : 0 ≤ leakage l t := by
  exact pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) _

lemma merge_core {m d l t : ℕ} {A : Codes m d} (hi : IndependentSmall A (l*t))
    (b : BitField) {F G : Family m} {K : Input m}
    (hG : G ⊆ F) (hs : small l F) (hGcard : G.card=t) (hK : IsSunflower G K) :
    chance (V d) (fun y => K ⊆ reads A b y ∧ ¬cover F (reads A b y)) ≤ leakage l t := by
  let D := G.image (fun T => T\K)
  let U := D.biUnion id
  have hcard : D.card=t := by
    rw [←hGcard]
    apply card_image_of_injOn
    intro a ha c hc he
    have h₁ := union_sdiff_of_subset (hK.1 a ha)
    have h₂ := union_sdiff_of_subset (hK.1 c hc)
    change a\K=c\K at he
    rw [he,h₂] at h₁
    exact h₁.symm
  have hD (T : Input m) (hT : T∈D) : T ⊆ U ∧ T.card ≤ l := by
    refine ⟨fun i hi => mem_biUnion.mpr ⟨T,hT,hi⟩,?_⟩
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hT
    exact (card_le_card sdiff_subset).trans (hs S (hG hS))
  have hU : U.card ≤ l*t := by
    calc
      _ ≤ ∑ T∈D,T.card := card_biUnion_le
      _ ≤ ∑ _T∈D,l := sum_le_sum (fun T hT => (hD T hT).2)
      _ = _ := by simp [hcard,Nat.mul_comm]
  have hdisj (S : Input m) (hS : S∈D) (T : Input m) (hT : T∈D) (hne : S≠T) : Disjoint S T := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hS
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hT
    apply disjoint_left.mpr
    intro i hi hj
    have e := hK.2 a ha b hb (fun h => hne (congrArg (fun z => z\K) h))
    exact (mem_sdiff.mp hi).2 (e ▸ mem_inter.mpr ⟨(mem_sdiff.mp hi).1,(mem_sdiff.mp hj).1⟩)
  calc
    _ ≤ chance (V d) (fun y => ∀ T∈D, ¬T ⊆ (reads A b y ∩ U)) := by
      apply chance_le
      rintro y ⟨ha,hb⟩ T hT hsub
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hT
      apply hb
      refine ⟨S,hG hS,?_⟩
      rw [←union_sdiff_of_subset (hK.1 S hS)]
      exact union_subset ha (hsub.trans inter_subset_left)
    _ = prob (1/2) U (fun X => ∀ T∈D, ¬T⊆X) :=
      reads_uniform A hi b hU (fun X => ∀ T∈D, ¬T⊆X)
    _ ≤ _ := by
      rw [leakage,←hcard]
      exact no_petal (by norm_num) (by norm_num) D U l hD hdisj

lemma compress_terms {m d l t : ℕ} {A : Codes m d} (hi : IndependentSmall A (l*t))
    (b : BitField) (ht : 2 ≤ t) (F : Family m) (hs : small l F) :
    ∃ G : Family m, small l G ∧ G.card ≤ cap l t ∧
      (∀ X,cover F X → cover G X) ∧
      chance (V d) (fun y => cover G (reads A b y) ∧ ¬cover F (reads A b y)) ≤ F.card*leakage l t := by
  induction hsize : F.card using Nat.strong_induction_on generalizing F with
  | ind k ih =>
    by_cases hb : F.card ≤ cap l t
    · refine ⟨F,hs,hb,fun _ h => h,?_⟩
      rw [chance_eq _ (q:=fun _ => False) (fun _ => ⟨fun h => h.2 h.1,False.elim⟩),chance_none]
      exact mul_nonneg (by positivity) (leak_nonneg _ _)
    · obtain ⟨D,hD,K,hc,hK⟩ := exists_sunflower l t F ht hs (lt_of_not_ge hb)
      let J := insert K (F\D)
      have hd : J.card < F.card := by
        have e := card_insert_le K (F\D)
        rw [card_sdiff_of_subset hD,hc] at e
        have := card_le_card hD
        change J.card≤F.card-t+1 at e
        omega
      have hJ : small l J := by
        intro S hS
        rcases mem_insert.mp hS with rfl|hS
        · have hne : D.Nonempty := card_pos.mp (by omega)
          obtain ⟨T,hT⟩ := hne
          exact (card_le_card (hK.1 T hT)).trans (hs T (hD hT))
        · exact hs S (mem_sdiff.mp hS).1
      have hFJ (X : Input m) : cover F X → cover J X := by
        rintro ⟨S,hS,hX⟩
        by_cases he : S∈D
        · exact ⟨K,mem_insert_self _ _,(hK.1 S he).trans hX⟩
        · exact ⟨S,mem_insert_of_mem (mem_sdiff.mpr ⟨hS,he⟩),hX⟩
      obtain ⟨G,hG,hcap,hFG,hcG⟩ := ih _ (hd.trans_eq hsize) J hJ rfl
      refine ⟨G,hG,hcap,fun X h => hFG X (hFJ X h),?_⟩
      calc
        _ ≤ chance (V d) (fun y => (cover G (reads A b y) ∧ ¬cover J (reads A b y)) ∨
            (K ⊆ reads A b y ∧ ¬cover F (reads A b y))) := by
          apply chance_le
          rintro y ⟨hG,hF⟩
          by_cases hJ : cover J (reads A b y)
          · right
            obtain ⟨S,hS,hY⟩ := hJ
            rcases mem_insert.mp hS with rfl|hS
            · exact ⟨hY,hF⟩
            · exact (hF ⟨S,(mem_sdiff.mp hS).1,hY⟩).elim
          · exact Or.inl ⟨hG,hJ⟩
        _ ≤ _ := (chance_or _ _ _).trans
          ((add_le_add hcG (merge_core hi b hD hs hc hK)).trans (by
            rw [←add_one_mul]
            rw [←hsize]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt hd)) (leak_nonneg _ _)))

def gateBit {m : ℕ} (F : Family m) (X : Input m) : Bool := decide (cover F X)

def rawGate {m : ℕ} (xs : List (Family m)) (g : Gate) : Family m :=
  match g.op,g.inputs with
  | .and, [] => {∅}
  | .or, [] => ∅
  | .and, [i] | .or, [i] => xs.getD i ∅
  | .and, [i,j] => ((xs.getD i ∅).product (xs.getD j ∅)).image (fun z => z.1∪z.2)
  | .or, [i,j] => xs.getD i ∅ ∪ xs.getD j ∅
  | _, _ => ∅

def monoGate (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def binaryCap (l t : ℕ) := 2*(cap l t+1)^2

lemma binary_bounds (k : ℕ) : 1 ≤ 2*(k+1)^2 ∧ k ≤ 2*(k+1)^2 ∧
    k*k ≤ 2*(k+1)^2 ∧ k+k ≤ 2*(k+1)^2 := by
  have h := Nat.pow_le_pow_left (Nat.le_succ k) 2
  have h' := Nat.pow_le_pow_right (show 1 ≤ k+1 by omega) (show 1 ≤ 2 by decide)
  rw [pow_one] at h'
  have h₁ : 1 ≤ (k+1)^2 := (by omega : 1 ≤ k+1).trans h'
  simp only [Nat.succ_eq_add_one,pow_two] at h ⊢ h₁ h'
  omega

lemma getD_map_zero {m : ℕ} (xs : List (Family m)) (X : Input m) (i : ℕ) :
    (xs.map (fun F => gateBit F X)).getD i false = gateBit (xs.getD i ∅) X := by
  have hz : gateBit (∅ : Family m) X=false := by simp [gateBit,cover]
  rw [←hz,List.getD_map]

lemma raw_gate_eval {m : ℕ} (xs : List (Family m)) (g : Gate) (hg : monoGate g) (X : Input m) :
    gateBit (rawGate xs g) X =
      g.op.eval (g.inputs.map (fun i => (xs.map (fun F => gateBit F X)).getD i false)) := by
  rcases g with ⟨op,gs⟩
  obtain ⟨ho|ho,hl⟩ := hg
  all_goals
    dsimp at ho hl ⊢
    subst op
    rcases gs with _|⟨i,_|⟨j,_|⟨k,ks⟩⟩⟩
    · simp [rawGate,gateBit,cover,GateOp.eval]
    · simp only [rawGate,GateOp.eval,List.map_cons,List.map_nil,List.all_cons,List.all_nil,
        List.any_cons,List.any_nil,id,Bool.and_true,Bool.or_false,getD_map_zero]
    · simp only [rawGate,GateOp.eval,List.map_cons,List.map_nil,List.all_cons,List.all_nil,
        List.any_cons,List.any_nil,id,Bool.and_true,Bool.or_false]
      rw [getD_map_zero,getD_map_zero]
      apply Bool.eq_iff_iff.mpr
      simp [gateBit,cover,Finset.union_subset_iff,and_assoc,or_and_right,exists_or] <;> aesop
    · simp at hl

lemma raw_gate_card {m l t : ℕ} (xs : List (Family m)) (g : Gate) (hg : monoGate g)
    (hB : ∀ i,(xs.getD i ∅).card ≤ cap l t) :
    (rawGate xs g).card ≤ binaryCap l t := by
  rcases g with ⟨op,gs⟩
  obtain ⟨ho|ho,hl⟩ := hg
  all_goals
    dsimp at ho hl ⊢
    subst op
    rcases gs with _|⟨i,_|⟨j,_|⟨k,ks⟩⟩⟩
    · simp only [rawGate,card_singleton,card_empty]
      first | exact (binary_bounds _).1 | exact Nat.zero_le _
    · simp only [rawGate]; exact (hB i).trans (binary_bounds _).2.1
    · simp only [rawGate]
      first
      | have he : (((xs.getD i ∅).product (xs.getD j ∅)).image
              (fun z => z.1∪z.2)).card ≤ ((xs.getD i ∅).product (xs.getD j ∅)).card := card_image_le
        exact he.trans ((card_product _ _).trans_le
          ((Nat.mul_le_mul (hB i) (hB j)).trans (binary_bounds _).2.2.1))
      | exact (card_union_le _ _).trans ((Nat.add_le_add (hB i) (hB j)).trans (binary_bounds _).2.2.2)
    · simp at hl

lemma eval_gate_mono (g : Gate) (hg : monoGate g) (f h : ℕ→Bool) (hle : ∀ i,f i≤h i) :
    g.op.eval (g.inputs.map f) ≤ g.op.eval (g.inputs.map h) := by
  apply Bool.le_iff_imp.mpr
  intro hf
  obtain ⟨ho|ho,_⟩ := hg
  · simp only [ho,GateOp.eval,List.all_eq_true,List.mem_map] at hf ⊢
    rintro z ⟨i,hi,rfl⟩
    exact Bool.le_iff_imp.mp (hle i) (hf _ ⟨i,hi,rfl⟩)
  · simp only [ho,GateOp.eval,List.any_eq_true,List.mem_map] at hf ⊢
    obtain ⟨_,⟨i,hi,rfl⟩,he⟩ := hf
    exact ⟨_,⟨i,hi,rfl⟩,Bool.le_iff_imp.mp (hle i) he⟩

lemma trim_chance {m l : ℕ} (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (F : Family m) :
    prob p univ (fun X => cover F X ∧ ¬cover (F.filter (fun S => S.card ≤ l)) X) ≤
      F.card*p^(l+1) := by
  let G := F.filter (fun S => l < S.card)
  calc
    _ ≤ prob p univ (fun X => ∃ S∈G,S ⊆ X) := by
      apply prob_le hp hq
      rintro X _ ⟨⟨S,hS,hX⟩,h⟩
      refine ⟨S,mem_filter.mpr ⟨hS,?_⟩,hX⟩
      exact lt_of_not_ge (fun he => h ⟨S,mem_filter.mpr ⟨hS,he⟩,hX⟩)
    _ ≤ ∑ S∈G,prob p univ (fun X => S ⊆ X) := prob_union hp hq _ _ _
    _ ≤ ∑ S∈G,p^(l+1) := by
      apply sum_le_sum
      intro S hS
      rw [prob_subset_event p (subset_univ S)]
      exact pow_rev hp hq (mem_filter.mp hS).2
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card (filter_subset _ F))) (pow_nonneg hp _)

def cutCost (l t : ℕ) (p : ℝ) : ℝ := binaryCap l t*p^(l+1)
def mergeCost (l t : ℕ) : ℝ := binaryCap l t*leakage l t

lemma gate_approx {m d l t : ℕ} {A : Codes m d} (hi : IndependentSmall A (l*t))
    (b : BitField) (ht : 2 ≤ t) (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (xs : List (Family m)) (g : Gate) (hg : monoGate g)
    (hB : ∀ i,(xs.getD i ∅).card ≤ cap l t) :
    ∃ F : Family m, F.card ≤ cap l t ∧ small l F ∧
      prob p univ (fun X => gateBit (rawGate xs g) X=true ∧ gateBit F X=false) ≤ cutCost l t p ∧
      chance (V d) (fun y => gateBit F (reads A b y)=true ∧ gateBit (rawGate xs g) (reads A b y)=false) ≤ mergeCost l t := by
  let R := rawGate xs g
  let T := R.filter (fun S => S.card ≤ l)
  obtain ⟨F,hS,hF,hmon,he⟩ := compress_terms hi b ht T (fun S hS => (mem_filter.mp hS).2)
  have hcard := raw_gate_card xs g hg hB
  refine ⟨F,hF,hS,?_,?_⟩
  · calc
      _ ≤ prob p univ (fun X => cover R X ∧ ¬cover T X) := by
        apply prob_le hp hq
        intro X _
        simp [gateBit]
        exact fun h₁ h₂ => ⟨h₁,fun h => h₂ (hmon X h)⟩
      _ ≤ _ := (trim_chance p hp hq R).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hp _))
  · calc
      _ ≤ chance (V d) (fun y => cover F (reads A b y) ∧ ¬cover T (reads A b y)) := by
        apply chance_le
        intro y
        simp only [gateBit,decide_eq_true_eq,decide_eq_false_iff_not]
        exact fun ⟨h₁,h₂⟩ => ⟨h₁,fun ⟨S,hS,hY⟩ => h₂ ⟨S,(mem_filter.mp hS).1,hY⟩⟩
      _ ≤ _ := he.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (card_le_card (filter_subset _ R)).trans hcard) (leak_nonneg _ _))

def drive (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

def cardsOK {m : ℕ} (l t : ℕ) (xs : List (Family m)) : Prop :=
  ∀ i,(xs.getD i ∅).card ≤ cap l t ∧ small l (xs.getD i ∅)

lemma scoped_getD {T : Type} (w : List T) (d x : T) (i : ℕ) :
    (w++[x]).getD i d = if i=w.length then x else w.getD i d := by
  rcases lt_trichotomy i w.length with h|rfl|h
  · rw [List.getD_append _ _ _ _ h,if_neg h.ne]
  · rw [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self,if_pos rfl]
    rfl
  · rw [List.getD_append_right _ _ _ _ h.le,if_neg h.ne']
    rw [List.getD_eq_default _ d (by simp; omega),List.getD_eq_default _ d h.le]

lemma append_wire_le (w w' : List Bool) (x y : Bool) (hl : w.length=w'.length)
    (hw : ∀ i,w.getD i false ≤ w'.getD i false) (h : x≤y) :
    ∀ i,(w++[x]).getD i false ≤ (w'++[y]).getD i false := by
  intro i
  rw [scoped_getD,scoped_getD,hl]
  by_cases hi : i=w'.length
  · simp only [hi,if_true]; exact h
  · simp only [hi,if_false]; exact hw i

def PosOK {m : ℕ} (w : Input m→List Bool) (xs : List (Family m)) (E : Input m→Prop) : Prop :=
  ∀ X,¬E X → ∀ i,(w X).getD i false ≤ gateBit (xs.getD i ∅) X

def NegOK {m d : ℕ} (A : Codes m d) (b : BitField) (w : Input m→List Bool)
    (xs : List (Family m)) (E : V d→Prop) : Prop :=
  ∀ y,¬E y → ∀ i,gateBit (xs.getD i ∅) (reads A b y) ≤ (w (reads A b y)).getD i false

lemma approx_trace {m d l t : ℕ} {A : Codes m d} (hi : IndependentSmall A (l*t))
    (b : BitField) (ht : 2 ≤ t) (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (gs : List Gate) (hg : ∀ g∈gs,monoGate g)
    (w : Input m→List Bool) (xs : List (Family m))
    (hlen : ∀ X,(w X).length=xs.length) (hx : cardsOK l t xs)
    (P : Input m→Prop) (N : V d→Prop) (hP : PosOK w xs P) (hN : NegOK A b w xs N) :
    ∃ zs : List (Family m),∃ P' : Input m→Prop,∃ N' : V d→Prop,
      PosOK (fun X => gs.foldl drive (w X)) zs P' ∧
      NegOK A b (fun X => gs.foldl drive (w X)) zs N' ∧ cardsOK l t zs ∧
      prob p univ P' ≤ prob p univ P+gs.length*cutCost l t p ∧
      chance (V d) N' ≤ chance (V d) N+gs.length*mergeCost l t := by
  induction gs generalizing w xs P N with
  | nil =>
    refine ⟨xs,P,N,hP,hN,hx,?_,?_⟩ <;> simp
  | cons g gs ih =>
    have hg' := hg g (List.mem_cons_self ..)
    obtain ⟨F,hF,hSmall,hcut,hmerge⟩ := gate_approx hi b ht p hp hq xs g hg' (fun i => (hx i).1)
    let ws : Input m→List Bool := fun X => drive (w X) g
    let ys := xs++[F]
    let Pcut (X : Input m) := gateBit (rawGate xs g) X=true ∧ gateBit F X=false
    let Nmerge (y : V d) := gateBit F (reads A b y)=true ∧ gateBit (rawGate xs g) (reads A b y)=false
    have hPL : PosOK ws ys (fun X => P X∨Pcut X) := by
      intro X hX i
      have h₁ := hP X (fun h => hX (Or.inl h))
      have h₂ : gateBit (rawGate xs g) X ≤ gateBit F X := by
        apply Bool.le_iff_imp.mpr
        intro he
        cases hf : gateBit F X
        · exact (hX (Or.inr ⟨he,hf⟩)).elim
        · rfl
      have h₃ : g.op.eval (g.inputs.map (fun j => (w X).getD j false)) ≤ gateBit F X := by
        rw [raw_gate_eval xs g hg' X] at h₂
        exact (eval_gate_mono g hg' _ _ (fun j => (h₁ j).trans_eq (getD_map_zero xs X j).symm)).trans h₂
      simp only [ws,drive,ys,scoped_getD,hlen]
      by_cases hI : i=xs.length <;> simp only [hI,if_true,if_false] <;>
        first | exact h₃ | exact h₁ i
    have hNL : NegOK A b ws ys (fun y => N y∨Nmerge y) := by
      intro y hy i
      let X := reads A b y
      have h₁ := hN y (fun h => hy (Or.inl h))
      have h₂ : gateBit F X ≤ gateBit (rawGate xs g) X := by
        apply Bool.le_iff_imp.mpr
        intro he
        cases hf : gateBit (rawGate xs g) X
        · exact (hy (Or.inr ⟨he,hf⟩)).elim
        · rfl
      have h₃ : gateBit F X ≤ g.op.eval (g.inputs.map (fun j => (w X).getD j false)) := by
        rw [raw_gate_eval xs g hg' X] at h₂
        exact h₂.trans (eval_gate_mono g hg' _ _ (fun j => (getD_map_zero xs X j).trans_le (h₁ j)))
      change gateBit (ys.getD i ∅) X ≤ (ws X).getD i false
      simp only [ws,drive,ys,scoped_getD,hlen]
      by_cases hI : i=xs.length <;> simp only [hI,if_true,if_false] <;>
        first | exact h₃ | exact h₁ i
    have hYs : cardsOK l t ys := by
      intro i
      change ((xs++[F]).getD i ∅).card ≤ cap l t ∧ small l ((xs++[F]).getD i ∅)
      rw [scoped_getD]
      by_cases hi : i=xs.length
      · simpa only [hi,if_true] using And.intro hF hSmall
      · rw [if_neg hi]; exact hx i
    have hLen (X : Input m) : (ws X).length=ys.length := by simp only [ws,ys,drive,List.length_append,List.length_singleton,hlen]
    obtain ⟨zs,P',N',hp',hn',hz,hbp,hbn⟩ :=
      ih (fun g h => hg g (List.mem_cons_of_mem _ h)) ws ys hLen hYs _ _ hPL hNL
    refine ⟨zs,P',N',hp',hn',hz,?_,?_⟩
    · have hh := (prob_or hp hq (univ : Input m) P Pcut).trans (add_le_add_right hcut _)
      rw [List.length_cons,Nat.cast_succ]
      linarith only [hbp,hh]
    · have hh := (chance_or (V d) N Nmerge).trans (add_le_add_right hmerge _)
      rw [List.length_cons,Nat.cast_succ]
      linarith only [hbn,hh]

lemma chance_term {m d l t : ℕ} {A : Codes m d} (hA : IndependentSmall A (l*t))
    (b : BitField) (ht : 2 ≤ t) {S : Input m} (hS : S.card ≤ l) :
    (1/2:ℝ)^l ≤ chance (V d) (fun y => S ⊆ reads A b y) := by
  have hs : S.card ≤ l*t := hS.trans (Nat.le_mul_of_pos_right l (by omega))
  have h := reads_uniform A hA b hs (fun X => S ⊆ X)
  rw [prob_subset_event (1/2) subset_rfl] at h
  calc
    _ ≤ (1/2:ℝ)^S.card := pow_rev (by norm_num) (by norm_num) hS
    _ = chance (V d) (fun y => S ⊆ reads A b y ∩ S) := h.symm
    _ ≤ _ := chance_le _ (fun _ hy => hy.trans inter_subset_left)

def initial {m : ℕ} (xs : List (Family m)) (X : Input m) : List Bool := xs.map (fun F => gateBit F X)

lemma separation {m d l t : ℕ} {A : Codes m d} (hi : IndependentSmall A (l*t))
    (b : BitField) (ht : 2 ≤ t) (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (gs : List Gate) (gmono : ∀ g∈gs,monoGate g) (o : ℕ)
    (xs : List (Family m)) (hxs : cardsOK l t xs)
    (F : Input m→Prop) (E : V d→Prop)
    (hpF : prob p univ (fun X => ¬F X)+gs.length*cutCost l t p < 1)
    (hnF : chance (V d) E+gs.length*mergeCost l t < (1/2:ℝ)^l)
    (hE : ∀ y,F (reads A b y) → E y) :
    ¬ ∀ X,(gs.foldl drive (initial xs X)).getD o false=true ↔ F X := by
  intro hC
  have hpos : PosOK (initial xs) xs (fun _ => False) := fun X _ i => (getD_map_zero xs X i).le
  have hneg : NegOK A b (initial xs) xs (fun _ => False) := fun y _ i => (getD_map_zero xs _ i).ge
  obtain ⟨Z,P,N,hP,hN,hZ,hpc,hnc⟩ :=
    approx_trace hi b ht p hp hq gs gmono (initial xs) xs (fun _ => List.length_map _) hxs _ _ hpos hneg
  have hz : (Z.getD o ∅).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have hh := prob_le hp hq (univ : Input m) (P:=fun _ => True) (Q:=fun X => (¬F X)∨P X) (by
      intro X _ _
      by_cases hF : F X
      · right
        by_contra hPX
        have hO := (hC X).mpr hF
        have ho := hP X hPX o
        rw [hO,he] at ho
        have hff : gateBit (∅ : Family m) X=false := by simp [gateBit,cover]
        rw [hff] at ho
        exact Bool.noConfusion (Bool.le_iff_imp.mp ho rfl)
      · exact Or.inl hF)
    rw [prob_one] at hh
    have hp' := hh.trans (prob_or hp hq univ _ _)
    have zero : prob p (univ : Input m) (fun _ => False)=0 := by simp [prob]
    rw [zero,zero_add] at hpc
    linarith only [hp',hpc,hpF]
  obtain ⟨S,hS⟩ := hz
  have hc := chance_term hi b ht ((hZ o).2 S hS)
  have hn' : chance (V d) (fun y => S ⊆ reads A b y) ≤ chance (V d) (fun y => E y∨N y) := by
    apply chance_le
    intro y hy
    by_cases hn : N y
    · exact Or.inr hn
    · left
      apply hE
      apply (hC _).mp
      have he : gateBit (Z.getD o ∅) (reads A b y)=true := decide_eq_true ⟨S,hS,hy⟩
      exact Bool.le_iff_imp.mp (hN y hn o) he
  rw [chance_none,zero_add] at hnc
  have hf := hn'.trans (chance_or _ _ _)
  linarith only [hc,hf,hnc,hnF]

def mass (q : ℕ) := q^8
def dim (q : ℕ) := q^3
def density (q : ℕ) : ℝ := 2/(q:ℝ)^4

lemma density_bounds (q : ℕ) (hq : 2 ≤ q) : 0 ≤ density q ∧ density q ≤ 1 := by
  have h : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hr : (2:ℝ)^4 ≤ (q:ℝ)^4 := pow_le_pow_left₀ (by norm_num) h _
  constructor
  · unfold density; positivity
  · unfold density; apply (div_le_one (by positivity)).mpr; linarith

lemma exp_gap (a d e : ℕ) (h : a+e ≤ d) :
    (2:ℝ)^a*((2:ℝ)⁻¹)^d ≤ (1/2:ℝ)^e := by
  have he : (2:ℝ)^a*(2:ℝ)^e ≤ (2:ℝ)^d := by
    rw [←pow_add]
    exact pow_le_pow_right₀ (by norm_num) h
  rw [inv_pow,div_pow,one_pow]
  simpa only [div_eq_mul_inv] using
    (div_le_div_iff₀ (by positivity : 0 < (2:ℝ)^d) (by positivity : 0 < (2:ℝ)^e)).mpr (by simpa using he)

lemma parameter_indep (l q : ℕ) (hq : 10*l+4 ≤ q) :
    ((l*q+1)*mass q^(l*q):ℕ)*(2:ℝ)^(l*q)*(2:ℝ)⁻¹^(dim q) ≤ 1/4 := by
  let k := l*q
  have hq2 : 2 ≤ q := by omega
  have h₁ : k+1 ≤ 2^(k+1) := Nat.lt_two_pow_self.le
  have h₂ : (mass q)^k ≤ 2^(q*8*k) := by
    rw [pow_mul 2 (q*8) k]
    apply Nat.pow_le_pow_left _ k
    unfold mass
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 8
  have hnat : (k+1)*(mass q)^k ≤ 2^(k+1+q*8*k) := by
    rw [pow_add]
    exact Nat.mul_le_mul h₁ h₂
  have hreal : ((k+1)*mass q^k:ℕ) ≤ (2:ℝ)^(k+1+q*8*k) := by exact_mod_cast hnat
  have hExp : k+1+q*8*k+k+2 ≤ dim q := by
    have hqle : q ≤ q^2 := by
      have h := Nat.mul_le_mul_right q (show 1 ≤ q by omega)
      simpa [pow_two,Nat.mul_comm] using h
    have hconst : 1 ≤ q^2 := Nat.one_le_pow _ _ (by omega)
    have h := Nat.mul_le_mul_right (q^2) hq
    have hl := Nat.mul_le_mul_left (2*l) hqle
    simp only [dim] at *
    dsimp only [k]
    nlinarith only [h,hconst,hl]
  calc
    _ ≤ (2:ℝ)^(k+1+q*8*k)*(2:ℝ)^k*(2:ℝ)⁻¹^(dim q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hreal (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [←pow_add]
      have hh := exp_gap _ _ 2 hExp
      norm_num at hh ⊢
      exact hh

lemma reciprocal_round (a : ℕ) (ha : 1 ≤ a) :
    (1-(a:ℝ)⁻¹)^a ≤ (1/2:ℝ) := by
  let v := (a:ℝ)⁻¹
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have h1 : v ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast ha)
  have hB : (2:ℝ) ≤ (1+v)^a := by
    have e := one_add_mul_le_pow (a:=v) (by linarith) a
    have hV : (a:ℝ)*v=1 := mul_inv_cancel₀ ha'.ne'
    linarith only [e,hV]
  have hprod : (1-v)*(1+v) ≤ 1 := by nlinarith only [sq_nonneg v]
  have hP := pow_le_one₀ (n:=a) (mul_nonneg (sub_nonneg.mpr h1) (by linarith)) hprod
  rw [mul_pow] at hP
  have e := (mul_le_mul_of_nonneg_left hB (pow_nonneg (sub_nonneg.mpr h1) a)).trans hP
  change (1-v)^a ≤ (1/2:ℝ)
  linarith

lemma parameter_miss (q : ℕ) (hq : 2 ≤ q) :
    (2:ℝ)^(dim q)*(1-density q/2)^(mass q) ≤ 1/16 := by
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : density q/2=((q^4:ℕ):ℝ)⁻¹ := by
    unfold density
    push_cast
    ring
  have hc : mass q = q^4*q^4 := by unfold mass; rw [←pow_add]
  have ha : 1 ≤ q^4 := Nat.one_le_pow _ _ (by omega)
  have hb := reciprocal_round (q^4) ha
  have hn : 0 ≤ 1-((q^4:ℕ):ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast ha))
  have hExp : dim q+4 ≤ q^4 := by
    have e : 4 ≤ q^3 := by
      exact (by decide : 4 ≤ 2^3).trans (Nat.pow_le_pow_left hq _)
    have k := Nat.mul_le_mul_left (q^3) hq
    have hk : q^3*2 ≤ q^4 := by simpa only [pow_succ] using k
    unfold dim
    omega
  rw [hs,hc,pow_mul]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hn _) hb _) (by positivity)).trans ?_
  calc
    _ ≤ (1/2:ℝ)^4 := by
      simpa only [show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num] using exp_gap (dim q) (q^4) 4 hExp
    _ = _ := by norm_num

def sizeConst (l : ℕ) : ℝ := 2*((l.factorial:ℝ)+1)^2

lemma parameter_cap (l q : ℕ) (hq : 2 ≤ q) :
    (binaryCap l q:ℝ) ≤ sizeConst l*(q:ℝ)^(2*l) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hpow : (1:ℝ) ≤ (q:ℝ)^l := one_le_pow₀ hq'
  have ht : (cap l q:ℝ) ≤ (l.factorial:ℝ)*(q:ℝ)^l := by
    unfold cap
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.sub_le q 1) l) (by positivity)
  have h₁ : (cap l q:ℝ)+1 ≤ ((l.factorial:ℝ)+1)*(q:ℝ)^l := by
    rw [add_mul,one_mul]
    exact add_le_add ht hpow
  unfold binaryCap sizeConst
  push_cast
  rw [pow_mul,←pow_mul]
  rw [show (q:ℝ)^(2*l)=((q:ℝ)^l)^2 by rw [mul_comm,pow_mul]]
  rw [mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2) (by norm_num)

lemma parameter_cut (B l : ℕ) (hl : B ≤ l) :
    ∀ᶠ q : ℕ in atTop,(q:ℝ)^B*cutCost l q (density q) < 1/4 := by
  let L := sizeConst l*(2:ℝ)^(l+1)
  have hlim : Tendsto (fun q : ℕ => L*(q:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul L
  filter_upwards [hlim.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    eventually_ge_atTop (2:ℕ)] with q hlim h2
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hp : 0 < (q:ℝ) := by linarith
  have hc : (q:ℝ)^(B+2*l)*(q:ℝ) ≤ (q:ℝ)^(4*(l+1)) := by
    rw [←pow_succ]
    exact pow_le_pow_right₀ hq (by omega)
  have hdiv : (q:ℝ)^(B+2*l)/(q:ℝ)^(4*(l+1)) ≤ (q:ℝ)⁻¹ := by
    rw [←one_div]
    apply (div_le_div_iff₀ (by positivity) hp).mpr
    simpa using hc
  apply lt_of_le_of_lt _ hlim
  calc
    _ ≤ (q:ℝ)^B*(sizeConst l*(q:ℝ)^(2*l)*(density q)^(l+1)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (parameter_cap l q h2) (pow_nonneg (density_bounds q h2).1 _)) (by positivity)
    _ = L*((q:ℝ)^(B+2*l)/(q:ℝ)^(4*(l+1))) := by
      unfold density L
      rw [div_pow,←pow_mul,pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiv (by unfold L sizeConst; positivity)

lemma parameter_merge (B l : ℕ) :
    ∀ᶠ q : ℕ in atTop,(q:ℝ)^B*mergeCost l q < (1/2:ℝ)^(l+2) := by
  let f := 1-(1/2:ℝ)^l
  have hfn : 0 ≤ f := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hfl : |f| < 1 := by
    rw [abs_of_nonneg hfn]
    dsimp [f]
    have h : 0 < (1/2:ℝ)^l := by positivity
    linarith
  have hlim : Tendsto (fun q : ℕ => sizeConst l * ((q:ℝ)^(B+2*l)*f^q)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_abs_lt_one (B+2*l) hfl).const_mul (sizeConst l)
  filter_upwards [hlim.eventually (Iio_mem_nhds (by positivity : (0:ℝ) < (1/2)^(l+2))),
    eventually_ge_atTop (2:ℕ)] with q hlim h2
  apply lt_of_le_of_lt _ hlim
  calc
    _ ≤ (q:ℝ)^B*(sizeConst l*(q:ℝ)^(2*l)*f^q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (parameter_cap l q h2)
        (pow_nonneg hfn _)) (by positivity)
    _ = _ := by rw [pow_add]; ring

lemma hard_instance (B : ℕ) (b : BitField) :
    ∃ q₀ : ℕ,∀ q : ℕ,q₀ ≤ q → ∃ A : Codes (mass q) (dim q),
      ∀ (gs : List Gate) (xs : List (Family (mass q))) (o : ℕ),
        (∀ g∈gs,monoGate g) → gs.length ≤ q^B →
        (∀ i,(xs.getD i ∅).card ≤ 1 ∧ small 1 (xs.getD i ∅)) →
        ¬ ∀ X,(gs.foldl drive (initial xs X)).getD o false=true ↔ ¬HasVector A b X := by
  let l := B+1
  have hg := (parameter_cut B l (by dsimp [l]; omega)).and (parameter_merge B l)
  have he := hg.and (eventually_ge_atTop (10*l+4))
  obtain ⟨q₀,hq₀⟩ := eventually_atTop.mp he
  refine ⟨q₀,?_⟩
  intro q hq
  obtain ⟨⟨hcut,hmerge⟩,hparam⟩ := hq₀ q hq
  have hq2 : 2 ≤ q := by omega
  obtain ⟨hp,hs⟩ := density_bounds q hq2
  obtain ⟨A,hI,hP⟩ := choose_code b _ hp hs (by unfold mass; exact Nat.one_le_pow _ _ (by omega))
    (parameter_indep l q hparam) (parameter_miss q hq2)
  refine ⟨A,?_⟩
  intro gs xs o mono hg hxs
  have hsize : (gs.length:ℝ) ≤ (q:ℝ)^B := by exact_mod_cast hg
  have hN : chance (V (dim q)) (fun y => y=0) ≤ (1/2:ℝ)^(l+2) := by
    rw [chance_single]
    have he : Fintype.card (V (dim q))=2^(dim q) := by simp [ZMod.card]
    rw [he,Nat.cast_pow,Nat.cast_ofNat,←inv_pow,←one_div]
    apply pow_rev (by norm_num) (by norm_num)
    have hle : q ≤ q^3 := by
      calc q = q^1 := (pow_one _).symm
           _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    unfold dim
    omega
  refine separation hI b hq2 _ hp hs gs mono o xs ?_ (fun X => ¬HasVector A b X) (fun y => y=0) ?_ ?_ ?_
  · intro i
    obtain ⟨hsize,hsm⟩ := hxs i
    refine ⟨hsize.trans (cap_pos _ _ hq2),fun s hs => (hsm s hs).trans (by dsimp [l]; omega)⟩
  · have hle : prob (density q) univ (fun X => ¬¬HasVector A b X) ≤ 1/4 :=
      (prob_le hp hs _ (fun _ _ h => not_not.mp h)).trans hP
    have hcost := mul_le_mul_of_nonneg_right hsize (show 0 ≤ cutCost l q (density q) by unfold cutCost; positivity)
    linarith only [hle,hcost,hcut]
  · have hcost := mul_le_mul_of_nonneg_right hsize (show 0 ≤ mergeCost l q by unfold mergeCost; exact mul_nonneg (by positivity) (leak_nonneg _ _))
    rw [pow_add] at hmerge hN
    norm_num at hmerge hN
    linarith only [hN,hcost,hmerge,pow_pos (by norm_num : 0 < (1/2:ℝ)) l]
  · intro y hy
    by_contra h
    exact hy ⟨y,fun _ => h,fun i hi => (mem_filter.mp hi).2⟩

open PEqualNP.MetaComplexity

abbrev Index (n : ℕ) := Fin (2*(n*n*n))

def digit0 {n : ℕ} (e : Index n) := e.val % n
def digit1 {n : ℕ} (e : Index n) := e.val / n % n
def digit2 {n : ℕ} (e : Index n) := e.val / (n*n) % n
def permitted {n : ℕ} (e : Index n) := digit0 e < digit1 e ∧ digit1 e < digit2 e
def beta {n : ℕ} (e : Index n) : BitField := if n*n*n ≤ e.val then 1 else 0

def support3 {n : ℕ} [NeZero n] (e : Index n) : Finset (Fin n) :=
  {⟨digit0 e,Nat.mod_lt _ (NeZero.pos n)⟩,⟨digit1 e,Nat.mod_lt _ (NeZero.pos n)⟩,
    ⟨digit2 e,Nat.mod_lt _ (NeZero.pos n)⟩}

def row3 {n : ℕ} (e : Index n) : V n :=
  fun y => if y.val=digit0 e ∨ y.val=digit1 e ∨ y.val=digit2 e then 1 else 0

def rowPlus {n : ℕ} (e : Index n) : V (n+1) :=
  fun y => if y.val=n then beta e else
    if y.val=digit0 e ∨ y.val=digit1 e ∨ y.val=digit2 e then 1 else 0

def selectedClauses {n : ℕ} (x : Index n→Bool) : Set (Index n) :=
  {e | x e=true ∧ permitted e}

def rowSpan {n : ℕ} (x : Index n→Bool) : Submodule BitField (V n) :=
  Submodule.span BitField (Set.image row3 (selectedClauses x))

def rowSpanPlus {n : ℕ} (x : Index n→Bool) : Submodule BitField (V (n+1)) :=
  Submodule.span BitField (Set.image rowPlus (selectedClauses x))

def target (n : ℕ) : V (n+1) := fun i => if i.val=n then 1 else 0

def evalClause {n : ℕ} (T : Finset (Fin n)) (y : V n) : BitField := ∑ i∈T,y i

lemma dot_clause {n : ℕ} [NeZero n] (e : Index n) (y : V n) :
    dot n (row3 e) y=evalClause (support3 e) y := by
  change (∑ i : Fin n,row3 e i*y i)=∑ i∈support3 e,y i
  have he (i : Fin n) : i∈support3 e ↔ i.val=digit0 e ∨ i.val=digit1 e ∨ i.val=digit2 e := by
    simp only [support3,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff]
  calc
    _ = ∑ i : Fin n,if i∈support3 e then y i else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases h : i∈support3 e
      · simp only [row3,if_pos h,if_pos ((he i).mp h),one_mul]
      · simp only [row3,if_neg h,if_neg (fun e' => h ((he i).mpr e')),zero_mul]
    _ = _ := by
      rw [←sum_filter]
      congr 1
      exact filter_mem_eq_inter.trans (univ_inter _)

def packedClause {n : ℕ} (a b c : Fin n) (z : Fin 2) : Index n :=
  finProdFinEquiv (z,finProdFinEquiv (finProdFinEquiv (c,b),a))

lemma packed_digits {n : ℕ} [NeZero n] (a b c : Fin n) (z : Fin 2) :
    digit0 (packedClause a b c z)=a.val ∧ digit1 (packedClause a b c z)=b.val ∧
      digit2 (packedClause a b c z)=c.val ∧
        (n*n*n ≤ (packedClause a b c z).val ↔ z.val=1) := by
  let F := (packedClause a b c z).val
  have e : F=a.val+n*(b.val+n*(c.val+n*z.val)) := by
    dsimp [F,packedClause,finProdFinEquiv]
    ring
  change F%n=a.val ∧ F/n%n=b.val ∧ F/(n*n)%n=c.val ∧ (n*n*n≤F ↔ z.val=1)
  have E₀ : F%n=a.val := by rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt]
  have E₁ : F/n=b.val+n*(c.val+n*z.val) := by
    rw [e,Nat.add_mul_div_left _ _ (NeZero.pos n),Nat.div_eq_of_lt a.isLt,zero_add]
  have E₂ : F/(n*n)=c.val+n*z.val := by
    rw [←Nat.div_div_eq_div_mul,E₁,Nat.add_mul_div_left _ _ (NeZero.pos n),Nat.div_eq_of_lt b.isLt,zero_add]
  have E₃ : F/(n*n*n)=z.val := by
    rw [←Nat.div_div_eq_div_mul,E₂,Nat.add_mul_div_left _ _ (NeZero.pos n),Nat.div_eq_of_lt c.isLt,zero_add]
  refine ⟨E₀,?_,?_,?_⟩
  · rw [E₁,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b.isLt]
  · rw [E₂,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt c.isLt]
  · have hN := NeZero.pos n
    have hh : 0 < n*n*n := by positivity
    have hz := z.isLt
    have heq : 1 ≤ F/(n*n*n) ↔ 1*(n*n*n) ≤ F := Nat.le_div_iff_mul_le hh
    rw [one_mul,E₃] at heq
    exact heq.symm.trans (by omega)

lemma represent_clause {n : ℕ} [NeZero n] (T : Finset (Fin n)) (h : T.card=3) (b : BitField) :
    ∃ e : Index n,permitted e ∧ support3 e=T ∧ beta e=b := by
  let v := T.orderEmbOfFin h
  let z : Fin 2 := if b=0 then 0 else 1
  let e := packedClause (v 0) (v 1) (v 2) z
  obtain ⟨h0,h1,h2,hβ⟩ := packed_digits (v 0) (v 1) (v 2) z
  change digit0 e=(v 0).val at h0
  change digit1 e=(v 1).val at h1
  change digit2 e=(v 2).val at h2
  refine ⟨e,?_,?_,?_⟩
  · unfold permitted
    rw [h0,h1,h2]
    exact ⟨v.strictMono (by decide),v.strictMono (by decide)⟩
  · have hS (i : Fin n) : i∈T ↔ ∃ j : Fin 3,v j=i := by
      rw [←Set.mem_range,Finset.range_orderEmbOfFin]
      rfl
    ext i
    simp only [support3,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,h0,h1,h2]
    change i.val=(v 0).val ∨ i.val=(v 1).val ∨ i.val=(v 2).val ↔ i∈T
    rw [hS]
    constructor
    · rintro (h|h|h)
      · exact ⟨0,Fin.ext h.symm⟩
      · exact ⟨1,Fin.ext h.symm⟩
      · exact ⟨2,Fin.ext h.symm⟩
    · rintro ⟨j,rfl⟩
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · change (if n*n*n ≤ e.val then (1:BitField) else 0)=b
    change (n*n*n ≤ e.val ↔ z.val=1) at hβ
    by_cases hb : b=0
    · have hn : ¬n*n*n ≤ e.val := by
        intro h
        have hh := hβ.mp h
        simp [z,hb] at hh
      rw [if_neg hn,hb]
    · have hn : n*n*n ≤ e.val := hβ.mpr (by simp [z,hb])
      rw [if_pos hn,(ztwo_cases b).resolve_left hb]

def coordinate (n : ℕ) (i : Fin n) : V n := Pi.single i 1

lemma expand_dual (n : ℕ) (f : Module.Dual BitField (V n)) (x : V n) :
    f x=dot n x (fun i => f (coordinate n i)) := by
  have he : (∑ i : Fin n,x i • coordinate n i)=x := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [coordinate]
    · intro i _ h
      simp [coordinate,Pi.single_eq_of_ne h.symm,h.symm]
    · simp
  conv_lhs => rw [←he]
  change f (∑ i,x i • coordinate n i) = ∑ i,x i*f (coordinate n i)
  simp only [map_sum,map_smul,smul_eq_mul]

lemma annihilates_rows {n : ℕ} {S : Set (V n)} (f : Module.Dual BitField (V n))
    (h : ∀ x∈S,f x=0) : ∀ x∈Submodule.span BitField S,f x=0 := by
  have he : Submodule.span BitField S ≤ LinearMap.ker f := Submodule.span_le.mpr h
  exact fun x hx => he hx

lemma rank_spec {n : ℕ} [NeZero n] (x : Index n → Bool) :
    n ≤ Module.finrank BitField (rowSpan x) ↔
      ¬ ∃ y : V n,y≠0 ∧ ∀ e∈selectedClauses x,evalClause (support3 e) y=0 := by
  constructor
  · intro h
    have htop : rowSpan x=⊤ := Submodule.eq_top_of_finrank_eq
      (le_antisymm (by simpa using (rowSpan x).finrank_le) h |>.trans (by simp))
    rintro ⟨y,hy,hs⟩
    let f : Module.Dual BitField (V n) := (dot n).flip y
    have hf : ∀ v∈rowSpan x,f v=0 := by
      apply annihilates_rows
      rintro v ⟨e,he,rfl⟩
      change dot n (row3 e) y=0
      exact (dot_clause e y).trans (hs e he)
    apply hy
    funext i
    have h₁ := hf (coordinate n i) (by rw [htop]; trivial)
    change dot n (coordinate n i) y=0 at h₁
    rw [dot_flip,coordinate,dot_point,mul_one] at h₁
    exact h₁
  · intro h
    by_contra! hR
    have hlt : rowSpan x < ⊤ := by
      apply lt_top_iff_ne_top.mpr
      intro he
      rw [he,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hR
      exact (lt_irrefl _) hR
    obtain ⟨f,hf,hspan⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
    let y : V n := fun i => f (coordinate n i)
    apply h
    refine ⟨y,?_,?_⟩
    · intro hZ
      apply hf
      apply LinearMap.ext
      intro v
      rw [expand_dual,show (fun i => f (coordinate n i))=0 from hZ]
      simp
    · intro e he
      have hz : f (row3 e) = 0 := by
        have hp : f (row3 e) ∈ (rowSpan x).map f :=
          Submodule.mem_map.mpr ⟨row3 e,Submodule.subset_span ⟨e,he,rfl⟩,rfl⟩
        rwa [hspan,Submodule.mem_bot] at hp
      rw [expand_dual,dot_clause] at hz
      exact hz

lemma dot_aug {n : ℕ} [NeZero n] (e : Index n) (z : V (n+1)) :
    dot (n+1) (rowPlus e) z =
      evalClause (support3 e) (fun i => z i.castSucc) + beta e*z (Fin.last n) := by
  change (∑ i, rowPlus e i*z i)=_
  rw [Fin.sum_univ_castSucc]
  have h : (∑ i : Fin n,rowPlus e i.castSucc*z i.castSucc)=
      dot n (row3 e) (fun i => z i.castSucc) := by
    apply sum_congr rfl
    intro i _
    have hi : i.val≠n := i.isLt.ne
    simp only [rowPlus,Fin.val_castSucc,if_neg hi,row3]
  rw [h,dot_clause]
  simp [rowPlus]

lemma eq_zero_sum (a b : BitField) : a+b=0 ↔ a=b := by
  rcases ztwo_cases a with h|h <;> rcases ztwo_cases b with h'|h' <;>
    simp [h,h',show (1:BitField)+1=0 from ZMod.natCast_self 2]

lemma target_at (n : ℕ) : target n=coordinate (n+1) (Fin.last n) := by
  funext i
  by_cases hi : i=Fin.last n
  · subst i; simp [target,coordinate]
  · have h' : ¬i.val=n := fun h => hi (Fin.ext h)
    simp only [target,if_neg h',coordinate,Pi.single_eq_of_ne hi]

lemma infeasible_spec {n : ℕ} [NeZero n] (x : Index n→Bool) :
    target n ∈ rowSpanPlus x ↔
      ¬ ∃ y : V n,∀ e∈selectedClauses x,evalClause (support3 e) y=beta e := by
  constructor
  · intro ht
    rintro ⟨y,hy⟩
    let z : V (n+1) := Fin.snoc y 1
    let f := (dot (n+1)).flip z
    have heq : f (target n)=1 := by
      change dot (n+1) (target n) z=1
      rw [target_at,dot_flip,coordinate,dot_point,mul_one]
      exact Fin.snoc_last _ _
    have hz : f (target n)=0 := annihilates_rows f (by
      rintro a ⟨e,he,rfl⟩
      change dot (n+1) (rowPlus e) z=0
      rw [dot_aug]
      simp only [z,Fin.snoc_castSucc,Fin.snoc_last,mul_one,eq_zero_sum]
      exact hy e he) _ ht
    exact one_ne_zero (heq.symm.trans hz)
  · intro h
    by_contra ht
    obtain ⟨f,hf,hspan⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
    let z : V (n+1) := fun i => f (coordinate (n+1) i)
    have hl : z (Fin.last n)=1 := by
      change f (coordinate (n+1) (Fin.last n))=1
      rw [←target_at]
      exact (ztwo_cases _).resolve_left hf
    apply h
    refine ⟨fun i => z i.castSucc,fun e he => ?_⟩
    have hz : f (rowPlus e)=0 := by
      have hp : f (rowPlus e) ∈ (rowSpanPlus x).map f :=
        Submodule.mem_map.mpr ⟨rowPlus e,Submodule.subset_span ⟨e,he,rfl⟩,rfl⟩
      rwa [hspan,Submodule.mem_bot] at hp
    have heq := expand_dual (n+1) f (rowPlus e)
    change f (rowPlus e)=dot (n+1) (rowPlus e) z at heq
    rw [heq,dot_aug,hl,mul_one,eq_zero_sum] at hz
    exact hz

abbrev Role (m d : ℕ) := Fin 4 ⊕ (Fin d ⊕ (Fin m × Fin (d+1)))
abbrev Placement (m d n : ℕ) := Role m d ↪ Fin n

def anchor {m d n : ℕ} (e : Placement m d n) (a : Fin 4) : Fin n := e (Sum.inl a)
def primary {m d n : ℕ} (e : Placement m d n) (a : Fin d) : Fin n := e (Sum.inr (Sum.inl a))
def accumulator {m d n : ℕ} (e : Placement m d n) (i : Fin m) (j : Fin (d+1)) : Fin n :=
  e (Sum.inr (Sum.inr (i,j)))

def roots {m d n : ℕ} (e : Placement m d n) : Finset (Fin n) :=
  univ.map ⟨anchor e,fun a b h => Sum.inl.inj (e.injective h)⟩

lemma anchor_mem {m d n : ℕ} (e : Placement m d n) (i : Fin 4) : anchor e i∈roots e :=
  mem_map.mpr ⟨i,mem_univ _,rfl⟩

lemma roots_card {m d n : ℕ} (e : Placement m d n) : (roots e).card=4 := by
  simp [roots]

def pin {m d n : ℕ} (e : Placement m d n) (a : Fin n) : Finset (Fin n) :=
  {anchor e 0,anchor e 1,a}

def terminal {m d n : ℕ} (e : Placement m d n) (i : Fin m) : Finset (Fin n) :=
  pin e (accumulator e i (Fin.last d))

def pivot {m d n : ℕ} (e : Placement m d n) (A : Codes m d) (i : Fin m) (j : Fin d) : Fin n :=
  if A i j=1 then primary e j else anchor e 0

def transition {m d n : ℕ} (e : Placement m d n) (A : Codes m d) (i : Fin m)
    (j : Fin d) : Finset (Fin n) :=
  {pivot e A i j,accumulator e i j.castSucc,accumulator e i j.succ}

def fixedClause {m d n : ℕ} (e : Placement m d n) (A : Codes m d) (T : Finset (Fin n)) : Prop :=
  (∃ i,T=(roots e).erase (anchor e i)) ∨
  (∃ i,T=pin e (accumulator e i 0)) ∨
  (∃ i j,T=transition e A i j) ∨
  (∃ v,v∉Set.range e ∧ T=pin e v)

lemma card_triple {a b c : Fin n} (h₀ : a≠b) (h₁ : a≠c) (h₂ : b≠c) :
    ({a,b,c}:Finset (Fin n)).card=3 := by
  rw [card_insert_of_notMem (by simp [h₀,h₁]),card_insert_of_notMem (by simp [h₂]),
    card_singleton]

lemma eval_triple {n : ℕ} {a b c : Fin n} (h₀ : a≠b) (h₁ : a≠c) (h₂ : b≠c) (y : V n) :
    evalClause {a,b,c} y=y a+y b+y c := by
  unfold evalClause
  rw [sum_insert (by simp [h₀,h₁]),sum_insert (by simp [h₂]),sum_singleton,add_assoc]

lemma anchor_ne {m d n : ℕ} (e : Placement m d n) : anchor e 0≠anchor e 1 :=
  fun h => (by decide : (0:Fin 4)≠1) (Sum.inl.inj (e.injective h))

lemma anchor_acc {m d n : ℕ} (e : Placement m d n) (a : Fin 4) (i : Fin m) (j : Fin (d+1)) :
    anchor e a≠accumulator e i j := by
  intro h
  exact Sum.inl_ne_inr (e.injective h)

lemma pivot_acc {m d n : ℕ} (e : Placement m d n) (A : Codes m d) (i : Fin m)
    (j : Fin d) (k : Fin (d+1)) : pivot e A i j≠accumulator e i k := by
  unfold pivot
  split
  · intro h
    exact Sum.inl_ne_inr (Sum.inr.inj (e.injective h))
  · exact anchor_acc e _ _ _

lemma consecutive_ne {m d n : ℕ} (e : Placement m d n) (i : Fin m) (j : Fin d) :
    accumulator e i j.castSucc≠accumulator e i j.succ := by
  intro h
  have eq : j.castSucc=j.succ := congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj (e.injective h)))
  have hh := congrArg Fin.val eq
  simp at hh

lemma fixed_card {m d n : ℕ} (e : Placement m d n) (A : Codes m d) (T : Finset (Fin n))
    (h : fixedClause e A T) : T.card=3 := by
  rcases h with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,j,rfl⟩|⟨u,hu,rfl⟩
  · rw [card_erase_of_mem (anchor_mem _ _),roots_card]
  · exact card_triple (anchor_ne e) (anchor_acc e _ _ _) (anchor_acc e _ _ _)
  · exact card_triple (pivot_acc e A _ _ _) (pivot_acc e A _ _ _) (consecutive_ne e _ _)
  · apply card_triple (anchor_ne e)
    · exact fun h => hu ⟨_,h⟩
    · exact fun h => hu ⟨_,h⟩

lemma terminal_card {m d n : ℕ} (e : Placement m d n) (i : Fin m) : (terminal e i).card=3 :=
  card_triple (anchor_ne e) (anchor_acc e _ _ _) (anchor_acc e _ _ _)

lemma terminal_inj {m d n : ℕ} (e : Placement m d n) : Function.Injective (terminal e) := by
  intro i j h
  have he : accumulator e i (Fin.last d)∈terminal e j := h ▸ (by simp [terminal,pin])
  simp only [terminal,pin,mem_insert,mem_singleton] at he
  obtain hi|hi|hi := he
  · exact (anchor_acc e _ _ _ hi.symm).elim
  · exact (anchor_acc e _ _ _ hi.symm).elim
  · exact congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj (e.injective hi)))

def produce {m d n : ℕ} [NeZero n] (e : Placement m d n)
    (A : Codes m d) (b : BitField) (X : Input m) : Index n→Bool :=
  fun k => decide (permitted k ∧ ((beta k=0 ∧ fixedClause e A (support3 k)) ∨
    (beta k=b ∧ ∃ i∈X,support3 k=terminal e i)))

def rolesOn {m d n : ℕ} [NeZero n] (e : Placement m d n)
    (A : Codes m d) (b : BitField) {a : ℕ} (fs : Fin m → Family a) (k : Index n) : Family a :=
  if permitted k then
    if beta k=0 ∧ fixedClause e A (support3 k) then {∅}
    else if h : beta k=b ∧ ∃ i,support3 k=terminal e i then fs (Classical.choose h.2)
    else ∅
  else ∅

lemma roles_family_spec {m d n a : ℕ} [NeZero n] (e : Placement m d n) (A : Codes m d)
    (b : BitField) (fs : Fin m → Family a) (X : Input a) (k : Index n) :
    gateBit (rolesOn e A b fs k) X=
      produce e A b (univ.filter (fun i => cover (fs i) X)) k := by
  apply Bool.eq_iff_iff.mpr
  simp only [gateBit,decide_eq_true_eq]
  unfold produce
  rw [decide_eq_true_eq]
  by_cases hk : permitted k
  · rw [rolesOn,if_pos hk]
    by_cases hB : beta k=0 ∧ fixedClause e A (support3 k)
    · rw [if_pos hB]
      refine ⟨fun _ => ⟨hk,Or.inl hB⟩,fun _ => ?_⟩
      exact ⟨∅,mem_singleton_self _,empty_subset _⟩
    · rw [if_neg hB]
      have hp : (permitted k ∧ ((beta k=0 ∧ fixedClause e A (support3 k)) ∨
          (beta k=b ∧ ∃ i∈univ.filter (fun i => cover (fs i) X),support3 k=terminal e i))) ↔
          (beta k=b ∧ ∃ i,cover (fs i) X ∧ support3 k=terminal e i) := by
        simp only [hk,hB,true_and,false_or,mem_filter,mem_univ]
      rw [hp]
      by_cases hF : beta k=b ∧ ∃ i,support3 k=terminal e i
      · rw [dif_pos hF]
        constructor
        · intro h
          exact ⟨hF.1,Classical.choose hF.2,h,Classical.choose_spec hF.2⟩
        · rintro ⟨_,i,hi,he⟩
          have e' := terminal_inj e ((Classical.choose_spec hF.2).symm.trans he)
          rwa [e']
      · rw [dif_neg hF]
        refine ⟨?_,fun ⟨hb,i,_,he⟩ => (hF ⟨hb,i,he⟩).elim⟩
        rintro ⟨S,hS,_⟩
        exact (notMem_empty S hS).elim
  · rw [rolesOn,if_neg hk]
    simp [hk,cover]

lemma roles_small {m d n a : ℕ} [NeZero n] (e : Placement m d n) (A : Codes m d)
    (b : BitField) (fs : Fin m → Family a) (hF : ∀ i,(fs i).card ≤ 1 ∧ small 1 (fs i))
    (k : Index n) : (rolesOn e A b fs k).card ≤ 1 ∧ small 1 (rolesOn e A b fs k) := by
  unfold rolesOn
  split
  · split
    · simp [small]
    · split
      · exact hF _
      · simp [small]
  · simp [small]

lemma families_read {n a : ℕ} (f : Fin n → Family a)
    (hf : ∀ i,(f i).card ≤ 1 ∧ small 1 (f i)) :
    ∀ i,((List.ofFn f).getD i ∅).card ≤ 1 ∧ small 1 ((List.ofFn f).getD i ∅) := by
  intro i
  by_cases hi : i < n
  · have hL : i < (List.ofFn f).length := by simpa
    rw [List.getD_eq_getElem _ _ hL,List.getElem_ofFn]
    exact hf _
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi)]
    simp [small]

def localVec {m d n : ℕ} (e : Placement m d n) (z : V n) : V d := fun j => z (primary e j)

def accumSum {d : ℕ} (a z : V d) (k : ℕ) : BitField :=
  ∑ j∈(univ : Finset (Fin d)).filter (fun j => j.val < k),a j*z j

lemma accum_zero {d : ℕ} (a z : V d) : accumSum a z 0=0 := by simp [accumSum]

lemma accum_last {d : ℕ} (a z : V d) : accumSum a z d=dot d a z := by
  change accumSum a z d=∑ i,a i*z i
  have h : (univ : Finset (Fin d)).filter (fun i => i.val < d)=univ :=
    filter_true_of_mem (fun i _ => i.isLt)
  simp [accumSum,h]

lemma accum_step {d : ℕ} (a z : V d) (j : Fin d) :
    accumSum a z (j.val+1)=a j*z j+accumSum a z j.val := by
  have h : (univ : Finset (Fin d)).filter (fun i => i.val < j.val+1)=
      insert j ((univ : Finset (Fin d)).filter (fun i => i.val < j.val)) := by
    ext i
    simp [Fin.ext_iff]
    omega
  unfold accumSum
  rw [h,sum_insert (by simp)]

lemma anchor_zero {m d n : ℕ} (e : Placement m d n) (z : V n)
    (h : ∀ i,evalClause ((roots e).erase (anchor e i)) z=0) : ∀ i,z (anchor e i)=0 := by
  have hi (i : Fin 4) : z (anchor e i)=evalClause (roots e) z := by
    unfold evalClause at *
    rw [←Finset.sum_erase_add _ _ (anchor_mem e i),h i,zero_add]
  have hz : evalClause (roots e) z=0 := by
    have hu : ∀ a∈roots e,z a=evalClause (roots e) z := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := mem_map.mp ha
      exact hi i
    calc
      _ = ∑ a∈roots e,evalClause (roots e) z := sum_congr rfl hu
      _ = _ := by simp [roots_card,nsmul_eq_mul,show (4:BitField)=0 by rfl]
  exact fun i => (hi i).trans hz

lemma sum_pin {m d n : ℕ} (e : Placement m d n) (z : V n)
    (h : ∀ i,z (anchor e i)=0) (v : Fin n) (h₀ : anchor e 0≠v) (h₁ : anchor e 1≠v) :
    evalClause (pin e v) z=z v := by
  rw [pin,eval_triple (anchor_ne e) h₀ h₁,h _,h _]
  simp

lemma sum_transition {m d n : ℕ} (e : Placement m d n) (A : Codes m d) (z : V n)
    (h : ∀ i,z (anchor e i)=0) (i : Fin m) (j : Fin d) :
    evalClause (transition e A i j) z =
      A i j*(localVec e z) j+z (accumulator e i j.castSucc)+z (accumulator e i j.succ) := by
  rw [transition,eval_triple (pivot_acc e A _ _ _) (pivot_acc e A _ _ _) (consecutive_ne e _ _)]
  rcases ztwo_cases (A i j) with he|he <;> simp [pivot,localVec,he,h]

lemma sum_transition_spec {m d n : ℕ} (e : Placement m d n) (A : Codes m d) (z : V n)
    (h : ∀ i,z (anchor e i)=0) (i : Fin m) (j : Fin d) :
    evalClause (transition e A i j) z=0 ↔
      z (accumulator e i j.succ)=A i j*(localVec e z) j+z (accumulator e i j.castSucc) := by
  rw [sum_transition e A z h,eq_zero_sum,eq_comm]

def Satisfies {m d n : ℕ} (e : Placement m d n) (A : Codes m d)
    (b : BitField) (X : Input m) (z : V n) : Prop :=
  (∀ T,fixedClause e A T → evalClause T z=0) ∧
    ∀ i∈X,evalClause (terminal e i) z=b

lemma produced_spec {m d n : ℕ} [NeZero n] (e : Placement m d n) (A : Codes m d)
    (b : BitField) (X : Input m) (z : V n) :
    (∀ k∈selectedClauses (produce e A b X),evalClause (support3 k) z=beta k) ↔ Satisfies e A b X z := by
  constructor
  · intro h
    constructor
    · intro T hT
      obtain ⟨k,hk,hL,hB⟩ := represent_clause T (fixed_card e A T hT) 0
      have ho := h k ⟨decide_eq_true ⟨hk,Or.inl ⟨hB,hL.symm ▸ hT⟩⟩,hk⟩
      rwa [hL,hB] at ho
    · intro i hi
      obtain ⟨k,hk,hL,hB⟩ := represent_clause (terminal e i) (terminal_card e i) b
      have ho := h k ⟨decide_eq_true ⟨hk,Or.inr ⟨hB,i,hi,hL⟩⟩,hk⟩
      rwa [hL,hB] at ho
  · rintro ⟨hs,ht⟩ k ⟨hk,_⟩
    rcases (of_decide_eq_true hk).2 with ⟨he,hT⟩|⟨he,i,hi,hT⟩
    · rw [he]
      exact hs _ hT
    · rw [he,hT]
      exact ht i hi

lemma homogeneous {m d n : ℕ} (e : Placement m d n) (A : Codes m d)
    (b : BitField) (X : Input m) (z : V n) (h : Satisfies e A b X z) :
    (∀ i∈X,dot d (A i) (localVec e z)=b) ∧ (z≠0 → localVec e z≠0) := by
  have hz := anchor_zero e z (fun i => h.1 _ (Or.inl ⟨i,rfl⟩))
  have H (i : Fin m) (j : Fin (d+1)) :
      z (accumulator e i j)=accumSum (A i) (localVec e z) j.val := by
    induction j using Fin.induction with
    | zero =>
      have he := h.1 (pin e (accumulator e i 0)) (Or.inr (Or.inl ⟨i,rfl⟩))
      rw [sum_pin e z hz _ (anchor_acc e _ _ _) (anchor_acc e _ _ _)] at he
      exact he.trans (accum_zero _ _).symm
    | succ j ih =>
      have he := h.1 (transition e A i j) (Or.inr (Or.inr (Or.inl ⟨i,j,rfl⟩)))
      rw [sum_transition_spec e A z hz] at he
      rw [he,ih]
      exact (accum_step _ _ j).symm
  refine ⟨?_,?_⟩
  · intro i hi
    have he := h.2 i hi
    rw [terminal,sum_pin e z hz _ (anchor_acc e _ _ _) (anchor_acc e _ _ _),H,Fin.val_last] at he
    rwa [accum_last] at he
  · contrapose!
    intro hy
    funext j
    by_cases hj : j∈Set.range e
    · obtain ⟨a,rfl⟩ := hj
      rcases a with a|a
      · exact hz a
      · rcases a with a|⟨i,j⟩
        · exact congrFun hy a
        · have hh := H i j
          rw [hy] at hh
          simpa only [accumulator,accumSum,Pi.zero_apply,mul_zero,sum_const_zero] using hh
    · have hh := h.1 (pin e j) (Or.inr (Or.inr (Or.inr ⟨j,hj,rfl⟩)))
      rwa [sum_pin e z hz _ (fun he => hj ⟨_,he⟩) (fun he => hj ⟨_,he⟩)] at hh

def extendedVec {m d n : ℕ} (e : Placement m d n) (A : Codes m d) (y : V d) : V n :=
  Function.extend e (fun a => match a with
    | .inl _ => 0
    | .inr (.inl j) => y j
    | .inr (.inr (i,j)) => accumSum (A i) y j.val) 0

lemma extended_local {m d n : ℕ} (e : Placement m d n) (A : Codes m d) (y : V d) :
    localVec e (extendedVec e A y)=y := by
  funext j
  unfold localVec primary extendedVec
  rw [e.injective.extend_apply]

lemma extended_satisfies {m d n : ℕ} (e : Placement m d n) (A : Codes m d) (b : BitField)
    (X : Input m) (y : V d) (hy : ∀ i∈X,dot d (A i) y=b) :
    Satisfies e A b X (extendedVec e A y) := by
  let z := extendedVec e A y
  have hZ (i : Fin 4) : z (anchor e i)=0 := by
    unfold z extendedVec anchor
    rw [e.injective.extend_apply]
  have hA (i : Fin m) (j : Fin (d+1)) : z (accumulator e i j)=accumSum (A i) y j.val := by
    unfold z extendedVec accumulator
    rw [e.injective.extend_apply]
  have hy' : localVec e z=y := extended_local _ _ _
  constructor
  · rintro _ (⟨i,rfl⟩|⟨i,rfl⟩|⟨i,j,rfl⟩|⟨v,hv,rfl⟩)
    · unfold evalClause
      apply sum_eq_zero
      intro v hv
      obtain ⟨j,_,rfl⟩ := mem_map.mp (mem_erase.mp hv).2
      exact hZ j
    · rw [sum_pin e z hZ _ (anchor_acc e _ _ _) (anchor_acc e _ _ _),hA]
      exact accum_zero _ _
    · rw [sum_transition_spec e A z hZ,hy',hA,hA]
      exact accum_step _ _ _
    · rw [sum_pin e z hZ _ (fun he => hv ⟨_,he⟩) (fun he => hv ⟨_,he⟩)]
      unfold z extendedVec
      rw [Function.extend_apply' _ _ _ hv]
      rfl
  · intro i hi
    rw [terminal,sum_pin e z hZ _ (anchor_acc e _ _ _) (anchor_acc e _ _ _),hA,Fin.val_last,accum_last]
    exact hy i hi

lemma encoded_rank {m d n : ℕ} [NeZero n] (e : Placement m d n) (A : Codes m d) (X : Input m) :
    n ≤ Module.finrank BitField (rowSpan (produce e A 0 X)) ↔ ¬HasVector A 0 X := by
  rw [rank_spec]
  have hzero (k : Index n) (hk : k∈selectedClauses (produce e A 0 X)) : beta k=0 := by
    have hh := (of_decide_eq_true hk.1).2
    exact hh.elim And.left And.left
  apply not_congr
  constructor
  · rintro ⟨z,hz,h⟩
    have hs := (produced_spec e A 0 X z).mp (fun k hk => (h k hk).trans (hzero k hk).symm)
    exact ⟨localVec e z,fun _ => (homogeneous e A 0 X z hs).2 hz,(homogeneous e A 0 X z hs).1⟩
  · rintro ⟨y,hy,h⟩
    refine ⟨extendedVec e A y,?_,?_⟩
    · intro hz
      apply hy rfl
      rw [←extended_local e A y,hz]
      rfl
    · intro k hk
      exact ((produced_spec _ _ _ _ _).mpr (extended_satisfies _ _ _ _ _ h) k hk).trans (hzero k hk)

lemma encoded_conflict {m d n : ℕ} [NeZero n] (e : Placement m d n) (A : Codes m d) (X : Input m) :
    target n∈rowSpanPlus (produce e A 1 X) ↔ ¬HasVector A 1 X := by
  rw [infeasible_spec]
  simp_rw [produced_spec]
  apply not_congr
  constructor
  · rintro ⟨z,h⟩
    exact ⟨localVec e z,fun h => (one_ne_zero h).elim,(homogeneous e A 1 X z h).1⟩
  · rintro ⟨y,_,h⟩
    exact ⟨extendedVec e A y,extended_satisfies e A 1 X y h⟩

lemma scale_everywhere (q₀ : ℕ) (C : ℕ) :
    ∃ n₀ : ℕ,∀ n : ℕ,n₀ ≤ n → ∃ q : ℕ,q₀ ≤ q ∧ 4 ≤ q ∧ q^13 ≤ n ∧ n^C ≤ q^(26*C) := by
  refine ⟨(max 4 q₀)^13,?_⟩
  intro n hn
  have hex : ∃ q : ℕ,n < (q+1)^13 := by
    refine ⟨n,(Nat.lt_succ_self n).trans_le ?_⟩
    calc n+1 = (n+1)^1 := (pow_one _).symm
         _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  let q := Nat.find hex
  have hNext : n < (q+1)^13 := Nat.find_spec hex
  have hB : max 4 q₀ ≤ q := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_left (Nat.succ_le_of_lt h) 13).trans hn)) hNext
  have hQ : q^13 ≤ n := by
    by_contra! hp
    have hq : 0 < q := (by decide : 0 < 4).trans_le ((le_max_left 4 q₀).trans hB)
    have hM : q-1 < Nat.find hex := by change q-1 < q; omega
    have he : n < (q-1+1)^13 := by rwa [show q-1+1=q by omega]
    exact Nat.find_min hex hM he
  have ht : 4 ≤ q := (le_max_left _ _).trans hB
  have hN : n ≤ q^26 := by
    have hpow := Nat.pow_le_pow_left (show q+1 ≤ q^2 by nlinarith) 13
    rw [←pow_mul] at hpow
    exact hNext.le.trans hpow
  refine ⟨q,(le_max_right _ _).trans hB,ht,hQ,?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left hN _

def placement_exists (m d n : ℕ) (h : 4+d+m*(d+1) ≤ n) :
    Placement m d n := by
  have hc : Fintype.card (Role m d)=4+d+m*(d+1) := by simp [Nat.add_assoc]
  exact (Fintype.equivFin (Role m d)).toEmbedding.trans (Fin.castLEEmb (hc ▸ h))

lemma fits_two (q : ℕ) (hq : 4 ≤ q) :
    4+(dim q+dim q)+(mass q+mass q)*((dim q+dim q)+1) ≤ q^13 := by
  have h₁ : 1 ≤ q^11 := Nat.one_le_pow _ _ (by omega)
  have h₂ : q^3 ≤ q^11 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₃ : q^8 ≤ q^11 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₄ : 12 ≤ q^2 := (by decide : 12 ≤ 4^2).trans (Nat.pow_le_pow_left hq _)
  calc
    _ = 4+2*q^3+4*q^11+2*q^8 := by unfold dim mass; ring
    _ ≤ 12*q^11 := by omega
    _ ≤ q^2*q^11 := Nat.mul_le_mul_right _ h₄
    _ = _ := by rw [←pow_add]

lemma fits_one (q : ℕ) (hq : 4 ≤ q) : 4+dim q+mass q*(dim q+1) ≤ q^13 := by
  have he : mass q*(dim q+1) ≤ (mass q+mass q)*(dim q+dim q+1) :=
    Nat.mul_le_mul (by omega) (by omega)
  exact (by omega : 4+dim q+mass q*(dim q+1) ≤
    4+(dim q+dim q)+(mass q+mass q)*(dim q+dim q+1)).trans (fits_two q hq)

def oneBit {m : ℕ} (i : Fin m) : Family m := {{i}}
def fixedBit (m : ℕ) (b : Prop) : Family m := if b then {∅} else ∅

lemma oneBit_small {m : ℕ} (i : Fin m) : (oneBit i).card ≤ 1 ∧ small 1 (oneBit i) := by
  simp [oneBit,small]

lemma fixedBit_small {m : ℕ} (b : Prop) : (fixedBit m b).card ≤ 1 ∧ small 1 (fixedBit m b) := by
  by_cases hb : b <;> simp [fixedBit,hb,small]

lemma gate_oneBit {m : ℕ} (i : Fin m) (X : Input m) : cover (oneBit i) X ↔ i∈X := by
  simp [oneBit,cover]

lemma gate_fixedBit {m : ℕ} (p : Prop) (X : Input m) : cover (fixedBit m p) X ↔ p := by
  by_cases h : p <;> simp [fixedBit,h,cover]

lemma init_role {m d n a : ℕ} [NeZero n] (e : Placement m d n) (A : Codes m d)
    (b : BitField) (fs : Fin m → Family a) (X : Input a) :
    initial (List.ofFn (rolesOn e A b fs)) X =
      List.ofFn (produce e A b (univ.filter (fun i => cover (fs i) X))) := by
  rw [initial,List.map_ofFn]
  congr 1
  funext i
  exact roles_family_spec e A b fs X i

lemma circuit_mono_gate {C : Circuit} (h : Monotone2 C) : ∀ g∈C.gates,monoGate g := by
  intro g hg
  obtain ⟨ho,hf⟩ := h g hg
  refine ⟨?_,hf⟩
  simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ho

theorem rank_lower (C : ℕ) :
    ∃ n₀ : ℕ,∀ n : ℕ,n₀ ≤ n → ¬∃ M : Circuit,Monotone2 M ∧ M.size ≤ n^C ∧
      ∀ x : Index n→Bool,M.eval (List.ofFn x)=true ↔ n ≤ Module.finrank BitField (rowSpan x) := by
  obtain ⟨q₀,hq₀⟩ := hard_instance (26*C) 0
  obtain ⟨n₀,hn₀⟩ := scale_everywhere q₀ C
  refine ⟨n₀,?_⟩
  intro n hn
  obtain ⟨q,hq,hq₄,hqn,hNC⟩ := hn₀ n hn
  haveI : NeZero n := ⟨(show 0 < q^13 by positivity).trans_le hqn |>.ne'⟩
  obtain ⟨A,hA⟩ := hq₀ q hq
  let e : Placement (mass q) (dim q) n := placement_exists _ _ _ ((fits_one q hq₄).trans hqn)
  rintro ⟨M,hM,hs,hE⟩
  let fs := List.ofFn (rolesOn e A 0 oneBit)
  apply hA M.gates fs M.output (circuit_mono_gate hM) (hs.trans hNC)
  · exact families_read _ (roles_small e A 0 oneBit oneBit_small)
  · intro X
    have hF : univ.filter (fun i => cover (oneBit i) X)=X := by ext i; simp [gate_oneBit]
    change M.eval (initial fs X)=true ↔ _
    rw [init_role,hF]
    exact (hE _).trans (encoded_rank e A X)

end

end PEqualNP.Outside.L_clb_570_aux

theorem PEqualNP.Outside.L_clb_570 :
    ∀ C : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ j : ℕ,
  ¬ ∃ M0 M1 : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M0 ∧ PEqualNP.MetaComplexity.Monotone2 M1 ∧
    M0.size ≤ n ^ C ∧ M1.size ≤ n ^ C ∧
    ∀ x : Fin (2 * (n * n * n)) → Bool,
      (M0.eval (List.ofFn x) = true ↔
        j ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image
          (fun e : Fin (2 * (n * n * n)) => fun y : Fin n =>
            if (y : ℕ) = (e : ℕ) % n ∨ (y : ℕ) = (e : ℕ) / n % n ∨ (y : ℕ) = (e : ℕ) / (n * n) % n
            then (1 : ZMod 2) else 0)
          {e : Fin (2 * (n * n * n)) | x e = true ∧ (e : ℕ) % n < (e : ℕ) / n % n ∧
            (e : ℕ) / n % n < (e : ℕ) / (n * n) % n}))) ∧
      (M1.eval (List.ofFn x) = true ↔
        j ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image
          (fun e : Fin (2 * (n * n * n)) => fun y : Fin (n + 1) =>
            if (y : ℕ) = n then (if n * n * n ≤ (e : ℕ) then (1 : ZMod 2) else 0)
            else if (y : ℕ) = (e : ℕ) % n ∨ (y : ℕ) = (e : ℕ) / n % n ∨ (y : ℕ) = (e : ℕ) / (n * n) % n
            then (1 : ZMod 2) else 0)
          {e : Fin (2 * (n * n * n)) | x e = true ∧ (e : ℕ) % n < (e : ℕ) / n % n ∧
            (e : ℕ) / n % n < (e : ℕ) / (n * n) % n}))) := by
  intro C
  obtain ⟨n₀,h⟩ := PEqualNP.Outside.L_clb_570_aux.rank_lower C
  refine ⟨n₀,fun n hn => ⟨n,?_⟩⟩
  rintro ⟨M0,M1,h0,h1,hS0,hS1,hM⟩
  exact h n hn ⟨M0,h0,hS0,fun x => (hM x).1⟩
