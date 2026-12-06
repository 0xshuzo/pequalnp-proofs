import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1790_aux

open scoped Classical

abbrev Mask (p : Nat) := Finset (Fin p)
abbrev Table (p : Nat) := Mask p → Nat
abbrev Probe (p : Nat) := Mask p × Mask p

noncomputable def supp {α R : Type} [Fintype α] [Zero R] (f : α→R) : Finset α := by
  classical exact Finset.univ.filter (fun X => f X≠0)

theorem mem_supp {α R : Type} [Fintype α] [Zero R] (f : α→R) (X : α) :
    X∈supp f ↔ f X≠0 := by simp [supp]

def Ideal {p : Nat} (P : Fin p → Fin p → Prop) (X : Mask p) :=
  ∀ j∈X, ∀ i, P i j → i∈X

def Sparse {p : Nat} (P : Fin p → Fin p → Prop) (s : Nat) (f : Table p) :=
  (supp f).card ≤ s ∧ ∀ X, f X≠0 → Ideal P X

abbrev Anti {p : Nat} (P : Fin p → Fin p → Prop) (A : Mask p) :=
  ∀ i∈A, ∀ j∈A, ¬P i j

noncomputable def ants {p : Nat} (P : Fin p → Fin p → Prop) : Finset (Mask p) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  Finset.univ.filter (Anti P)

theorem ants_mem {p : Nat} (P : Fin p→Fin p→Prop) (A : Mask p) :
    A∈ants P ↔ Anti P A := by
  simp only [ants,Finset.mem_filter,Finset.mem_univ,true_and]

noncomputable def width {p : Nat} (P : Fin p → Fin p → Prop) := (ants P).sup Finset.card

noncomputable def cap {p : Nat} (P : Fin p → Fin p → Prop) (s : Nat) :=
  min (width P) (1+Nat.log2 s)

noncomputable def pins {p : Nat} (a : Probe p) : Mask p :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  a.1∪a.2

theorem pins_eq {p : Nat} (a : Probe p) : pins a=a.1∪a.2 := by
  ext X
  simp only [pins,Finset.mem_union]

def Legal {p : Nat} (u : Nat) (a : Probe p) := Disjoint a.1 a.2 ∧ (pins a).card≤u

noncomputable def ans {p : Nat} (f : Table p) (a : Probe p) : Nat :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∑ X ∈ Finset.univ.filter (fun X => a.1⊆X ∧ Disjoint a.2 X), f X

noncomputable def moment {α : Type} [Fintype α] [DecidableEq α] (f : Finset α→ℚ) (A : Finset α) : ℚ :=
  ∑ X : Finset α, if A⊆X then f X else 0

theorem ans_sum {p : Nat} (f : Table p) (a : Probe p) :
    ans f a=∑ X : Mask p, if a.1⊆X ∧ Disjoint a.2 X then f X else 0 := by
  classical
  unfold ans
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro X _
  exact ite_cond_congr rfl

theorem support_nonempty {α R : Type} [Fintype α] [Zero R] (f : α→R) (h : f≠0) :
    (supp f).Nonempty := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h
  exact ⟨a,(mem_supp f a).mpr ha⟩

theorem moment_support {α : Type} [Fintype α] [DecidableEq α] (d : Nat) (f : Finset α→ℚ) (hf : f≠0)
    (hm : ∀ A : Finset α,A.card < d → moment f A=0) : 2^d≤(supp f).card := by
  classical
  induction d generalizing f with
  | zero => exact Finset.card_pos.mpr (support_nonempty f hf)
  | succ d ih =>
    have hEmpty : moment f ∅=0 := hm _ (by simp)
    have hTotal : ∑ X : Finset α,f X=0 := by simpa [moment] using hEmpty
    have hMore : 1 < (supp f).card := by
      by_contra! he
      have hNE := Finset.card_pos.mpr (support_nonempty f hf)
      obtain ⟨A,hA⟩ := Finset.card_eq_one.mp (show (supp f).card=1 by omega)
      have hN : f A≠0 := (mem_supp f A).mp (hA.symm ▸ Finset.mem_singleton_self _)
      rw [Finset.sum_eq_single A] at hTotal
      · exact hN hTotal
      · intro X _ hX
        by_contra hn
        have ht := (mem_supp f X).mpr hn
        rw [hA,Finset.mem_singleton] at ht
        exact hX ht
      · simp
    obtain ⟨X,Y,hX,hY,hXY⟩ := Finset.one_lt_card_iff.mp hMore
    have hDiff : ∃ a : α, (a∈X ∧ a∉Y) ∨ (a∈Y ∧ a∉X) := by
      by_contra! he
      apply hXY
      ext a
      exact ⟨(he a).1,(he a).2⟩
    obtain ⟨a,ha⟩ := hDiff
    let g (Z : Finset α) := if a∈Z then f Z else 0
    let h (Z : Finset α) := if a∈Z then 0 else f Z
    have hg : g≠0 := by
      rcases ha with ⟨ha,_⟩|⟨ha',ha⟩
      · exact Function.ne_iff.mpr ⟨X,by simpa [g,ha] using (mem_supp f X).mp hX⟩
      · exact Function.ne_iff.mpr ⟨Y,by simpa [g,ha'] using (mem_supp f Y).mp hY⟩
    have hh : h≠0 := by
      rcases ha with ⟨_,ha⟩|⟨_,ha⟩
      · exact Function.ne_iff.mpr ⟨Y,by simpa [h,ha] using (mem_supp f Y).mp hY⟩
      · exact Function.ne_iff.mpr ⟨X,by simpa [h,ha] using (mem_supp f X).mp hX⟩
    have hgM (A : Finset α) : moment g A=moment f (insert a A) := by
      unfold moment
      apply Finset.sum_congr rfl
      intro Z _
      by_cases he : a∈Z <;> by_cases he' : A⊆Z <;> simp [g,he,he',Finset.insert_subset_iff]
    have hSum (A : Finset α) : moment g A+moment h A=moment f A := by
      unfold moment
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro Z _
      by_cases he : a∈Z <;> by_cases he' : A⊆Z <;> simp [g,h,he,he']
    have hG (A : Finset α) (hA : A.card<d) : moment g A=0 := by
      rw [hgM]
      have hC := Finset.card_insert_le a A
      exact hm _ (by omega)
    have hH (A : Finset α) (hA : A.card<d) : moment h A=0 := by
      have he := hSum A
      rw [hG A hA,zero_add,hm A (by omega)] at he
      exact he
    have hp := ih g hg hG
    have hq := ih h hh hH
    have hd : Disjoint (supp g) (supp h) := by
      apply Finset.disjoint_left.mpr
      intro Z hZ hZ'
      rw [mem_supp] at hZ hZ'
      by_cases he : a∈Z <;> simp [g,h,he] at *
    have hu : supp g∪supp h=supp f := by
      ext Z
      rw [Finset.mem_union,mem_supp,mem_supp,mem_supp]
      by_cases he : a∈Z <;> simp [g,h,he]
    rw [←hu,Finset.card_union_of_disjoint hd,pow_succ]
    omega

theorem power_bound {s : Nat} (hs : 0 < s) : s<2^(1+Nat.log2 s) := by
  rw [Nat.add_comm]
  exact Nat.lt_log2_self

noncomputable def lm {p : Nat} (S : Finset (Mask p)) (A : Mask p) :
    (↥S → ℚ) →ₗ[ℚ] ℚ := by
  classical
  let lm₀ (i : S) := LinearMap.proj (R:=ℚ) (φ:=fun _ : S => ℚ) i
  exact ∑ i : S, if A⊆i.val then lm₀ i else 0

theorem lm_eq {p : Nat} (S : Finset (Mask p)) (A : Mask p) (f : ↥S→ℚ) :
    lm S A f=∑ i : ↥S, if A⊆i.val then f i else 0 := by
  classical
  rw [lm,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

noncomputable def prolong {p : Nat} (S : Finset (Mask p)) (f : ↥S→ℚ) (A : Mask p) : ℚ :=
  if h : A∈S then f ⟨A,h⟩ else 0

theorem prolong_eq {p : Nat} (S : Finset (Mask p)) (f : ↥S→ℚ) (A : Mask p) :
    moment (prolong S f) A=lm S A f := by
  classical
  rw [lm_eq,moment]
  calc
    _ = ∑ i ∈ S, if A⊆i then prolong S f i else 0 := by
      symm
      apply Finset.sum_subset (f:=fun i : Mask p => if A⊆i then prolong S f i else 0) (Finset.subset_univ S)
      intro i _ hi
      simp [prolong,hi]
    _ = _ := by
      rw [Finset.sum_subtype S (fun _ => Iff.rfl)]
      apply Finset.sum_congr rfl
      intro i _
      simp [prolong,i.property]

theorem probe_separates {p s : Nat} (hs : 0 < s) (S : Finset (Mask p)) (hS : S.card ≤ s)
    (B : Mask p) (hB : ∀ X∈S,X⊆B) (z : ↥S→ℚ) (hz : z≠0) :
    ∃ A : Mask p, A⊆B ∧ A.card≤Nat.log2 s ∧ lm S A z≠0 := by
  classical
  let f := prolong S z
  have hf : f≠0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    exact Function.ne_iff.mpr ⟨i.val,by simpa [f,prolong,i.property] using hi⟩
  have hF : supp f⊆S := by
    intro A hA
    by_contra hn
    exact (mem_supp f A).mp hA (by simp [f,prolong,hn])
  by_contra! h
  have hQ (A : Mask p) (ha : A.card<1+Nat.log2 s) : moment f A=0 := by
    rw [show moment f A=lm S A z from prolong_eq ..]
    by_cases hA : A⊆B
    · exact h A hA (by omega)
    · rw [lm_eq]
      apply Finset.sum_eq_zero
      intro i _
      have hN : ¬A⊆i.val := fun he => hA (he.trans (hB _ i.property))
      simp [hN]
  have hp := moment_support _ f hf hQ
  exact (not_le_of_gt (power_bound hs)) (hp.trans ((Finset.card_le_card hF).trans hS))

theorem select_small {p s : Nat} (hs : 0 < s) (S : Finset (Mask p)) (hS : S.card ≤ s)
    (B : Mask p) (hB : ∀ X∈S,X⊆B) :
    ∃ Q : Finset (Mask p), Q.card≤S.card ∧
      (∀ A∈Q,A⊆B ∧ A.card≤Nat.log2 s) ∧
      ∀ z : ↥S→ℚ, (∀ A∈Q,lm S A z=0) → z=0 := by
  classical
  let V := ↥S→ℚ
  have h (d : Nat) (U : Submodule ℚ V) (hD : Module.finrank ℚ U=d) :
      ∃ Q : Finset (Mask p), Q.card≤d ∧ (∀ A∈Q,A⊆B ∧ A.card≤Nat.log2 s) ∧
        ∀ z∈U, (∀ A∈Q,lm S A z=0) → z=0 := by
    induction d using Nat.strong_induction_on generalizing U with
    | ind d ih =>
      by_cases hu : U=⊥
      · refine ⟨∅,by simp,by simp,fun z hz _ => ?_⟩
        rw [hu] at hz
        simpa using hz
      · obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
        obtain ⟨A,hA,hSize,hn⟩ := probe_separates hs S hS B hB z hz0
        let W := U⊓LinearMap.ker (lm S A)
        have hlt : W<U := lt_of_le_of_ne inf_le_left (fun he => hn (show z∈LinearMap.ker (lm S A) from
          (Submodule.mem_inf.mp (he.symm ▸ hz)).2))
        have hDim := Submodule.finrank_lt_finrank_of_lt hlt
        obtain ⟨Q,hQ,hGood,hFin⟩ := ih _ (hD ▸ hDim) W rfl
        refine ⟨insert A Q,(Finset.card_insert_le A Q).trans (by omega),?_,?_⟩
        · intro D hD'
          rcases Finset.mem_insert.mp hD' with hD'|hD'
          · exact hD'.symm ▸ And.intro hA hSize
          · exact hGood D hD'
        · intro z hz hZ
          exact hFin z ⟨hz,hZ A (Finset.mem_insert_self _ _)⟩
            (fun D hD => hZ D (Finset.mem_insert_of_mem hD))
  obtain ⟨Q,hQ,hQA,hQl⟩ := h _ ⊤ rfl
  have hF : Module.finrank ℚ (⊤ : Submodule ℚ V)=S.card := by
    rw [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_coe]
  exact ⟨Q,hQ.trans_eq hF,hQA,fun z hz => hQl z (Submodule.mem_top) hz⟩

theorem compress {p : Nat} (P : Fin p → Fin p → Prop) (hI : ∀ i, ¬P i i) (A : Mask p) :
    ∃ C⊆A, Anti P C ∧ ∀ X, Ideal P X → (A⊆X ↔ C⊆X) := by
  classical
  refine Finset.strongInductionOn A ?_
  intro A ih
  ·
    by_cases ha : Anti P A
    · exact ⟨A,Finset.Subset.rfl,ha,fun _ _ => Iff.rfl⟩
    · unfold Anti at ha
      push Not at ha
      obtain ⟨a,ha,b,hb,hP⟩ := ha
      have hD : a≠b := fun h => hI a (h.symm ▸ hP)
      obtain ⟨C,hC,hAnt,hEq⟩ := ih (A.erase a) (Finset.erase_ssubset ha)
      refine ⟨C,hC.trans (Finset.erase_subset _ _),hAnt,fun X hx => ?_⟩
      rw [←hEq X hx]
      refine ⟨fun h => (Finset.erase_subset _ _).trans h,fun h i hi => ?_⟩
      by_cases he : i=a
      · subst i
        exact hx b (h (Finset.mem_erase.mpr ⟨Ne.symm hD,hb⟩)) a hP
      · exact h (Finset.mem_erase.mpr ⟨he,hi⟩)

theorem anti_card_le {p : Nat} (P : Fin p → Fin p → Prop) (C : Mask p)
    (hC : Anti P C) : C.card≤width P := by
  classical
  have hh : C∈ants P := (ants_mem P C).mpr hC
  exact Finset.le_sup hh

noncomputable def shrink {p : Nat} (P : Fin p → Fin p → Prop) (hI : ∀ i, ¬P i i) (A : Mask p) :=
  Classical.choose (compress P hI A)

theorem shrink_spec {p : Nat} (P : Fin p → Fin p → Prop) (hI : ∀ i, ¬P i i) (A : Mask p) :
    shrink P hI A⊆A ∧ Anti P (shrink P hI A) ∧
      ∀ X, Ideal P X → (A⊆X ↔ shrink P hI A⊆X) :=
  Classical.choose_spec (compress P hI A)

theorem shrink_ans {p s : Nat} {P : Fin p → Fin p → Prop} (hI : ∀ i, ¬P i i)
    (A : Mask p) (f : Table p) (hf : Sparse P s f) :
    ans f (shrink P hI A,∅)=ans f (A,∅) := by
  classical
  rw [ans_sum,ans_sum]
  apply Finset.sum_congr rfl
  intro X _
  by_cases h : f X=0
  · simp [h]
  · have hE := (shrink_spec P hI A).2.2 X (hf.2 X h)
    apply ite_cond_congr
    simp only [Prod.fst,Prod.snd,Finset.disjoint_empty_left,and_true]
    exact propext hE.symm

noncomputable def marginal {p : Nat} (f : Table p) (B : Mask p) (X : Mask p) : Nat :=
  ∑ Y : Mask p, if Y∩B=X then f Y else 0

noncomputable def splitTable {p : Nat} (f : Table p) (a : Fin p) (b : Bool) (Y : Mask p) : Nat :=
  if (a∈Y ↔ b=true) then f Y else 0

theorem split_yes {p : Nat} (f : Table p) (a : Fin p) (Y : Mask p) :
    splitTable f a true Y=if a∈Y then f Y else 0 := by simp [splitTable]

theorem split_no {p : Nat} (f : Table p) (a : Fin p) (Y : Mask p) :
    splitTable f a false Y=if a∈Y then 0 else f Y := by
  by_cases h : a∈Y <;> simp [splitTable,h]

theorem marginal_total {p : Nat} (f : Table p) (B : Mask p) (a : Fin p) (X : Mask p) :
    marginal f B X=marginal (splitTable f a true) B X+marginal (splitTable f a false) B X := by
  classical
  unfold marginal
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro Y _
  rw [split_yes,split_no]
  by_cases h : Y∩B=X <;> by_cases ha : a∈Y <;> simp [h,ha]

theorem marginal_support {p : Nat} (f : Table p) (B : Mask p) :
    supp (marginal f B)⊆(supp f).image (fun X => X∩B) := by
  classical
  intro X hX
  by_contra h
  apply (mem_supp _ _).mp hX
  apply Finset.sum_eq_zero
  intro Y _
  by_cases he : Y∩B=X
  · have hn : f Y=0 := by
      by_contra hh
      exact h (Finset.mem_image.mpr ⟨Y,(mem_supp _ _).mpr hh,he⟩)
    simp [hn]
  · simp [he]

theorem marginal_subset {p : Nat} (f : Table p) (B : Mask p) (X : Mask p)
    (h : X∈supp (marginal f B)) : X⊆B := by
  obtain ⟨Y,_,rfl⟩ := Finset.mem_image.mp (marginal_support f B h)
  exact Finset.inter_subset_right

theorem marginal_count {p : Nat} (f : Table p) (B : Mask p) :
    (supp (marginal f B)).card ≤ min (supp f).card (2^B.card) := by
  classical
  apply le_min
  · exact (Finset.card_le_card (marginal_support f B)).trans Finset.card_image_le
  · rw [←Finset.card_powerset]
    exact Finset.card_le_card (fun X h => Finset.mem_powerset.mpr (marginal_subset f B X h))

theorem marginal_full {p : Nat} (f : Table p) : marginal f Finset.univ=f := by
  funext X
  unfold marginal
  simp only [Finset.inter_univ,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem marginal_empty {p : Nat} (f : Table p) (X : Mask p) :
    marginal f ∅ X=if X=∅ then ans f (∅,∅) else 0 := by
  classical
  by_cases h : X=∅
  · subst X
    simp [marginal,ans_sum]
  · simp [marginal,h,Ne.symm h]

theorem marginal_insert_step {p : Nat} (f : Table p) (B : Mask p) (a : Fin p)
    (ha : a∉B) (X : Mask p) :
    marginal f (insert a B) X=
      if a∈X then marginal (splitTable f a true) B (X.erase a)
      else marginal (splitTable f a false) B X := by
  classical
  have he (Y : Mask p) (h : a∈X) :
      Y∩insert a B=X ↔ a∈Y ∧ Y∩B=X.erase a := by
    constructor
    · intro hE
      have hM : a∈Y∩insert a B := hE.symm ▸ h
      refine ⟨(Finset.mem_inter.mp hM).1,?_⟩
      rw [←hE]
      ext k
      by_cases hk : k=a
      · subst k; simp [ha]
      · simp [hk]
    · rintro ⟨hY,hY'⟩
      ext k
      by_cases hk : k=a
      · subst k; simp [h,hY]
      · have hK := Finset.ext_iff.mp hY' k
        simpa [hk] using hK
  have hf (Y : Mask p) (h : a∉X) :
      Y∩insert a B=X ↔ a∉Y ∧ Y∩B=X := by
    constructor
    · intro hE
      have hY : a∉Y := fun hY => h (hE ▸ Finset.mem_inter.mpr ⟨hY,Finset.mem_insert_self _ _⟩)
      exact ⟨hY,by rw [←hE]; ext k; by_cases hk : k=a <;> simp_all⟩
    · rintro ⟨hy,hy'⟩
      rw [←hy']
      ext k
      by_cases hk : k=a <;> simp_all
  by_cases h : a∈X
  · rw [if_pos h]
    unfold marginal
    apply Finset.sum_congr rfl
    intro Y _
    rw [split_yes]
    by_cases hY : a∈Y <;> by_cases hZ : Y∩B=X.erase a
    · rw [if_pos ((he Y h).mpr ⟨hY,hZ⟩),if_pos hZ,if_pos hY]
    · rw [if_neg (fun hh => hZ ((he Y h).mp hh).2),if_neg hZ]
    · rw [if_neg (fun hh => hY ((he Y h).mp hh).1),if_pos hZ,if_neg hY]
    · rw [if_neg (fun hh => hZ ((he Y h).mp hh).2),if_neg hZ]
  · rw [if_neg h]
    unfold marginal
    apply Finset.sum_congr rfl
    intro Y _
    rw [split_no]
    by_cases hY : a∈Y <;> by_cases hZ : Y∩B=X
    · rw [if_neg (fun hh => ((hf Y h).mp hh).1 hY),if_pos hZ,if_pos hY]
    · rw [if_neg (fun hh => hZ ((hf Y h).mp hh).2),if_neg hZ]
    · rw [if_pos ((hf Y h).mpr ⟨hY,hZ⟩),if_pos hZ,if_neg hY]
    · rw [if_neg (fun hh => hZ ((hf Y h).mp hh).2),if_neg hZ]

theorem marginal_refine {p : Nat} (f g : Table p) (B : Mask p) (a : Fin p) (ha : a∉B)
    (he : marginal f B=marginal g B)
    (hyes : marginal (splitTable f a true) B=marginal (splitTable g a true) B) :
    marginal f (insert a B)=marginal g (insert a B) := by
  have hno : marginal (splitTable f a false) B=marginal (splitTable g a false) B := by
    funext X
    have hF := marginal_total f B a X
    have hG := marginal_total g B a X
    rw [he,hyes] at hF
    omega
  funext X
  rw [marginal_insert_step f B a ha,marginal_insert_step g B a ha,hyes,hno]

theorem branch_support {p : Nat} (f : Table p) (B : Mask p) (a : Fin p) :
    supp (marginal (splitTable f a true) B)⊆supp (marginal f B) := by
  intro X hX
  have hn := (mem_supp _ _).mp hX
  have he := marginal_total f B a X
  apply (mem_supp _ _).mpr
  omega

theorem branch_answer {p : Nat} (f : Table p) (B : Mask p) (a : Fin p) (A : Mask p)
    (hA : A⊆B) : ans f (insert a A,∅)=
      ∑ X : Mask p, if A⊆X then marginal (splitTable f a true) B X else 0 := by
  classical
  have hS (X : Mask p) : (if A⊆X then marginal (splitTable f a true) B X else 0)=
      ∑ Y : Mask p, if A⊆X ∧ Y∩B=X then splitTable f a true Y else 0 := by
    by_cases h : A⊆X <;> simp [h,marginal]
  rw [ans_sum]
  simp_rw [hS]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro Y _
  have hE (X : Mask p) : (if A⊆X ∧ Y∩B=X then splitTable f a true Y else 0)=
      if X=Y∩B then (if A⊆Y∩B then splitTable f a true Y else 0) else 0 := by
    by_cases hx : X=Y∩B
    · subst X
      simp
    · simp [hx,Ne.symm hx]
  simp_rw [hE]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Prod.fst,Prod.snd,Finset.disjoint_empty_left,and_true,split_yes,Finset.insert_subset_iff]
  have hh : A⊆Y∩B ↔ A⊆Y := ⟨fun h => h.trans Finset.inter_subset_left,fun h => Finset.subset_inter h hA⟩
  by_cases ha : a∈Y <;> by_cases hy : A⊆Y <;> simp [ha,hy,hh]

theorem lm_count {p : Nat} (S : Finset (Mask p)) (f : Table p) (hF : supp f⊆S) (A : Mask p) :
    lm S A (fun i => (f i.val:ℚ))=(∑ X : Mask p, if A⊆X then f X else 0 : Nat) := by
  classical
  have hF' : prolong S (fun i => (f i.val:ℚ))=fun X => (f X:ℚ) := by
    funext X
    by_cases h : X∈S
    · simp [prolong,h]
    · have h0 : f X=0 := by
        by_contra h0
        exact h (hF ((mem_supp f X).mpr h0))
      simp [prolong,h,h0]
  rw [←prolong_eq,hF',moment,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro X _
  by_cases h : A⊆X <;> simp [h]

theorem distinguish_branch {p s : Nat} (S : Finset (Mask p)) (B : Mask p) (a : Fin p)
    (Q : Finset (Mask p)) (hQ : ∀ A∈Q,A⊆B)
    (he : ∀ z : ↥S→ℚ, (∀ A∈Q,lm S A z=0) → z=0)
    (f g : Table p) (hF : supp (marginal f B)⊆S) (hG : supp (marginal g B)⊆S)
    (hA : ∀ A∈Q, ans f (insert a A,∅)=ans g (insert a A,∅)) :
    marginal (splitTable f a true) B=marginal (splitTable g a true) B := by
  let F := marginal (splitTable f a true) B
  let G := marginal (splitTable g a true) B
  have hF' : supp F⊆S := (branch_support f B a).trans hF
  have hG' : supp G⊆S := (branch_support g B a).trans hG
  let f' : ↥S→ℚ := fun i => F i.val
  let g' : ↥S→ℚ := fun i => G i.val
  have hZ : f'-g'=0 := by
    apply he
    intro A ha
    rw [map_sub,show lm S A f'=_ from lm_count S F hF' A,
      show lm S A g'=_ from lm_count S G hG' A,←branch_answer f B a A (hQ A ha),
      ←branch_answer g B a A (hQ A ha),hA A ha,sub_self]
  have hEq : f'=g' := sub_eq_zero.mp hZ
  funext X
  by_cases hx : X∈S
  · have h : (F X:ℚ)=(G X:ℚ) := congrFun hEq ⟨X,hx⟩
    exact_mod_cast h
  · have he : F X=0 := by by_contra hn; exact hx (hF' ((mem_supp F X).mpr hn))
    have hf : G X=0 := by by_contra hn; exact hx (hG' ((mem_supp G X).mpr hn))
    exact he.trans hf.symm

def Trace {p : Nat} (ask : List Nat → Mask p) (f : Table p) (h : List Nat) :=
  ∀ i : Fin h.length,h.get i=ans f (ask (h.take i.val),∅)

theorem trace_cut {p : Nat} (ask ask' : List Nat → Mask p) (f : Table p) (h : List Nat) (n : Nat)
    (he : ∀ l : List Nat,l.length < n → ask l=ask' l) (ht : Trace ask' f h) :
    Trace ask f (h.take n) := by
  intro i
  have hi : i.val<n := i.isLt.trans_le (List.length_take_le _ _)
  have hI : i.val<h.length := i.isLt.trans_le (List.length_take_le' _ _)
  have hM : (h.take i.val).length<n := (List.length_take_le _ _).trans_lt hi
  have hW := ht ⟨i.val,hI⟩
  simp only [List.get_eq_getElem,List.getElem_take,List.take_take,min_eq_left hi.le,he _ hM] at *
  exact hW

theorem trace_exist {p : Nat} (ask : List Nat→Mask p) (f : Table p) (n : Nat) :
    ∃ h : List Nat, h.length=n ∧ Trace ask f h := by
  induction n with
  | zero => exact ⟨[],rfl,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨h,hn,hh⟩ := ih
    let a := ans f (ask h,∅)
    refine ⟨h++[a],by simp [hn],fun i => ?_⟩
    have hI : i.val≤h.length := by
      have hi := i.isLt
      simp only [List.length_append,List.length_singleton] at hi
      omega
    rcases lt_or_eq_of_le hI with hi|hi
    · have he : (h++[a]).take i.val=h.take i.val := List.take_append_of_le_length hi.le
      rw [List.get_eq_getElem,List.getElem_append_left hi,he]
      exact hh ⟨i.val,hi⟩
    · have he : (h++[a]).take i.val=h := by rw [hi,List.take_append_of_le_length le_rfl,List.take_length]
      rw [List.get_eq_getElem,he,List.getElem_append_right (by omega)]
      have hz : i.val-h.length=0 := by omega
      simp only [hz,List.getElem_cons_zero]
      rfl

def cost (s i : Nat) := 1+∑ j ∈ Finset.range i,min s (2^j)

theorem cost_succ (s i : Nat) : cost s (i+1)=cost s i+min s (2^i) := by
  rw [cost,Finset.sum_range_succ,←Nat.add_assoc]
  rfl

theorem cost_cap (s i : Nat) : cost s i≤1+i*s := by
  unfold cost
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ j∈Finset.range i,s := Finset.sum_le_sum (fun _ _ => min_le_left _ _)
    _ = _ := by simp

def front (p i : Nat) : Mask p := Finset.univ.filter (fun j : Fin p => j.val < i)

theorem front_count (p i : Nat) (h : i≤p) : (front p i).card=i := by
  let e : Fin i ≃ ↥(front p i) :=
    { toFun := fun j => ⟨j.castLE h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩⟩
      invFun := fun j => ⟨j.val.val,(Finset.mem_filter.mp j.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [←Fintype.card_coe,←Fintype.card_congr e,Fintype.card_fin]

theorem front_zero (p : Nat) : front p 0=∅ := by ext j; simp [front]

theorem front_full (p : Nat) : front p p=Finset.univ := by ext j; simp [front,j.isLt]

theorem front_succ (p i : Nat) (h : i<p) :
    front p (i+1)=insert (⟨i,h⟩:Fin p) (front p i) ∧ (⟨i,h⟩:Fin p)∉front p i := by
  classical
  constructor
  · ext j
    simp [front,Fin.ext_iff]
    omega
  · simp [front]

theorem sparse_zero {p : Nat} (P : Fin p→Fin p→Prop) (s : Nat) : Sparse P s 0 := by
  simp [Sparse,supp]

noncomputable def guess {p : Nat} (P : Fin p→Fin p→Prop) (s : Nat)
    (ask : List Nat→Mask p) (h : List Nat) : Table p :=
  if he : ∃ f : Table p,Sparse P s f ∧ Trace ask f h then Classical.choose he else 0

theorem guess_sparse {p : Nat} (P : Fin p→Fin p→Prop) (s : Nat)
    (ask : List Nat→Mask p) (h : List Nat) : Sparse P s (guess P s ask h) := by
  unfold guess
  split
  · rename_i he
    exact (Classical.choose_spec he).1
  · exact sparse_zero P s

theorem guess_trace {p : Nat} (P : Fin p→Fin p→Prop) (s : Nat)
    (ask : List Nat→Mask p) (h : List Nat) (he : ∃ f : Table p,Sparse P s f ∧ Trace ask f h) :
    Trace ask (guess P s ask h) h := by
  unfold guess
  rw [dif_pos he]
  exact (Classical.choose_spec he).2

theorem make_batch {p s : Nat} (P : Fin p→Fin p→Prop) (hs : 0 < s)
    (i : Nat) (hi : i≤p) (f : Table p) (hf : Sparse P s f) :
    let B := front p i
    let S := supp (marginal f B)
    ∃ Q : Finset (Mask p), Q.card ≤ min s (2^i) ∧
      (∀ A∈Q,A⊆B ∧ A.card≤Nat.log2 s) ∧ ∀ z : ↥S→ℚ, (∀ A∈Q,lm S A z=0) → z=0 := by
  dsimp only
  let B := front p i
  let S := supp (marginal f B)
  have hC : S.card ≤ min s (2^i) := by
    apply (marginal_count f B).trans
    rw [show B.card=i from front_count p i hi]
    exact min_le_min hf.1 le_rfl
  have hU : S.card ≤ s := hC.trans (min_le_left _ _)
  obtain ⟨Q,hQ,hQo,hQl⟩ := select_small hs S hU B (marginal_subset f B)
  exact ⟨Q,hQ.trans hC,hQo,hQl⟩

def IsPlan {p s : Nat} (P : Fin p→Fin p→Prop) (i : Nat) (ask : List Nat → Mask p) :
    Prop :=
  (∀ h,(ask h).card≤cap P s) ∧
  ∀ (h : List Nat), h.length=cost s i → ∀ f g : Table p, Sparse P s f → Sparse P s g →
    Trace ask f h → Trace ask g h → marginal f (front p i)=marginal g (front p i)

set_option maxHeartbeats 600000 in
theorem plan_extend {p s : Nat} (P : Fin p→Fin p→Prop) (hI : ∀ i,¬P i i) (hs : 0<s)
    (i : Nat) (hi : i<p) (ask : List Nat → Mask p) (hA : IsPlan (s:=s) P i ask) :
    ∃ ask',IsPlan (s:=s) P (i+1) ask' := by
  classical
  let n := cost s i
  let a : Fin p := ⟨i,hi⟩
  let f0 (h : List Nat) := guess P s ask h
  let B := front p i
  let bch (h : List Nat) := make_batch P hs i hi.le (f0 h) (guess_sparse P s ask h)
  let Q (h : List Nat) := Classical.choose (bch h)
  have hQ (h : List Nat) :
      (Q h).card ≤ min s (2^i) ∧ (∀ A∈Q h,A⊆B ∧ A.card≤Nat.log2 s) ∧
      ∀ z : ↥(supp (marginal (f0 h) B))→ℚ, (∀ A∈Q h,lm _ A z=0) → z=0 :=
    Classical.choose_spec (bch h)
  let ask' (h : List Nat) : Mask p :=
    if h.length<n then ask h else
      match (Q (h.take n)).toList[h.length-n]? with
      | none => ∅
      | some A => shrink P hI (insert a A)
  refine ⟨ask',?_,?_⟩
  · intro h
    unfold ask'
    split
    · exact hA.1 _
    · cases he : (Q (h.take n)).toList[h.length-n]? with
      | none => simp
      | some A =>
        obtain ⟨j,hG⟩ := List.getElem?_eq_some_iff.mp he
        have hMem : A ∈ Q (h.take n) := by
          have hL : (Q (h.take n)).toList[h.length-n]'j ∈ (Q (h.take n)).toList :=
            List.getElem_mem j
          rw [hG] at hL
          exact Finset.mem_toList.mp hL
        apply le_min
        · exact anti_card_le P _ (shrink_spec P hI _).2.1
        · have hS := Finset.card_le_card (shrink_spec P hI (insert a A)).1
          have hT : (insert a A).card≤A.card+1 := Finset.card_insert_le a A
          have hZ := ((hQ (h.take n)).2.1 A hMem).2
          exact hS.trans (hT.trans (by omega))
  · intro h hh f g hf hg htf htg
    have hh' : h.length=n+min s (2^i) := by rw [hh,cost_succ]
    let H := h.take n
    have hn : n≤h.length := hh'.symm ▸ Nat.le_add_right _ _
    have hH : H.length=cost s i := List.length_take_of_le hn
    have hKeep (l : List Nat) (hl : l.length<n) : ask l=ask' l := by simp [ask',hl]
    have htF : Trace ask f H := trace_cut ask ask' f h n hKeep htf
    have htG : Trace ask g H := trace_cut ask ask' g h n hKeep htg
    have ht0 : Trace ask (f0 H) H := guess_trace P s ask H ⟨f,hf,htF⟩
    have hE := hA.2 H hH f g hf hg htF htG
    have hS₁ := hA.2 H hH f (f0 H) hf (guess_sparse P s ask H) htF ht0
    have hS₂ := hA.2 H hH g (f0 H) hg (guess_sparse P s ask H) htG ht0
    let S := supp (marginal (f0 H) B)
    have hAnswers (A : Mask p) (ha : A∈Q H) :
        ans f (insert a A,∅)=ans g (insert a A,∅) := by
      obtain ⟨j,hj,hjA⟩ := List.getElem_of_mem (Finset.mem_toList.mpr ha)
      have hjCard : (Q H).toList.length ≤ min s (2^i) := by
        rw [Finset.length_toList]
        exact (hQ H).1
      have hJ : j < min s (2^i) := hj.trans_le hjCard
      have hIdx : n+j<h.length := hh'.symm ▸ Nat.add_lt_add_left hJ _
      have hTF := htf ⟨n+j,hIdx⟩
      have hTG := htg ⟨n+j,hIdx⟩
      have hQuery : ask' (h.take (n+j))=shrink P hI (insert a A) := by
        have hLen : (h.take (n+j)).length=n+j := List.length_take_of_le hIdx.le
        have hTail : (h.take (n+j)).take n=H := by
          rw [List.take_take,min_eq_left (Nat.le_add_right _ _)]
        unfold ask'
        rw [hLen,if_neg (by omega : ¬n+j<n),hTail,show n+j-n=j by omega]
        rw [List.getElem?_eq_some_iff.mpr ⟨hj,hjA⟩]
      rw [hQuery,shrink_ans hI _ _ hf] at hTF
      rw [hQuery,shrink_ans hI _ _ hg] at hTG
      exact hTF.symm.trans hTG
    have hDis := distinguish_branch (s:=s) S B a (Q H)
      (fun D hd => ((hQ H).2.1 D hd).1) (hQ H).2.2 f g
      (by rw [hS₁]) (by rw [hS₂]) hAnswers
    rw [(front_succ p i hi).1]
    exact marginal_refine f g B a (front_succ p i hi).2 hE hDis

theorem construct_plan {p s : Nat} (P : Fin p→Fin p→Prop) (hI : ∀ i,¬P i i) (hs : 0<s)
    (i : Nat) (hi : i≤p) : ∃ ask,IsPlan (s:=s) P i ask := by
  induction i with
  | zero =>
    let ask : List Nat → Mask p := fun _ => ∅
    refine ⟨ask,by simp [ask],?_⟩
    intro h hh f g _ _ hf hg
    have hIdx : 0<h.length := by rw [hh,cost]; simp
    have he : ans f (∅,∅)=ans g (∅,∅) := (hf ⟨0,hIdx⟩).symm.trans (hg ⟨0,hIdx⟩)
    funext X
    rw [front_zero,marginal_empty,marginal_empty,he]
  | succ i ih =>
    obtain ⟨ask,hAsk⟩ := ih (by omega)
    exact plan_extend P hI hs i (by omega) ask hAsk

theorem adaptive {p s : Nat} (P : Fin p→Fin p→Prop) (hI : ∀ i,¬P i i) (hs : 0<s) :
    cost s p≤1+p*s ∧
    ∃ (ask : List Nat→Mask p) (decode : List Nat→Table p),
      (∀ h,(ask h).card≤cap P s) ∧ ∀ f,Sparse P s f →
      (∃ h : List Nat,h.length=cost s p ∧ Trace ask f h) ∧
      ∀ h : List Nat,h.length=cost s p → Trace ask f h → decode h=f := by
  obtain ⟨ask,hAsk⟩ := construct_plan P hI hs p le_rfl
  let decode (h : List Nat) := guess P s ask h
  refine ⟨cost_cap s p,ask,decode,hAsk.1,fun f hf => ⟨trace_exist ask f _,?_⟩⟩
  intro h hh ht
  have hTrace : Trace ask (decode h) h := guess_trace P s ask h ⟨f,hf,ht⟩
  have he := hAsk.2 h hh (decode h) f (guess_sparse P s ask h) hf hTrace ht
  rwa [front_full,marginal_full,marginal_full] at he

noncomputable def down {p : Nat} (P : Fin p→Fin p→Prop) (A : Mask p) : Mask p :=
  Finset.univ.filter (fun i => ∃ j∈A,P i j)

theorem down_mem {p : Nat} (P : Fin p→Fin p→Prop) (A : Mask p) (i : Fin p) :
    i∈down P A ↔ ∃ j∈A,P i j := by simp [down]

theorem down_disjoint {p : Nat} (P : Fin p→Fin p→Prop) (A : Mask p) (hA : Anti P A) :
    Disjoint (down P A) A := by
  apply Finset.disjoint_left.mpr
  intro i hi ha
  obtain ⟨j,hj,hij⟩ := (down_mem P A _).mp hi
  exact hA i ha j hj hij

noncomputable def lift {p : Nat} (P : Fin p→Fin p→Prop) (A B : Mask p) : Mask p :=
  down P A∪B

theorem lift_ideal {p : Nat} (P : Fin p→Fin p→Prop)
    (ht : ∀ i j k,P i j → P j k → P i k) (A B : Mask p) (hB : B⊆A) :
    Ideal P (lift P A B) := by
  intro j hj i hi
  unfold lift at hj ⊢
  apply Finset.mem_union_left
  apply (down_mem _ _ _).mpr
  rcases Finset.mem_union.mp hj with hj|hj
  · obtain ⟨k,hk,hjk⟩ := (down_mem _ _ _).mp hj
    exact ⟨k,hk,ht _ _ _ hi hjk⟩
  · exact ⟨j,hB hj,hi⟩

theorem lift_injOn {p : Nat} (P : Fin p→Fin p→Prop) (A : Mask p) (hA : Anti P A) :
    Set.InjOn (lift P A) (A.powerset : Set (Mask p)) := by
  have hRec (B : Mask p) (hB : B⊆A) : lift P A B∩A=B := by
    ext i
    constructor
    · intro hI
      obtain ⟨hi,hA'⟩ := Finset.mem_inter.mp hI
      rcases Finset.mem_union.mp hi with hi|hi
      · exact ((Finset.disjoint_left.mp (down_disjoint P A hA)) hi hA').elim
      · exact hi
    · intro hi
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hi,hB hi⟩
  intro B hB C hC he
  exact (hRec B (Finset.mem_powerset.mp hB)).symm.trans
    ((congrArg (fun T => T∩A) he).trans (hRec C (Finset.mem_powerset.mp hC)))

def toggle {p : Nat} (i : Fin p) (B : Mask p) : Mask p := if i∈B then B.erase i else insert i B

theorem toggle_twice {p : Nat} (i : Fin p) (B : Mask p) :
    toggle i (toggle i B)=B := by
  by_cases h : i∈B
  · simp [toggle,h,Finset.insert_erase h]
  · simp [toggle,h,Finset.erase_insert h]

theorem toggle_sub {p : Nat} (A B : Mask p) (i : Fin p) (hi : i∈A) (hB : B⊆A) :
    toggle i B⊆A := by
  unfold toggle
  split
  · exact (Finset.erase_subset _ _).trans hB
  · exact Finset.insert_subset_iff.mpr ⟨hi,hB⟩

theorem toggle_mem_other {p : Nat} (i k : Fin p) (h : k≠i) (B : Mask p) :
    k∈toggle i B ↔ k∈B := by unfold toggle; split <;> simp [h]

theorem toggle_parity {p : Nat} (i : Fin p) (B : Mask p) :
    (toggle i B).card % 2=1-B.card % 2 := by
  unfold toggle
  split
  · rename_i h
    rw [Finset.card_erase_of_mem h]
    have hc := Finset.card_pos.mpr ⟨i,h⟩
    omega
  · rename_i h
    rw [Finset.card_insert_of_notMem h]
    omega

def passes {p : Nat} (a : Probe p) (X : Mask p) := a.1⊆X ∧ Disjoint a.2 X

theorem passes_toggle {p : Nat} (P : Fin p→Fin p→Prop) (A B : Mask p) (i : Fin p)
    (a : Probe p) (hi : i∉a.1∪a.2) :
    passes a (lift P A (toggle i B)) ↔ passes a (lift P A B) := by
  have h (k : Fin p) (hk : k≠i) : k∈lift P A (toggle i B) ↔ k∈lift P A B := by
    simp only [lift,Finset.mem_union,toggle_mem_other _ _ hk]
  have h1 (k : Fin p) (hk : k∈a.1) : k≠i :=
    fun he => hi (he ▸ Finset.mem_union_left a.2 hk)
  have h2 (k : Fin p) (hk : k∈a.2) : k≠i :=
    fun he => hi (he ▸ Finset.mem_union_right a.1 hk)
  unfold passes
  simp only [Finset.subset_iff,Finset.disjoint_left]
  exact ⟨fun hc => ⟨fun {x} hx => (h x (h1 x hx)).mp (hc.1 hx),
    fun {x} hx hm => hc.2 hx ((h x (h2 x hx)).mpr hm)⟩,
    fun hc => ⟨fun {x} hx => (h x (h1 x hx)).mpr (hc.1 hx),
      fun {x} hx hm => hc.2 hx ((h x (h2 x hx)).mp hm)⟩⟩

noncomputable def partitionAt {p : Nat} (A : Mask p) (d : Nat) (c : Mask p → Prop) : Finset (Mask p) :=
  A.powerset.filter (fun B => B.card % 2=d ∧ c B)

theorem partition_mem {p : Nat} (A : Mask p) (d : Nat) (c : Mask p → Prop) (B : Mask p) :
    B∈partitionAt A d c ↔ B⊆A ∧ B.card % 2=d ∧ c B := by
  unfold partitionAt
  rw [Finset.mem_filter,Finset.mem_powerset]

theorem parity_counts {p : Nat} (A : Mask p) (i : Fin p) (hi : i∈A) (c : Mask p → Prop)
    (hc : ∀ B,c (toggle i B) ↔ c B) : (partitionAt A 0 c).card=(partitionAt A 1 c).card := by
  classical
  refine Finset.card_bij (fun B _ => toggle i B) ?_ ?_ ?_
  · intro B hB
    obtain ⟨hB,hP,hC⟩ := (partition_mem _ _ _ _).mp hB
    refine (partition_mem _ _ _ _).mpr ⟨toggle_sub A B i hi hB,?_,(hc B).mpr hC⟩
    rw [toggle_parity,hP]
  · intro B _ C _ h
    simpa only [toggle_twice] using congrArg (toggle i) h
  · intro B hB
    obtain ⟨hB,hP,hC⟩ := (partition_mem _ _ _ _).mp hB
    refine ⟨toggle i B,(partition_mem _ _ _ _).mpr
      ⟨toggle_sub A B i hi hB,?_,(hc B).mpr hC⟩,toggle_twice i B⟩
    rw [toggle_parity,hP]

theorem half_counts {p : Nat} (A : Mask p) (hA : A.Nonempty) :
    (partitionAt A 0 (fun _ => True)).card=2^(A.card-1) ∧
      (partitionAt A 1 (fun _ => True)).card=2^(A.card-1) := by
  classical
  obtain ⟨i,hi⟩ := hA
  let U := partitionAt A 0 (fun _ => True)
  let V := partitionAt A 1 (fun _ => True)
  have hEq : U.card=V.card := parity_counts A i hi _ (fun _ => Iff.rfl)
  have hUV : U∪V=A.powerset := by
    ext X
    simp only [U,V,partition_mem,Finset.mem_union,Finset.mem_powerset,and_true]
    have hP : X.card % 2=0 ∨ X.card % 2=1 := by omega
    tauto
  have hD : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro X hX hY
    have ha : X.card % 2=0 := ((partition_mem _ _ _ _).mp hX).2.1
    have hb : X.card % 2=1 := ((partition_mem _ _ _ _).mp hY).2.1
    omega
  have hh : U.card+V.card=2^A.card := by
    rw [←Finset.card_union_of_disjoint hD,hUV,Finset.card_powerset]
  have hPow : 2^A.card=2^(A.card-1)*2 := by
    have hp : 0<A.card := Finset.card_pos.mpr ⟨i,hi⟩
    conv_lhs => rw [show A.card=A.card-1+1 by omega,pow_succ]
  change U.card=_ ∧ V.card=_
  omega

noncomputable def classTable {p : Nat} (P : Fin p→Fin p→Prop) (A : Mask p) (d : Nat) :
    Table p :=
  fun X => if X∈(partitionAt A d (fun _ => True)).image (lift P A) then 1 else 0

theorem class_supp {p : Nat} (P : Fin p→Fin p→Prop) (A : Mask p) (d : Nat) :
    supp (classTable P A d)=(partitionAt A d (fun _ => True)).image (lift P A) := by
  ext X
  rw [mem_supp,classTable]
  split <;> simp_all

theorem class_sparse {p s : Nat} (P : Fin p→Fin p→Prop)
    (ht : ∀ i j k,P i j → P j k → P i k) (A : Mask p) (hs : 2^(A.card-1) ≤ s) (hA : A.Nonempty) :
    Sparse P s (classTable P A 0) ∧ Sparse P s (classTable P A 1) := by
  constructor
  · refine ⟨?_,?_⟩
    · rw [class_supp]
      exact Finset.card_image_le.trans ((half_counts A hA).1.le.trans hs)
    · intro X hX
      have he := (mem_supp _ _).mpr hX
      rw [class_supp] at he
      obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp he
      exact lift_ideal P ht A B ((partition_mem _ _ _ _).mp hB).1
  · refine ⟨?_,?_⟩
    · rw [class_supp]
      exact Finset.card_image_le.trans ((half_counts A hA).2.le.trans hs)
    · intro X hX
      have he := (mem_supp _ _).mpr hX
      rw [class_supp] at he
      obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp he
      exact lift_ideal P ht A B ((partition_mem _ _ _ _).mp hB).1

theorem class_neq {p : Nat} (P : Fin p→Fin p→Prop) (A : Mask p) (hA : Anti P A) :
    classTable P A 0≠classTable P A 1 := by
  let X := lift P A ∅
  have hz : X∈supp (classTable P A 0) := by
    rw [class_supp]
    exact Finset.mem_image.mpr ⟨∅,by simp [partition_mem],rfl⟩
  have ho : X∉supp (classTable P A 1) := by
    rw [class_supp]
    intro he
    obtain ⟨B,hB,hE⟩ := Finset.mem_image.mp he
    have hB' : B=∅ := lift_injOn P A hA
      (Finset.mem_powerset.mpr ((partition_mem _ _ _ _).mp hB).1) (by simp) hE
    subst B
    have hP := ((partition_mem _ _ _ _).mp hB).2.1
    simp at hP
  exact fun he => ho (he ▸ hz)

theorem class_answer {p : Nat} (P : Fin p→Fin p→Prop) (A : Mask p) (hA : Anti P A)
    (a : Probe p) (d : Nat) :
    ans (classTable P A d) a=(partitionAt A d (fun X => passes a (lift P A X))).card := by
  classical
  let Q := partitionAt A d (fun X => passes a (lift P A X))
  have hQ : (Finset.univ.filter fun X : Mask p => X∈(partitionAt A d (fun _ => True)).image (lift P A) ∧ passes a X)
      = Q.image (lift P A) := by
    ext X
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,and_true,Finset.mem_image,Q,partition_mem]
    constructor
    · rintro ⟨⟨B,⟨hB,hp⟩,he⟩,ha⟩
      exact ⟨B,⟨hB,hp,he.symm ▸ ha⟩,he⟩
    · rintro ⟨B,⟨hB,hp,hpass⟩,he⟩
      exact ⟨⟨B,⟨hB,hp⟩,he⟩,he ▸ hpass⟩
  have hI : Set.InjOn (lift P A) (Q : Set (Mask p)) := fun _ hx _ hy =>
    lift_injOn P A hA (Finset.mem_powerset.mpr ((partition_mem _ _ _ _).mp hx).1)
      (Finset.mem_powerset.mpr ((partition_mem _ _ _ _).mp hy).1)
  rw [ans_sum,←Finset.card_image_of_injOn hI,←hQ,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro X _
  unfold classTable
  unfold passes
  by_cases hx : X∈(partitionAt A d (fun _ => True)).image (lift P A) <;>
    by_cases hP : a.1⊆X ∧ Disjoint a.2 X <;> simp [hx,hP]

theorem class_collision {p : Nat} (P : Fin p→Fin p→Prop) (A : Mask p) (hA : Anti P A)
    (a : Probe p) (hM : ¬A⊆a.1∪a.2) : ans (classTable P A 0) a=ans (classTable P A 1) a := by
  classical
  obtain ⟨i,hi,hp⟩ := Finset.not_subset.mp hM
  rw [class_answer P A hA,class_answer P A hA]
  exact parity_counts A i hi _ (fun B => passes_toggle P A B i a hp)

theorem max_anti {p : Nat} (P : Fin p→Fin p→Prop) :
    ∃ A : Mask p, Anti P A ∧ A.card=width P := by
  classical
  have hN : (ants P).Nonempty := ⟨∅,(ants_mem P ∅).mpr (by simp [Anti])⟩
  obtain ⟨A,hA,hC⟩ := Finset.exists_mem_eq_sup (ants P) hN (f:=Finset.card)
  exact ⟨A,(ants_mem P A).mp hA,hC.symm⟩

theorem lower {p s : Nat} (P : Fin p→Fin p→Prop) (hs : 0<s)
    (ht : ∀ i j k,P i j → P j k → P i k) :
    ∀ u : Nat,u<cap P s →
      ∃ f g : Table p,Sparse P s f ∧ Sparse P s g ∧ f≠g ∧
        ∀ a : Probe p,Legal u a → ans f a=ans g a := by
  classical
  intro u hu
  obtain ⟨B,hB,hBc⟩ := max_anti P
  have hcW : cap P s≤width P := min_le_left _ _
  have hS : cap P s≤1+Nat.log2 s := min_le_right _ _
  obtain ⟨A,hA,hC⟩ := Finset.exists_subset_card_eq (s:=B) (by omega : cap P s≤B.card)
  have hAtt : Anti P A := fun i hi j hj => hB i (hA hi) j (hA hj)
  have hNon : A.Nonempty := Finset.card_pos.mp (by omega)
  have hp : 2^(A.card-1) ≤ s := (Nat.pow_le_pow_right (by decide) (by omega : A.card-1≤Nat.log2 s)).trans
    (Nat.log2_self_le hs.ne')
  have hSp := class_sparse P ht A hp hNon
  refine ⟨classTable P A 0,classTable P A 1,hSp.1,hSp.2,class_neq P A hAtt,fun a ha => ?_⟩
  apply class_collision P A hAtt
  intro hh
  have hc := Finset.card_le_card hh
  have ha' := ha.2
  rw [pins_eq] at ha'
  exact (not_le_of_gt hu) (hC ▸ hc.trans ha')

noncomputable def tops {p s : Nat} (P : Fin p→Fin p→Prop) : Finset (Mask p) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (ants P).filter (fun A => A.card=cap P s)

theorem exact_schedule {p s : Nat} (P : Fin p→Fin p→Prop) (hs : 0<s)
    (ht : ∀ i j k,P i j → P j k → P i k) (hw : 0<cap P s)
    (Q : Finset (Probe p)) (hQ : ∀ a∈Q,Legal (cap P s) a)
    (hSep : ∀ f g : Table p, Sparse P s f → Sparse P s g → (∀ a∈Q,ans f a=ans g a) → f=g) :
    (∀ A∈ants P,A.card=cap P s → ∃ a∈Q,pins a=A) ∧
      (tops (s:=s) P).card≤Q.card := by
  classical
  have hHit (A : Mask p) (ha : A∈ants P) (hc : A.card=cap P s) : ∃ a∈Q,pins a=A := by
    by_contra! h
    have hP := (ants_mem P A).mp ha
    have hNon : A.Nonempty := Finset.card_pos.mp (by omega)
    have hMax : cap P s≤1+Nat.log2 s := min_le_right _ _
    have hp : 2^(A.card-1) ≤ s := (Nat.pow_le_pow_right (by decide) (by omega : A.card-1≤Nat.log2 s)).trans
      (Nat.log2_self_le hs.ne')
    have hSp := class_sparse P ht A hp hNon
    apply class_neq P A hP
    apply hSep _ _ hSp.1 hSp.2
    intro a ha
    apply class_collision P A hP
    intro he
    have h' := (hQ a ha).2
    rw [pins_eq] at h'
    have hEq : A=a.1∪a.2 := Finset.eq_of_subset_of_card_le he (hc.symm ▸ h')
    exact h a ha ((pins_eq _).trans hEq.symm)
  refine ⟨hHit,?_⟩
  have he : (tops (s:=s) P)⊆Q.image pins := by
    intro A ha
    obtain ⟨hA,hc⟩ := (show A∈tops (s:=s) P ↔ A∈ants P ∧ A.card=cap P s by
      simp only [tops,Finset.mem_filter]).mp ha
    obtain ⟨a,ha,hh⟩ := hHit A hA hc
    exact Finset.mem_image.mpr ⟨a,ha,hh⟩
  exact (Finset.card_le_card he).trans Finset.card_image_le

end PEqualNP.Outside.L_lib_1790_aux

theorem PEqualNP.Outside.L_lib_1790 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p s : Nat), 0 < s → ∀ P : Fin p → Fin p → Prop,
(∀ i, ¬ P i i) → (∀ i j k, P i j → P j k → P i k) →
let Mask := Finset (Fin p)
  let Probe := Mask × Mask
  let anti := fun (A : Mask) => ∀ i ∈ A, ∀ j ∈ A, ¬ P i j
  let ants := Finset.univ.filter anti
  let width := ants.sup (fun A => A.card)
  let w := min width (1 + Nat.log2 s)
  let K := 1 + (Finset.range p).sum (fun i => min s (2^i))
  let legal := fun (u : Nat) (a : Probe) => Disjoint a.1 a.2 ∧ (a.1 ∪ a.2).card ≤ u
  let ans := fun (f : Mask → Nat) (a : Probe) =>
  (Finset.univ.filter (fun X => a.1 ⊆ X ∧ Disjoint a.2 X)).sum f
  let sparse := fun (f : Mask → Nat) =>
  (Finset.univ.filter (fun X => f X ≠ 0)).card ≤ s ∧
  ∀ X, f X ≠ 0 → ∀ j ∈ X, ∀ i, P i j → i ∈ X
  let trace := fun (ask : List Nat → Mask) (f : Mask → Nat) (h : List Nat) =>
  ∀ i : Fin h.length, h.get i = ans f (ask (h.take i.val), ∅)
  (K ≤ 1 + p*s ∧
  ∃ (ask : List Nat → Mask) (decode : List Nat → Mask → Nat),
    (∀ h, (ask h).card ≤ w) ∧ ∀ f, sparse f →
    (∃ h : List Nat, h.length = K ∧ trace ask f h) ∧
    (∀ h : List Nat, h.length = K → trace ask f h → decode h = f)) ∧
(∀ u : Nat, u < w → ∃ f g : Mask → Nat, sparse f ∧ sparse g ∧ f ≠ g ∧
  ∀ a : Probe, legal u a → ans f a = ans g a) ∧
(0 < w → ∀ Q : Finset Probe, (∀ a ∈ Q, legal w a) →
  (∀ f g : Mask → Nat, sparse f → sparse g → (∀ a ∈ Q, ans f a = ans g a) → f = g) →
  (∀ A ∈ ants, A.card = w → ∃ a ∈ Q, a.1 ∪ a.2 = A) ∧
  (ants.filter (fun A => A.card = w)).card ≤ Q.card) := by
  intro p s hs P hI hT
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have he (f : Finset (Fin p)→Nat) : PEqualNP.Outside.L_lib_1790_aux.supp f =
    Finset.univ.filter (fun X => f X≠0) := by
    ext X
    simp only [PEqualNP.Outside.L_lib_1790_aux.mem_supp,Finset.mem_filter,Finset.mem_univ,true_and]
  have ha := PEqualNP.Outside.L_lib_1790_aux.adaptive P hI hs
  have hl := PEqualNP.Outside.L_lib_1790_aux.lower P hs hT
  have hQ := PEqualNP.Outside.L_lib_1790_aux.exact_schedule P hs hT
  dsimp only
  refine ⟨?_,?_,?_⟩
  · obtain ⟨hc,ask,decode,hw,hR⟩ := ha
    refine ⟨hc,ask,decode,hw,fun f hf => ?_⟩
    exact hR f ⟨by simpa only [he f] using hf.1,hf.2⟩
  · intro u hu
    obtain ⟨f,g,hf,hg,hNe,hAns⟩ := hl u hu
    refine ⟨f,g,⟨?_,hf.2⟩,⟨?_,hg.2⟩,hNe,hAns⟩
    · simpa only [he f] using hf.1
    · simpa only [he g] using hg.1
  · intro hw Q hQL hSep
    apply hQ hw Q hQL
    intro f g hf hg hA
    exact hSep f g ⟨by simpa only [he f] using hf.1,hf.2⟩
      ⟨by simpa only [he g] using hg.1,hg.2⟩ hA
