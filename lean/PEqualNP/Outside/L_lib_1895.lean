import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1895_aux

open scoped Classical

noncomputable def used {α β : Type} [Fintype α] (U : Finset β) (f : α→β) : Finset α :=
  Finset.univ.filter (fun i => f i∈U)

theorem mem_used {α β : Type} [Fintype α] (U : Finset β) (f : α→β) (i : α) :
    i∈used U f ↔ f i∈U := by simp [used]

noncomputable def fiberValues {α β : Type} [Fintype α] (U : Finset β) (S : Finset α) :
    {f : α→β // used U f=S} ≃ (↥S→↥U) × ({i : α // i∉S}→{b : β // b∉U}) :=
  { toFun := fun f =>
      ⟨fun i => ⟨f.val i.val,(mem_used U f.val i.val).mp (f.property.symm ▸ i.property)⟩,
        fun i => ⟨f.val i.val,fun h => i.property (by
          have he := congrArg (fun A : Finset α => i.val∈A) f.property
          exact (Iff.of_eq he).mp ((mem_used U f.val i.val).mpr h))⟩⟩
    invFun := fun f =>
      let g (i : α) := if h : i∈S then (f.1 ⟨i,h⟩).val else (f.2 ⟨i,h⟩).val
      ⟨g,by
        ext i
        rw [mem_used]
        by_cases hi : i∈S
        · simp only [g,dif_pos hi,hi,iff_true]
          exact (f.1 ⟨i,hi⟩).property
        · simp only [g,dif_neg hi,hi,iff_false]
          exact (f.2 ⟨i,hi⟩).property⟩
    left_inv := by
      intro f
      apply Subtype.ext
      funext i
      change (if _ : i∈S then f.val i else f.val i)=f.val i
      split <;> rfl
    right_inv := by
      intro f
      apply Prod.ext
      · funext i
        apply Subtype.ext
        change (if h : i.val∈S then (f.1 ⟨i.val,h⟩).val else (f.2 ⟨i.val,h⟩).val)=(f.1 i).val
        simp [i.property]
      · funext i
        apply Subtype.ext
        change (if h : i.val∈S then (f.1 ⟨i.val,h⟩).val else (f.2 ⟨i.val,h⟩).val)=(f.2 i).val
        simp [i.property] }

theorem slice_card {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (U : Finset β) (k : ℕ) :
    (Finset.univ.filter (fun f : α→β => (used U f).card=k)).card =
      Nat.choose (Fintype.card α) k * U.card^k * (Fintype.card β-U.card)^(Fintype.card α-k) := by
  classical
  let W : Finset (Finset α) := Finset.univ.powersetCard k
  let E : {f : α→β // (used U f).card=k} ≃ (Σ S : ↥W, {f : α→β // used U f=S.val}) :=
    { toFun := fun f => ⟨⟨used U f.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,f.property⟩⟩,
        ⟨f.val,rfl⟩⟩
      invFun := fun x => ⟨x.2.val,by
        rw [x.2.property]
        exact (Finset.mem_powersetCard.mp x.1.property).2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨S,hS⟩,⟨f,hf⟩⟩
        change used U f=S at hf
        subst S
        rfl }
  have hT (S : ↥W) : Fintype.card {f : α→β // used U f=S.val} =
      U.card^k*(Fintype.card β-U.card)^(Fintype.card α-k) := by
    have h := Fintype.card_congr (fiberValues U S.val)
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_subtype_compl,
      Fintype.card_subtype_compl,Fintype.card_coe,Fintype.card_coe,(Finset.mem_powersetCard.mp S.property).2] at h
    exact h
  have hc := Fintype.card_congr E
  rw [Fintype.card_subtype,Fintype.card_sigma] at hc
  simp_rw [hT] at hc
  simpa [Fintype.card_coe,W,Finset.card_powersetCard,Nat.mul_assoc] using hc

abbrev Row (w : ℕ) := Fin w→Bool
abbrev Pattern (w : ℕ) := Fin w→Option Bool
abbrev Matrix (w t : ℕ) := Fin t→Row w

def sign (b : Bool) : ℤ := if b then 1 else -1

def coeff (b : Option Bool) : ℤ := b.elim 0 sign

noncomputable def support {w : ℕ} (x : Pattern w) : Finset (Fin w) :=
  used ({some false,some true} : Finset (Option Bool)) x

theorem support_iff {w : ℕ} (x : Pattern w) (i : Fin w) : i∈support x ↔ x i≠none := by
  unfold support
  rw [mem_used]
  cases x i with
  | none => simp
  | some b => cases b <;> simp

def corr {w : ℕ} (x : Pattern w) (y : Row w) : ℤ :=
  ∑ i, coeff (x i)*sign (y i)

noncomputable def agreements {w : ℕ} (x : Pattern w) (y : Row w) : Finset (Fin w) :=
  Finset.univ.filter (fun i => x i=some (y i))

theorem corr_eq {w : ℕ} (x : Pattern w) (y : Row w) :
    corr x y=2*((agreements x y).card : ℤ)-((support x).card : ℤ) := by
  classical
  have h (i : Fin w) : coeff (x i)*sign (y i) =
     2*(if i∈agreements x y then 1 else 0)-(if i∈support x then 1 else 0) := by
    simp only [agreements,Finset.mem_filter,Finset.mem_univ,true_and,support_iff]
    cases hx : x i with
    | none => simp [coeff]
    | some b => cases b <;> cases y i <;> simp [coeff,sign]
  simp only [corr,h,Finset.sum_sub_distrib,←Finset.mul_sum]
  congr 2 <;> simp

noncomputable def rowAgreementEquiv {w : ℕ} (x : Pattern w) :
    Row w ≃ (↥(support x)→Bool) × ({i : Fin w // i∉support x}→Bool) :=
  { toFun := fun y => (fun i => decide (x i.val=some (y i.val)),fun i => y i.val)
    invFun := fun z i => if hi : i∈support x then
        if z.1 ⟨i,hi⟩ then (x i).getD false else !(x i).getD false
      else z.2 ⟨i,hi⟩
    left_inv := by
      intro y
      funext i
      by_cases hi : i∈support x
      · have hn := (support_iff ..).mp hi
        cases he : x i with
        | none => exact (hn he).elim
        | some b => cases b <;> cases hy : y i <;> simp [hi,he,hy]
      · simp [hi]
    right_inv := by
      intro z
      apply Prod.ext
      · funext i
        have hn := (support_iff ..).mp i.property
        cases he : x i.val with
        | none => exact (hn he).elim
        | some b => cases b <;> cases hz : z.1 i <;> simp [i.property,he,hz]
      · funext i
        simp [i.property] }

theorem agreements_card {w : ℕ} (x : Pattern w) (y : Row w) :
    (used {true} (rowAgreementEquiv x y).1).card=(agreements x y).card := by
  classical
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    simpa [mem_used,rowAgreementEquiv,agreements] using hi
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro i hi
    have h : x i=some (y i) := (Finset.mem_filter.mp hi).2
    have hs : i∈support x := (support_iff ..).mpr (by simp [h])
    exact ⟨⟨i,hs⟩,by simp [mem_used,rowAgreementEquiv,h],rfl⟩

def zeroRows (w k : ℕ) : ℕ :=
  if k%2=0 then 2^(w-k)*Nat.choose k (k/2) else 0

theorem row_zero_card {w : ℕ} (x : Pattern w) :
    (Finset.univ.filter (fun y : Row w => corr x y=0)).card=zeroRows w (support x).card := by
  classical
  let S := support x
  let k := S.card
  by_cases hk : k%2=0
  · let B := {f : S→Bool // (used {true} f).card=k/2}
    let T := {i : Fin w // i∉S}→Bool
    let E := rowAgreementEquiv x
    have h (y : Row w) : corr x y=0 ↔ (used {true} (E y).1).card=k/2 := by
      rw [corr_eq,agreements_card]
      change 2*((agreements x y).card : ℤ)-(k : ℤ)=0 ↔ (agreements x y).card=k/2
      omega
    let F : {y : Row w // corr x y=0} ≃ B×T :=
      { toFun := fun y => ⟨⟨(E y.val).1,(h y.val).mp y.property⟩,(E y.val).2⟩
        invFun := fun z => ⟨E.symm (z.1.val,z.2),(h _).mpr (by simpa using z.1.property)⟩
        left_inv := fun y => Subtype.ext (E.symm_apply_apply y.val)
        right_inv := by
          rintro ⟨a,b⟩
          have he := E.apply_symm_apply (a.val,b)
          apply Prod.ext
          · exact Subtype.ext (congrArg Prod.fst he)
          · change (E (E.symm (a.val,b))).2=b
            exact congrArg Prod.snd he }
    have hB : Fintype.card B=Nat.choose k (k/2) := by
      unfold B
      rw [Fintype.card_subtype,slice_card (α:=↥S) ({true} : Finset Bool) (k/2)]
      simp [Fintype.card_coe,k]
    have hT : Fintype.card T=2^(w-k) := by
      simp [T,Fintype.card_fun,Fintype.card_coe,k]
    have he := Fintype.card_congr F
    rw [Fintype.card_subtype,Fintype.card_prod,hB,hT] at he
    simpa [zeroRows,show (support x).card=k from rfl,hk,Nat.mul_comm] using he
  · unfold zeroRows
    rw [if_neg hk]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have h := (Finset.mem_filter.mp hy).2
    rw [corr_eq] at h
    change 2*((agreements x y).card : ℤ)-(k : ℤ)=0 at h
    omega

theorem support_count (w k : ℕ) :
    (Finset.univ.filter (fun x : Pattern w => (support x).card=k)).card=Nat.choose w k*2^k := by
  classical
  unfold support
  rw [slice_card (α:=Fin w) ({some false,some true} : Finset (Option Bool)) k]
  simp

noncomputable def detected {w t : ℕ} (x : Pattern w) (A : Matrix w t) : Finset (Fin t) :=
  Finset.univ.filter (fun j => corr x (A j)≠0)

theorem mem_detected {w t : ℕ} (x : Pattern w) (A : Matrix w t) (j : Fin t) :
    j∈detected x A ↔ corr x (A j)≠0 := by simp [detected]

noncomputable def zeros {w : ℕ} (x : Pattern w) : Finset (Row w) :=
  Finset.univ.filter (fun y => corr x y=0)

theorem detected_eq {w t : ℕ} (x : Pattern w) (A : Matrix w t) :
    detected x A=used (zeros x)ᶜ A := by
  ext j
  simp [mem_detected,mem_used,zeros]

theorem zeroRows_le {w : ℕ} (x : Pattern w) : zeroRows w (support x).card≤2^w := by
  rw [←row_zero_card]
  simpa [Fintype.card_fun] using
    Finset.card_le_univ (Finset.univ.filter (fun y : Row w => corr x y=0))

theorem detect_card {w t : ℕ} (x : Pattern w) (j : ℕ) :
    (Finset.univ.filter (fun A : Matrix w t => (detected x A).card=j)).card =
      Nat.choose t j*(2^w-zeroRows w (support x).card)^j*(zeroRows w (support x).card)^(t-j) := by
  classical
  simp_rw [detected_eq]
  rw [slice_card (α:=Fin t) (zeros x)ᶜ j,Finset.card_compl]
  have h : (zeros x).card=zeroRows w (support x).card := row_zero_card x
  simp only [h,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,
    Nat.sub_sub_self (zeroRows_le x)]

noncomputable def matrixBad {w t : ℕ} (d : ℕ) (x : Pattern w) : Finset (Matrix w t) :=
  Finset.univ.filter (fun A => (detected x A).card≤d)

def onePatternBad (w t d k : ℕ) : ℕ := (Finset.range (d+1)).sum (fun j =>
  Nat.choose t j*(2^w-zeroRows w k)^j*(zeroRows w k)^(t-j))

theorem matrix_bad_card {w t : ℕ} (d : ℕ) (x : Pattern w) :
    (matrixBad (t:=t) d x).card=onePatternBad w t d (support x).card := by
  classical
  have h : ∀ A∈matrixBad (t:=t) d x, (detected x A).card∈Finset.range (d+1) := by
    intro A hA
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hA).2)
  unfold onePatternBad
  rw [Finset.card_eq_sum_ones,←Finset.sum_fiberwise_of_maps_to h (fun _ => (1:ℕ))]
  simp only [Finset.sum_const,smul_eq_mul,mul_one]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←detect_card]
  congr 1
  ext A
  simp only [matrixBad,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨And.right,fun hA => ⟨hA ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hj),hA⟩⟩

def boundBad (w t d : ℕ) : ℕ := (Finset.Icc 1 w).sum (fun k =>
  Nat.choose w k*2^k*onePatternBad w t d k)

def resilient {w t : ℕ} (d : ℕ) (A : Matrix w t) : Prop :=
  ∀ x : Pattern w, (support x).Nonempty → d < (detected x A).card

theorem randomized (w t d : ℕ) (h : boundBad w t d < (2^w)^t) :
    ∃ A : Matrix w t, resilient d A := by
  classical
  let E : Finset (Pattern w) := Finset.univ.filter (fun x => (support x).Nonempty)
  let B := E.biUnion (matrixBad (t:=t) d)
  have hE (x : Pattern w) (hx : x∈E) : (support x).card∈Finset.Icc 1 w :=
    Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.mem_filter.mp hx).2,
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)⟩
  have hcard : B.card≤boundBad w t d := by
    apply (Finset.card_biUnion_le).trans
    simp_rw [matrix_bad_card]
    rw [←Finset.sum_fiberwise_of_maps_to hE]
    unfold boundBad
    apply Finset.sum_le_sum
    intro k hk
    let S := E.filter (fun x => (support x).card=k)
    change (∑ x∈S, onePatternBad w t d (support x).card) ≤ _
    have he : (∑ x∈S, onePatternBad w t d (support x).card) =
        (∑ _ ∈ S, onePatternBad w t d k) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    rw [he]
    simp only [Finset.sum_const,smul_eq_mul]
    rw [←support_count]
    gcongr
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
  have hB : B.card < Fintype.card (Matrix w t) := by simpa [Fintype.card_fun] using hcard.trans_lt h
  have hEx : ∃ A : Matrix w t, A∉B := by
    by_contra! hn
    have hsub : (Finset.univ : Finset (Matrix w t)) ⊆ B := fun A _ => hn A
    exact (not_le_of_gt hB) (by simpa using Finset.card_le_card hsub)
  obtain ⟨A,hA⟩ := hEx
  refine ⟨A,?_⟩
  intro x hx
  by_contra! hd
  exact hA (Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩)

def singleFlip {w : ℕ} (i : Fin (w+1)) : Row w := fun k => decide (i.val≠k.val+1)

theorem some_flip {w : ℕ} (x : Pattern w) (hx : (support x).Nonempty) :
    ∃ i : Fin (w+1), corr x (singleFlip i)≠0 := by
  classical
  by_cases h : corr x (singleFlip 0)≠0
  · exact ⟨0,h⟩
  · have hzero := not_not.mp h
    obtain ⟨k,hk⟩ := hx
    have hn := (support_iff ..).mp hk
    let i : Fin (w+1) := ⟨k.val+1,Nat.succ_lt_succ k.isLt⟩
    have he (j : Fin w) (hj : j≠k) : singleFlip i j=singleFlip 0 j := by
      have hval : k.val≠j.val := fun h => hj (Fin.ext h.symm)
      simp [singleFlip,i,hval]
    have hd : corr x (singleFlip i)-corr x (singleFlip 0)= -2*coeff (x k) := by
      unfold corr
      rw [←Finset.sum_sub_distrib,Finset.sum_eq_single k]
      · simp [singleFlip,i,sign]
        ring
      · intro j _ hj
        rw [he j hj,sub_self]
      · simp
    refine ⟨i,fun hi => ?_⟩
    rw [hi,hzero,sub_self] at hd
    rcases he' : x k with _|b
    · exact hn he'
    · cases b <;> norm_num [he',coeff,sign] at hd

theorem deterministic (w t d : ℕ) (h : (w+1)*(d+1)≤t) :
    ∃ A : Matrix w t, resilient d A := by
  classical
  let E : Fin (w+1) × Fin (d+1) ↪ Fin t :=
    { toFun := fun a => ⟨(finProdFinEquiv a).val,(finProdFinEquiv a).isLt.trans_le h⟩
      inj' := fun a b hab => finProdFinEquiv.injective (Fin.ext (congrArg (fun x : Fin t => x.val) hab)) }
  let A (j : Fin t) : Row w := if H : ∃ a, E a=j then singleFlip (Classical.choose H).1 else fun _ => true
  have hA (a : Fin (w+1) × Fin (d+1)) : A (E a)=singleFlip a.1 := by
    have hex : ∃ b, E b=E a := ⟨a,rfl⟩
    unfold A
    rw [dif_pos hex,E.injective (Classical.choose_spec hex)]
  refine ⟨A,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := some_flip x hx
  have hs (j : Fin (d+1)) : E (i,j)∈detected x A := by
    rw [mem_detected,hA]
    exact hi
  have hl := Fintype.card_le_of_injective (fun j => (⟨E (i,j),hs j⟩ : ↥(detected x A)))
    (fun a b h => congrArg Prod.snd (E.injective (congrArg Subtype.val h)))
  simpa [Fintype.card_coe] using hl

abbrev Ed (p : ℕ) := Fin p × Fin p
abbrev Mask (p : ℕ) := Finset (Fin p)

noncomputable def weightN {p : ℕ} (F : Finset (Ed p)) (X : Mask p) (e : Ed p) : ℕ :=
  if e∈F then if (e.1∈X ↔ e.2∈X) then 4 else 2 else 3

noncomputable def weight {p : ℕ} (F : Finset (Ed p)) (X : Mask p) (e : Ed p) : ℚ := (weightN F X e : ℚ)

theorem weight_pos {p : ℕ} (F : Finset (Ed p)) (X : Mask p) (e : Ed p) :
    0 < weight F X e := by
  unfold weight
  apply Nat.cast_pos.mpr
  unfold weightN
  split
  · split <;> decide
  · decide

theorem weight_congr {p : ℕ} (F G : Finset (Ed p)) (X Y : Mask p) (e : Ed p)
    (hF : e∈F ↔ e∈G) (h₀ : e.1∈X ↔ e.1∈Y) (h₁ : e.2∈X ↔ e.2∈Y) :
    weight F X e=weight G Y e := by
  simp only [weight,weightN,hF,h₀,h₁]

noncomputable def slice {p : ℕ} (v : Fin p) (B S : Mask p) (b : Bool) : Finset (Mask p) :=
  Finset.univ.filter (fun X => X∩B=S ∧ (v∈X ↔ b=true))

noncomputable def countQ {p : ℕ} (M F : Finset (Ed p)) (v : Fin p)
    (B S : Mask p) (b : Bool) : ℚ :=
  ∑ X∈slice v B S b, ∏ e∈M, weight F X e

noncomputable def oddsQ {p : ℕ} (M F : Finset (Ed p)) (v : Fin p) (B S : Mask p) : ℚ :=
  countQ M F v B S true / countQ M F v B S false

def Shape {p : ℕ} (M : Finset (Ed p)) (v : Fin p) (C B : Mask p) : Prop :=
  v∈C ∧ (∀ i∈C, i ≤ v) ∧ (∀ i∈B, v < i) ∧
    ∀ e∈M, (e.1∈C → e.2∈C∪B) ∧ (e.2∈C → e.1∈C∪B)

theorem inside_not_boundary {p : ℕ} {M : Finset (Ed p)} {v : Fin p} {C B : Mask p}
    (h : Shape M v C B) {i : Fin p} (hi : i∈C) : i∉B :=
  fun hB => (not_lt_of_ge (h.2.1 i hi)) (h.2.2.1 i hB)

noncomputable def star {p : ℕ} (M : Finset (Ed p)) (v : Fin p) : Finset (Ed p) :=
  M.filter (fun e => e.1=v)

def touches {p : ℕ} (C : Mask p) (e : Ed p) : Prop := e.1∈C ∨ e.2∈C

noncomputable def inner {p : ℕ} (M : Finset (Ed p)) (v : Fin p) (C : Mask p) : Finset (Ed p) :=
  M.filter (fun e => e.1≠v ∧ touches C e)

noncomputable def outer {p : ℕ} (M : Finset (Ed p)) (C : Mask p) : Finset (Ed p) :=
  M.filter (fun e => ¬touches C e)

noncomputable def forced {p : ℕ} (v : Fin p) (S : Mask p) (b : Bool) : Mask p :=
  if b then insert v S else S

theorem boundary_star {p : ℕ} {M : Finset (Ed p)} {v : Fin p} {C B : Mask p}
    (hme : ∀ e∈M, e.1<e.2) (h : Shape M v C B) (e : Ed p) (he : e∈star M v) : e.2∈B := by
  obtain ⟨hM,hv⟩ := Finset.mem_filter.mp he
  have hne : e.2∉C := fun hC => (not_lt_of_ge (h.2.1 _ hC)) (hv ▸ hme _ hM)
  have hV : e.1∈C := hv.symm ▸ h.1
  have hE := (h.2.2.2 e hM).1 hV
  exact (Finset.mem_union.mp hE).resolve_left hne

theorem inner_first_lt {p : ℕ} {M : Finset (Ed p)} {v : Fin p} {C B : Mask p}
    (hme : ∀ e∈M, e.1<e.2) (h : Shape M v C B) (e : Ed p) (he : e∈inner M v C) : e.1<v := by
  obtain ⟨hM,hv,hi|hi⟩ := Finset.mem_filter.mp he
  · exact lt_of_le_of_ne (h.2.1 _ hi) hv
  · exact (hme _ hM).trans_le (h.2.1 _ hi)

noncomputable def starWt {p : ℕ} (M F : Finset (Ed p)) (v : Fin p) (S : Mask p) (b : Bool) : ℚ :=
  ∏ e∈star M v, weight F (forced v S b) e

noncomputable def innerWt {p : ℕ} (M F : Finset (Ed p)) (v : Fin p) (C S I : Mask p) : ℚ :=
  ∏ e∈inner M v C, weight F (I∪S) e

noncomputable def outerWt {p : ℕ} (M F : Finset (Ed p)) (C O : Mask p) : ℚ :=
  ∏ e∈outer M C, weight F O e

theorem star_pos {p : ℕ} (M F : Finset (Ed p)) (v : Fin p) (S : Mask p) (b : Bool) :
    0<starWt M F v S b := Finset.prod_pos (fun _ _ => weight_pos ..)

theorem inner_pos {p : ℕ} (M F : Finset (Ed p)) (v : Fin p) (C S I : Mask p) :
    0 < innerWt M F v C S I := Finset.prod_pos (fun _ _ => weight_pos ..)

theorem outer_pos {p : ℕ} (M F : Finset (Ed p)) (C O : Mask p) :
    0<outerWt M F C O := Finset.prod_pos (fun _ _ => weight_pos ..)

theorem weight_decompose {p : ℕ} {M : Finset (Ed p)} (F : Finset (Ed p)) {v : Fin p}
    {C B : Mask p} (S X : Mask p) (b : Bool)
    (hme : ∀ e∈M, e.1<e.2) (h : Shape M v C B) (hSB : S⊆B)
    (hX : X∩B=S) (hXv : v∈X ↔ b=true) :
    (∏ e∈M, weight F X e) =
       starWt M F v S b * innerWt M F v C S (X∩C) * outerWt M F C (X\C) := by
  classical
  have hV : v∉S := fun hs => inside_not_boundary h h.1 (hSB hs)
  have hBS (u : Fin p) (hu : u∈B) : u∈X ↔ u∈S := by
    rw [←hX,Finset.mem_inter]
    exact ⟨fun hx => ⟨hx,hu⟩,And.left⟩
  have hc (u : Fin p) (hu : u∈C∪B) : u∈X ↔ u∈(X∩C)∪S := by
    simp only [Finset.mem_union,Finset.mem_inter] at hu ⊢
    rcases hu with hu|hu
    · have hnS : u∉S := fun hs => inside_not_boundary h hu (hSB hs)
      simp [hu,hnS]
    · have hnC : u∉C := fun hc => inside_not_boundary h hc hu
      simpa [hnC] using hBS u hu
  have hUnion : star M v ∪ inner M v C ∪ outer M C=M := by
    ext e
    by_cases he : e.1=v <;> by_cases he' : touches C e <;> simp [star,inner,outer,he,he']
  have hDisj₀ : Disjoint (star M v) (inner M v C) := by
    apply Finset.disjoint_left.mpr
    intro e h₀ h₁
    exact (Finset.mem_filter.mp h₁).2.1 (Finset.mem_filter.mp h₀).2
  have hDisj₁ : Disjoint (star M v∪inner M v C) (outer M C) := by
    apply Finset.disjoint_left.mpr
    intro e h₀ h₁
    apply (Finset.mem_filter.mp h₁).2
    rcases Finset.mem_union.mp h₀ with h₀|h₀
    · exact Or.inl ((Finset.mem_filter.mp h₀).2.symm ▸ h.1)
    · exact (Finset.mem_filter.mp h₀).2.2
  have hP : (∏ e∈M, weight F X e) = (∏ e∈star M v, weight F X e) *
      (∏ e∈inner M v C, weight F X e) * (∏ e∈outer M C, weight F X e) := by
    conv_lhs => rw [←hUnion]
    rw [Finset.prod_union hDisj₁,Finset.prod_union hDisj₀]
  have hStar : (∏ e∈star M v, weight F X e)=starWt M F v S b := by
    apply Finset.prod_congr rfl
    intro e he
    have h₁ := (Finset.mem_filter.mp he).2
    have h₂ := boundary_star hme h e he
    have hne : e.2≠v := ne_of_gt (h.2.2.1 e.2 h₂)
    apply weight_congr _ _ _ _ _ Iff.rfl
    · cases b <;> simp [forced,h₁,hXv,hV]
    · cases b <;> simpa [forced,hne] using hBS e.2 h₂
  have hInner : (∏ e∈inner M v C, weight F X e)=innerWt M F v C S (X∩C) := by
    apply Finset.prod_congr rfl
    intro e he
    obtain ⟨heM,_,heC⟩ := Finset.mem_filter.mp he
    rcases heC with heC|heC
    · exact weight_congr _ _ _ _ _ Iff.rfl (hc _ (Finset.mem_union_left _ heC))
        (hc _ ((h.2.2.2 e heM).1 heC))
    · exact weight_congr _ _ _ _ _ Iff.rfl (hc _ ((h.2.2.2 e heM).2 heC))
        (hc _ (Finset.mem_union_left _ heC))
  have hOuter : (∏ e∈outer M C, weight F X e)=outerWt M F C (X\C) := by
    apply Finset.prod_congr rfl
    intro e he
    have hn := (Finset.mem_filter.mp he).2
    exact weight_congr _ _ _ _ _ Iff.rfl
      (by simp [show e.1∉C from fun h => hn (Or.inl h)])
      (by simp [show e.2∉C from fun h => hn (Or.inr h)])
  rw [hP,hStar,hInner,hOuter]

noncomputable def innerCases {p : ℕ} (v : Fin p) (C : Mask p) (b : Bool) : Finset (Mask p) :=
  C.powerset.filter (fun I => v∈I ↔ b=true)

noncomputable def outerCases {p : ℕ} (C B S : Mask p) : Finset (Mask p) :=
  (Finset.univ\C).powerset.filter (fun O => O∩B=S)

noncomputable def insideMass {p : ℕ} (M F : Finset (Ed p)) (v : Fin p) (C S : Mask p) (b : Bool) : ℚ :=
  ∑ I∈innerCases v C b, innerWt M F v C S I

noncomputable def outsideMass {p : ℕ} (M F : Finset (Ed p)) (C B S : Mask p) : ℚ :=
  ∑ O∈outerCases C B S, outerWt M F C O

theorem slice_decompose {p : ℕ} {M : Finset (Ed p)} (F : Finset (Ed p)) {v : Fin p}
    {C B : Mask p} (S : Mask p) (b : Bool)
    (hme : ∀ e∈M, e.1<e.2) (h : Shape M v C B) (hSB : S⊆B) :
    countQ M F v B S b =
      starWt M F v S b * insideMass M F v C S b * outsideMass M F C B S := by
  classical
  have hjoin (X : Mask p) : (X∩C)∪(X\C)=X := by
    ext u
    by_cases hu : u∈C <;> simp [hu]
  unfold countQ insideMass outsideMass
  calc
    _ = ∑ casePair ∈ (innerCases v C b) ×ˢ (outerCases C B S),
        starWt M F v S b * innerWt M F v C S casePair.1 * outerWt M F C casePair.2 := by
      apply Finset.sum_bij (fun X _ => (X∩C,X\C))
      · intro X hX
        obtain ⟨_, h₀,h₁⟩ := Finset.mem_filter.mp hX
        have hI : X∩C∈innerCases v C b := by
          simp only [innerCases,Finset.mem_filter,Finset.mem_powerset,Finset.inter_subset_right,true_and]
          rw [Finset.mem_inter]
          exact (and_iff_left h.1).trans h₁
        have hO : X\C∈outerCases C B S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,?_⟩
          · intro x hx
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hx).2⟩
          · rw [←h₀]
            ext x
            by_cases hx : x∈B
            · have hne : x∉C := fun hc => inside_not_boundary h hc hx
              simp [hx,hne]
            · simp [hx]
        exact Finset.mem_product.mpr ⟨hI,hO⟩
      · intro X _ Y _ hXY
        have h₁ : X∩C=Y∩C := congrArg Prod.fst hXY
        have h₂ : X\C=Y\C := congrArg Prod.snd hXY
        exact (hjoin X).symm.trans ((congrArg₂ (·∪·) h₁ h₂).trans (hjoin Y))
      · rintro ⟨I,O⟩ hIO
        obtain ⟨hI,hO⟩ := Finset.mem_product.mp hIO
        obtain ⟨hIC,hIv⟩ := Finset.mem_filter.mp hI
        obtain ⟨hOC,hOB⟩ := Finset.mem_filter.mp hO
        have hIC' := Finset.mem_powerset.mp hIC
        have hOC' (x : Fin p) (hx : x∈O) : x∉C := (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hOC) hx)).2
        refine ⟨I∪O,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,?_⟩
        · rw [←hOB]
          ext x
          by_cases hx : x∈B
          · have hn : x∉I := fun h' => inside_not_boundary h (hIC' h') hx
            simp [hx,hn]
          · simp [hx]
        · have hv : v∉O := fun hv => hOC' v hv h.1
          simpa only [Finset.mem_union,hv,or_false] using hIv
        · apply Prod.ext
          · ext x
            by_cases hx : x∈C
            · have hn : x∉O := fun h' => hOC' x h' hx
              simp [hx,hn]
            · have hn : x∉I := fun h' => hx (hIC' h')
              simp [hx,hn]
          · ext x
            by_cases hx : x∈C
            · have hn : x∉O := fun h' => hOC' x h' hx
              simp [hx,hn]
            · have hn : x∉I := fun h' => hx (hIC' h')
              simp [hx,hn]
      · intro X hX
        obtain ⟨_,he,hv⟩ := Finset.mem_filter.mp hX
        exact weight_decompose F S X b hme h hSB he hv
    _ = _ := by
      simp only [Finset.sum_product,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]

theorem inside_mass_pos {p : ℕ} {M : Finset (Ed p)} (F : Finset (Ed p)) {v : Fin p}
    {C B : Mask p} (S : Mask p) (b : Bool) (h : Shape M v C B) :
    0 < insideMass M F v C S b := by
  have hm : forced v ∅ b ∈ innerCases v C b := by
    cases b <;> simp [innerCases,forced,h.1]
  exact (inner_pos M F v C S _).trans_le (Finset.single_le_sum (fun I _ => (inner_pos M F v C S I).le) hm)

theorem outside_mass_pos {p : ℕ} {M : Finset (Ed p)} (F : Finset (Ed p)) {v : Fin p}
    {C B : Mask p} (S : Mask p) (h : Shape M v C B) (hSB : S⊆B) :
    0<outsideMass M F C B S := by
  have hs : S∈outerCases C B S := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (fun x hx => Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _,fun hC => inside_not_boundary h hC (hSB hx)⟩),
      Finset.inter_eq_left.mpr hSB⟩
  exact (outer_pos M F C S).trans_le (Finset.single_le_sum (fun O _ => (outer_pos M F C O).le) hs)

theorem odds_decompose {p : ℕ} {M : Finset (Ed p)} (F : Finset (Ed p)) {v : Fin p}
    {C B : Mask p} (S : Mask p) (hO : ∀ e∈M,e.1<e.2) (h : Shape M v C B) (hSB : S⊆B) :
    oddsQ M F v B S = (starWt M F v S true/starWt M F v S false) *
      (insideMass M F v C S true/insideMass M F v C S false) := by
  have h₁ := (star_pos M F v S false).ne'
  have h₂ := (inside_mass_pos F S false h).ne'
  have h₃ := (outside_mass_pos F S h hSB).ne'
  unfold oddsQ
  rw [slice_decompose F S true hO h hSB,slice_decompose F S false hO h hSB]
  field_simp

theorem inside_same {p : ℕ} {M : Finset (Ed p)} (F G : Finset (Ed p)) {v : Fin p}
    {C B : Mask p} (S : Mask p) (b : Bool) (hO : ∀ e∈M,e.1<e.2) (h : Shape M v C B)
    (hFG : ∀ e∈M, e.1<v → (e∈F ↔ e∈G)) :
    insideMass M F v C S b=insideMass M G v C S b := by
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.prod_congr rfl
  intro e he
  exact weight_congr _ _ _ _ _ (hFG e (Finset.mem_filter.mp he).1
    (inner_first_lt hO h e he)) Iff.rfl Iff.rfl

noncomputable def starExp {p : ℕ} (M F : Finset (Ed p)) (v : Fin p) (S : Mask p) : ℤ :=
  ∑ e∈star M v, if e∈F then sign (decide (e.2∈S)) else 0

theorem pow_sum {α : Type} (S : Finset α) (f : α→ℤ) :
    (2 : ℚ)^(∑ i∈S, f i)=∏ i∈S, (2 : ℚ)^(f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha,Finset.prod_insert ha,zpow_add₀ (by norm_num : (2 : ℚ)≠0),ih]

theorem star_ratio {p : ℕ} {M : Finset (Ed p)} (F : Finset (Ed p)) {v : Fin p}
    {C B : Mask p} (S : Mask p) (hO : ∀ e∈M,e.1<e.2) (h : Shape M v C B) (hSB : S⊆B) :
    starWt M F v S true/starWt M F v S false=(2 : ℚ)^starExp M F v S := by
  unfold starWt starExp
  rw [←Finset.prod_div_distrib,pow_sum]
  apply Finset.prod_congr rfl
  intro e he
  have h₀ := (Finset.mem_filter.mp he).2
  have h₁ : e.2≠v := ne_of_gt (h.2.2.1 _ (boundary_star hO h e he))
  have hv : v∉S := fun hs => inside_not_boundary h h.1 (hSB hs)
  by_cases hf : e∈F <;> by_cases hs : e.2∈S <;> norm_num [weight,weightN,sign,forced,h₀,h₁,hv,hf,hs]

theorem odds_pos {p : ℕ} {M : Finset (Ed p)} (F : Finset (Ed p)) {v : Fin p}
    {C B : Mask p} (S : Mask p) (hO : ∀ e∈M,e.1<e.2) (h : Shape M v C B) (hSB : S⊆B) :
    0<oddsQ M F v B S := by
  rw [odds_decompose F S hO h hSB]
  exact mul_pos (div_pos (star_pos ..) (star_pos ..))
    (div_pos (inside_mass_pos F S true h) (inside_mass_pos F S false h))

theorem odds_ratio {p : ℕ} {M : Finset (Ed p)} (F G : Finset (Ed p)) {v : Fin p}
    {C B : Mask p} (S : Mask p) (hO : ∀ e∈M,e.1<e.2) (h : Shape M v C B) (hSB : S⊆B)
    (hFG : ∀ e∈M, e.1<v → (e∈F ↔ e∈G)) :
    oddsQ M F v B S/oddsQ M G v B S=(2 : ℚ)^(starExp M F v S-starExp M G v S) := by
  rw [odds_decompose F S hO h hSB,odds_decompose G S hO h hSB,
    inside_same F G S true hO h hFG,inside_same F G S false hO h hFG]
  have hn := (div_pos (inside_mass_pos G S true h) (inside_mass_pos G S false h)).ne'
  rw [mul_div_mul_right _ _ hn,star_ratio F S hO h hSB,star_ratio G S hO h hSB]
  exact (zpow_sub₀ (by norm_num : (2 : ℚ)≠0) _ _).symm

noncomputable def mark {p : ℕ} (F G : Finset (Ed p)) (e : Ed p) : Option Bool :=
  if e∈F then if e∈G then none else some true else if e∈G then some false else none

theorem mark_iff {p : ℕ} (F G : Finset (Ed p)) (e : Ed p) :
    mark F G e≠none ↔ ¬(e∈F ↔ e∈G) := by
  by_cases hF : e∈F <;> by_cases hG : e∈G <;> simp [mark,hF,hG]

noncomputable def encode {α : Type} {w : ℕ} (E : α ↪ Fin w) (tag : α→Option Bool) : Pattern w :=
  fun k => if h : ∃ i, E i=k then tag (Classical.choose h) else none

theorem encode_apply {α : Type} {w : ℕ} (E : α ↪ Fin w) (tag : α→Option Bool) (i : α) :
    encode E tag (E i)=tag i := by
  have h : ∃ j, E j=E i := ⟨i,rfl⟩
  unfold encode
  rw [dif_pos h,E.injective (Classical.choose_spec h)]

theorem corr_encode {α : Type} [Fintype α] {w : ℕ} (E : α ↪ Fin w) (tag : α→Option Bool) (y : Row w) :
    corr (encode E tag) y=∑ i, coeff (tag i)*sign (y (E i)) := by
  classical
  unfold corr
  rw [←Finset.sum_subset (s₁:=Finset.univ.image E) (Finset.subset_univ _)
    (fun k _ H => by
      have hx : ¬∃ i, E i=k := fun ⟨i,hi⟩ => H (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)
      simp [encode,hx,coeff])]
  rw [Finset.sum_image E.injective.injOn]
  exact Finset.sum_congr rfl (fun i _ => by rw [encode_apply])

noncomputable def probes {p w : ℕ} {M : Finset (Ed p)} {v : Fin p}
    (E : ↥(star M v) ↪ Fin w) (y : Row w) : Mask p :=
  ((star M v).attach.filter (fun e => y (E e))).image (fun e => e.val.2)

theorem probes_boundary {p w : ℕ} {M : Finset (Ed p)} {v : Fin p} {C B : Mask p}
    (hme : ∀ e∈M,e.1<e.2) (h : Shape M v C B)
    (E : ↥(star M v) ↪ Fin w) (y : Row w) : probes E y⊆B := by
  intro i hi
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hi
  exact boundary_star hme h e.val e.property

theorem probes_iff {p w : ℕ} {M : Finset (Ed p)} {v : Fin p}
    (E : ↥(star M v) ↪ Fin w) (y : Row w) (i : ↥(star M v)) :
    i.val.2∈probes E y ↔ y (E i)=true := by
  constructor
  · intro hi
    obtain ⟨e,he,hh⟩ := Finset.mem_image.mp hi
    have eq : e=i := Subtype.ext (Prod.ext
      ((Finset.mem_filter.mp e.property).2.trans (Finset.mem_filter.mp i.property).2.symm) hh)
    exact eq ▸ (Finset.mem_filter.mp he).2
  · intro h
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_attach ..,h⟩,rfl⟩

theorem exponent_corr {p w : ℕ} {M : Finset (Ed p)} {v : Fin p}
    (F G : Finset (Ed p)) (E : ↥(star M v) ↪ Fin w) (y : Row w) :
    starExp M F v (probes E y)-starExp M G v (probes E y)
      = corr (encode E (fun e => mark F G e.val)) y := by
  classical
  rw [corr_encode]
  unfold starExp
  rw [←Finset.sum_sub_distrib]
  rw [←Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro e _
  have he : decide (e.val.2∈probes E y)=y (E e) := by
    cases hy : y (E e) <;> simp [probes_iff,hy]
  rw [he]
  by_cases hF : e.val∈F <;> by_cases hG : e.val∈G <;>
    cases hy : y (E e) <;> simp [mark,coeff,sign,hF,hG,hy]

noncomputable def starEmbedding {p w : ℕ} {M : Finset (Ed p)} {v : Fin p} {C B : Mask p}
    (hme : ∀ e∈M,e.1<e.2) (h : Shape M v C B) (hc : B.card≤w) : ↥(star M v) ↪ Fin w := by
  let f (e : ↥(star M v)) : ↥B := ⟨e.val.2,boundary_star hme h e.val e.property⟩
  have hf : Function.Injective f := by
    intro e r he
    apply Subtype.ext
    apply Prod.ext
    · exact ((Finset.mem_filter.mp e.property).2.trans (Finset.mem_filter.mp r.property).2.symm)
    · exact congrArg Subtype.val he
  have hh : Fintype.card ↥(star M v)≤w :=
    (Fintype.card_le_of_injective f hf).trans (by simpa only [Fintype.card_coe] using hc)
  let E := Fintype.equivFin ↥(star M v)
  exact ⟨fun e => ⟨(E e).val,(E e).isLt.trans_le hh⟩,
    fun a b hab => E.injective (Fin.ext (congrArg (fun x : Fin w => x.val) hab))⟩

theorem noise_separation (a b y : ℚ) (k : ℤ) (ha : 0<a) (hb : 0<b) (hk : k≠0)
    (he : a/b=(2 : ℚ)^k) (h₀ : (5 : ℚ)/7*a≤y) (h₁ : y≤(7 : ℚ)/5*a)
    (h₂ : (5 : ℚ)/7*b≤y) (h₃ : y≤(7 : ℚ)/5*b) : False := by
  by_cases h : 0<k
  · have hP := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ)≤2) (show 1≤k by omega)
    rw [zpow_one,←he,le_div_iff₀ hb] at hP
    linarith
  · have hP := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ)≤2) (show k≤ -1 by omega)
    rw [←he,div_le_iff₀ hb] at hP
    norm_num at hP
    linarith

noncomputable def failed {p t : ℕ} (M F : Finset (Ed p)) (B : Fin p→Mask p)
    (Q : Fin p→Fin t→Mask p) (erased : Fin p→Finset (Fin t)) (y : Fin p→Fin t→ℚ) (v : Fin p) :
    Finset (Fin t) :=
  Finset.univ.filter (fun j => j∉erased v ∧
    (y v j < (5 : ℚ)/7*oddsQ M F v (B v) (Q v j) ∨ (7 : ℚ)/5*oddsQ M F v (B v) (Q v j) < y v j))

def explains {p t : ℕ} (M F : Finset (Ed p)) (B : Fin p→Mask p) (Q : Fin p→Fin t→Mask p)
    (erased : Fin p→Finset (Fin t)) (y : Fin p→Fin t→ℚ) (h z : ℕ) : Prop :=
  F⊆M ∧ ∀ v, (erased v).card≤z ∧ (failed M F B Q erased y v).card≤h

theorem recover {p w t : ℕ} (h z : ℕ) (A : Matrix w t) (hA : resilient (2*h+z) A)
    (M : Finset (Ed p)) (C B : Fin p→Mask p) (hMe : ∀ e∈M,e.1<e.2)
    (hC : ∀ v, Shape M v (C v) (B v)) (hB : ∀ v,(B v).card≤w) :
    ∃ Q : Fin p→Fin t→Mask p, (∀ v j,Q v j⊆B v) ∧
      ∃ dec : (Fin p→Finset (Fin t))→(Fin p→Fin t→ℚ)→Finset (Ed p),
      ∀ F erased y, explains M F B Q erased y h z → dec erased y=F := by
  classical
  let E (v : Fin p) := starEmbedding hMe (hC v) (hB v)
  let Q (v : Fin p) (j : Fin t) := probes (E v) (A j)
  have hQ (v : Fin p) (j : Fin t) : Q v j⊆B v := probes_boundary hMe (hC v) (E v) (A j)
  have unique (F G : Finset (Ed p)) (erased : Fin p→Finset (Fin t)) (y : Fin p→Fin t→ℚ)
      (hF : explains M F B Q erased y h z) (hG : explains M G B Q erased y h z) : F=G := by
    by_contra H
    let D := M.filter (fun e => ¬(e∈F ↔ e∈G))
    have hD : D.Nonempty := by
      by_contra! hd
      apply H
      ext e
      by_cases he : e∈M
      · by_contra hDiff
        have hh : e∈D := Finset.mem_filter.mpr ⟨he,hDiff⟩
        rw [hd] at hh
        exact Finset.notMem_empty _ hh
      · simp [show e∉F from fun hf => he (hF.1 hf),show e∉G from fun hg => he (hG.1 hg)]
    let U := D.image Prod.fst
    let v := U.min' (hD.image _)
    obtain ⟨e,he,hv⟩ := Finset.mem_image.mp (Finset.min'_mem U (hD.image _))
    have hv' : e∈star M v := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,hv⟩
    have hEq (a : Ed p) (ha : a∈M) (hl : a.1<v) : a∈F ↔ a∈G := by
      by_contra hn
      have hu : a.1∈U := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha,hn⟩)
      exact not_lt_of_ge (Finset.min'_le _ _ hu) hl
    let x := encode (E v) (fun a => mark F G a.val)
    have hx : (support x).Nonempty := by
      refine ⟨E v ⟨e,hv'⟩,(support_iff ..).mpr ?_⟩
      simpa only [x,encode_apply,mark_iff] using (Finset.mem_filter.mp he).2
    let R := failed M F B Q erased y v ∪ failed M G B Q erased y v
    let V := R ∪ erased v
    have hc : V.card≤2*h+z := by
      have hR : R.card≤h+h := (Finset.card_union_le ..).trans
        (Nat.add_le_add (hF.2 v).2 (hG.2 v).2)
      have hU : V.card≤R.card+(erased v).card := Finset.card_union_le ..
      have hE := (hF.2 v).1
      omega
    have hj : ∃ j∈detected x A, j∉V := by
      by_contra! hn
      exact (not_le_of_gt (hA x hx)) ((Finset.card_le_card hn).trans hc)
    obtain ⟨j,hjd,hjn⟩ := hj
    have hnE : j∉erased v := fun hh => hjn (Finset.mem_union_right _ hh)
    have hnF : j∉failed M F B Q erased y v := fun hh =>
      hjn (Finset.mem_union_left _ (Finset.mem_union_left _ hh))
    have hnG : j∉failed M G B Q erased y v := fun hh =>
      hjn (Finset.mem_union_left _ (Finset.mem_union_right _ hh))
    let S := Q v j
    let f := oddsQ M F v (B v) S
    let g := oddsQ M G v (B v) S
    have hposF : 0<f := odds_pos F S hMe (hC v) (hQ _ _)
    have hposG : 0<g := odds_pos G S hMe (hC v) (hQ _ _)
    have hhF : ¬(y v j < (5 : ℚ)/7*f ∨ (7 : ℚ)/5*f < y v j) :=
      fun hh => hnF (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnE,hh⟩)
    have hhG : ¬(y v j < (5 : ℚ)/7*g ∨ (7 : ℚ)/5*g < y v j) :=
      fun hh => hnG (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnE,hh⟩)
    have heq : f/g=(2 : ℚ)^corr x (A j) := by
      have he₀ := odds_ratio F G S hMe (hC v) (hQ _ _) hEq
      simpa only [S,Q,x,exponent_corr] using he₀
    exact noise_separation f g (y v j) _ hposF hposG ((mem_detected ..).mp hjd) heq
      (le_of_not_gt fun h => hhF (Or.inl h)) (le_of_not_gt fun h => hhF (Or.inr h))
      (le_of_not_gt fun h => hhG (Or.inl h)) (le_of_not_gt fun h => hhG (Or.inr h))
  let dec (erased : Fin p→Finset (Fin t)) (y : Fin p→Fin t→ℚ) :=
    if he : ∃ F, explains M F B Q erased y h z then Classical.choose he else ∅
  refine ⟨Q,hQ,dec,?_⟩
  intro F erased y hF
  have he : ∃ G, explains M G B Q erased y h z := ⟨F,hF⟩
  unfold dec
  rw [dif_pos he]
  exact unique _ _ _ _ (Classical.choose_spec he) hF

theorem prod_original {p : ℕ} (M F : Finset (Ed p)) (hF : F⊆M) (X : Mask p) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (∏ e∈M, weight F X e) =
      ((3^(M.card-F.card) * F.prod (fun e => if (e.1∈X ↔ e.2∈X) then 4 else 2) : ℕ) : ℚ) := by
  try dsimp only
  classical
  have hp : M.filter (fun e => e∈F)=F := by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨hF h,h⟩⟩
  have hn : M.filter (fun e => e∉F)=M\F := by ext e; simp
  unfold weight weightN
  simp only [Nat.cast_ite,Nat.cast_ofNat]
  rw [Finset.prod_ite,hp,hn,Finset.prod_const,Finset.card_sdiff_of_subset hF]
  push_cast
  rw [mul_comm]

theorem count_original {p : ℕ} (M F : Finset (Ed p)) (hF : F⊆M) (v : Fin p) (B S : Mask p) (b : Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    countQ M F v B S b =
      ((Finset.univ.filter (fun X : Mask p => X ∩ B = S ∧ (v∈X ↔ b=true))).sum
        (fun X => 3^(M.card-F.card) * F.prod (fun e => if (e.1∈X ↔ e.2∈X) then 4 else 2)) : ℕ) := by
  try dsimp only
  rw [Nat.cast_sum]
  unfold countQ
  apply Finset.sum_congr
  · ext X
    simp only [slice,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hI,hb⟩
      refine ⟨?_,hb⟩
      ext x
      simpa only [Finset.mem_inter] using Finset.ext_iff.mp hI x
    · rintro ⟨hI,hb⟩
      refine ⟨?_,hb⟩
      ext x
      simpa only [Finset.mem_inter] using Finset.ext_iff.mp hI x
  · intro X _
    exact prod_original M F hF X

theorem odds_original {p : ℕ} (M F : Finset (Ed p)) (hF : F⊆M) (v : Fin p) (B S : Mask p) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let cell (b : Bool) : ℕ := (Finset.univ.filter (fun X : Mask p => X ∩ B = S ∧ (v∈X ↔ b=true))).sum
      (fun X => 3^(M.card-F.card) * F.prod (fun e => if (e.1∈X ↔ e.2∈X) then 4 else 2))
    oddsQ M F v B S = (cell true : ℚ)/(cell false : ℚ) := by
  dsimp only
  unfold oddsQ
  rw [count_original M F hF v B S true,count_original M F hF v B S false]

end PEqualNP.Outside.L_lib_1895_aux

theorem PEqualNP.Outside.L_lib_1895 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p w t h z : Nat),
let d := 2*h+z
  let L : Nat := 2^w
  let zeroes := fun (k : Nat) => if k % 2 = 0 then 2^(w-k) * Nat.choose k (k/2) else 0
  let badMatrices := (Finset.Icc 1 w).sum (fun k =>
  Nat.choose w k * 2^k * (Finset.range (d+1)).sum (fun j =>
    Nat.choose t j * (L-zeroes k)^j * (zeroes k)^(t-j)))
  (badMatrices < L^t ∨ (w+1)*(d+1) ≤ t) →
let V := Fin p
  let Edge := V × V
  let Mask := Finset V
  let edges := (Finset.univ : Finset Edge).filter (fun e => e.1 < e.2)
  ∀ M ⊆ edges, ∀ C B : V → Mask,
(∀ v, v ∈ C v ∧ (∀ u ∈ C v, u ≤ v) ∧ (∀ u ∈ B v, v < u) ∧ (B v).card ≤ w ∧
  ∀ e ∈ M, (e.1 ∈ C v → e.2 ∈ C v ∪ B v) ∧ (e.2 ∈ C v → e.1 ∈ C v ∪ B v)) →
let mass : Finset Edge → Mask → Nat := fun F X =>
  3^(M.card-F.card) * F.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then 4 else 2)
  let cell : Finset Edge → V → Mask → Bool → Nat := fun F v S b =>
  (Finset.univ.filter (fun X : Mask => X ∩ B v = S ∧ (v ∈ X ↔ b = true))).sum (mass F)
  let odds : Finset Edge → V → Mask → ℚ := fun F v S =>
  (cell F v S true : ℚ) / (cell F v S false : ℚ)
  ∃ Q : V → Fin t → Mask, (∀ v j, Q v j ⊆ B v) ∧
∃ recover : (V → Finset (Fin t)) → (V → Fin t → ℚ) → Finset Edge,
∀ F ⊆ M, ∀ (erased : V → Finset (Fin t)) (y : V → Fin t → ℚ),
(∀ v, (erased v).card ≤ z ∧
  (Finset.univ.filter (fun j => j ∉ erased v ∧
    (y v j < (5 : ℚ)/7 * odds F v (Q v j) ∨ (7 : ℚ)/5 * odds F v (Q v j) < y v j))).card ≤ h) →
recover erased y = F := by
  intro p w t h z
  try dsimp only
  intro H
  try dsimp only
  intro M hM C B hShape
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hZ (k : ℕ) : PEqualNP.Outside.L_lib_1895_aux.zeroRows w k =
      if k%2=0 then 2^(w-k)*Nat.choose k (k/2) else 0 := by
    by_cases hh : k%2=0 <;> simp [PEqualNP.Outside.L_lib_1895_aux.zeroRows,hh]
  have hB : PEqualNP.Outside.L_lib_1895_aux.boundBad w t (2*h+z) =
      (Finset.Icc 1 w).sum (fun k => Nat.choose w k * 2^k *
        (Finset.range (2*h+z+1)).sum (fun j =>
          Nat.choose t j * (2^w-(if k%2=0 then 2^(w-k)*Nat.choose k (k/2) else 0))^j *
          (if k%2=0 then 2^(w-k)*Nat.choose k (k/2) else 0)^(t-j))) := by
    simp only [PEqualNP.Outside.L_lib_1895_aux.boundBad,PEqualNP.Outside.L_lib_1895_aux.onePatternBad,hZ]
  obtain ⟨A,hA⟩ : ∃ A : PEqualNP.Outside.L_lib_1895_aux.Matrix w t,
      PEqualNP.Outside.L_lib_1895_aux.resilient (2*h+z) A := by
    rcases H with H|H
    · exact PEqualNP.Outside.L_lib_1895_aux.randomized w t _ (hB ▸ H)
    · exact PEqualNP.Outside.L_lib_1895_aux.deterministic w t _ H
  have hO (e : PEqualNP.Outside.L_lib_1895_aux.Ed p) (he : e∈M) : e.1<e.2 :=
    (Finset.mem_filter.mp (hM he)).2
  have hS (v : Fin p) : PEqualNP.Outside.L_lib_1895_aux.Shape M v (C v) (B v) := by
    obtain ⟨h0,h1,h2,_,h4⟩ := hShape v
    refine ⟨h0,h1,h2,?_⟩
    intro e he
    simpa only [Finset.mem_union] using h4 e he
  obtain ⟨Q,hQ,R,hR⟩ := PEqualNP.Outside.L_lib_1895_aux.recover h z A hA M C B hO hS
    (fun v => (hShape v).2.2.2.1)
  refine ⟨Q,hQ,R,?_⟩
  intro F hF erased y hobs
  apply hR
  refine ⟨hF,fun v => ⟨(hobs v).1,?_⟩⟩
  let cell (j : Fin t) (b : Bool) : ℕ :=
    (Finset.univ.filter (fun X : Finset (Fin p) => X ∩ B v = Q v j ∧ (v∈X ↔ b=true))).sum
      (fun X => 3^(M.card-F.card)*F.prod (fun e => if (e.1∈X ↔ e.2∈X) then 4 else 2))
  let odds (j : Fin t) : ℚ := (cell j true : ℚ)/(cell j false : ℚ)
  have hO' (j : Fin t) :
      PEqualNP.Outside.L_lib_1895_aux.oddsQ M F v (B v) (Q v j)=odds j :=
    PEqualNP.Outside.L_lib_1895_aux.odds_original M F hF v (B v) (Q v j)
  have hE : PEqualNP.Outside.L_lib_1895_aux.failed M F B Q erased y v =
      Finset.univ.filter (fun j => j∉erased v ∧
        (y v j < (5 : ℚ)/7*odds j ∨ (7 : ℚ)/5*odds j < y v j)) := by
    ext j
    simp only [PEqualNP.Outside.L_lib_1895_aux.failed,Finset.mem_filter,Finset.mem_univ,true_and,hO']
  rw [hE]
  exact (hobs v).2
