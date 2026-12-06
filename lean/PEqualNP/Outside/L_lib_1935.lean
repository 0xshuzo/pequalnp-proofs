import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1935_aux

abbrev Bits (m : ℕ) := Fin m → Bool
abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)
abbrev Hidden (m : ℕ) := Perm m × Bits m
abbrev Probe (m : ℕ) := (Fin m → Fin 4) × (Fin m → Fin 4)

def fits (a : Fin 4) (v : Bool) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  a=3 ∨ a=(if v then 1 else 2)

noncomputable def flipped (b v : Bool) : Bool :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if b then !v else v

noncomputable def ans {m : ℕ} (x : Hidden m) (p : Probe m) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter (fun s : Bits m => ∀ i, fits (p.1 i) (s i) ∧
    fits (p.2 (x.1 i)) (flipped (x.2 i) (s i)))).card

noncomputable def pins {m : ℕ} (p : Fin m → Fin 4) : Finset (Fin m) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun i => p i≠3)

noncomputable def width {m : ℕ} (p : Probe m) : ℕ := (pins p.1).card+(pins p.2).card

def valid {m : ℕ} (p : Probe m) : Prop := ∀ i, p.1 i≠0 ∧ p.2 i≠0

def cell {m : ℕ} (p : Probe m) : Prop :=
  width p=m ∧ valid p ∧ ((pins p.1).card=1 ∨ (pins p.1).card+1=m)

def recovers {m q : ℕ} (bank : Fin q → Probe m) : Prop :=
  (∀ j, width (bank j) ≤ m) ∧ ∀ x y : Hidden m,
    (∀ j, ans x (bank j)%2=ans y (bank j)%2) → x.1=y.1

def ordinary (a : Fin 4) (v : Bool) : Prop := a=3 ∨ a=(if v then 1 else 2)

instance (a : Fin 4) (v : Bool) : Decidable (ordinary a v) := by unfold ordinary; infer_instance

def options (a b : Fin 4) (s : Bool) : Finset Bool :=
  Finset.univ.filter (fun v => ordinary a v ∧ ordinary b (if s then !v else v))

def pin (a : Fin 4) : ℕ := if a=3 then 0 else 1

lemma local_table : ∀ a b : Fin 4, ∀ s : Bool,
    ((options a b s).card=1 → a≠0 ∧ b≠0 ∧ 1≤pin a+pin b) ∧
      (a≠0 → b≠0 → pin a+pin b=1 → (options a b s).card=1) := by
  decide

lemma ordinary_iff (a : Fin 4) (v : Bool) : ordinary a v ↔ fits a v := by
  cases v <;> simp [ordinary,fits]

lemma config_iff (a b : Fin 4) (s v : Bool) :
    v∈options a b s ↔ fits a v ∧ fits b (flipped s v) := by
  cases s <;> simp [options,ordinary_iff,flipped]

lemma answer_prod {m : ℕ} (x : Hidden m) (p : Probe m) :
    ans x p = ∏ i : Fin m, (options (p.1 i) (p.2 (x.1 i)) (x.2 i)).card := by
  classical
  let F (i : Fin m) := options (p.1 i) (p.2 (x.1 i)) (x.2 i)
  let S : Finset (Bits m) :=
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    Finset.univ.filter (fun v => ∀ i, fits (p.1 i) (v i) ∧ fits (p.2 (x.1 i)) (flipped (x.2 i) (v i)))
  have hs (v : Bits m) : v∈S ↔ ∀ i, v i∈F i := by simp [S,F,config_iff]
  let E : ↥S ≃ ∀ i : Fin m, ↥(F i) :=
    ⟨fun v i => ⟨v.val i,(hs v.val).mp v.property i⟩,
      fun v => ⟨fun i => (v i).val,(hs _).mpr fun i => (v i).property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have hc := Fintype.card_congr E
  change S.card=_
  simpa only [Fintype.card_coe,Fintype.card_pi,F] using hc

lemma odd_options {m : ℕ} (x : Hidden m) (p : Probe m) :
    ans x p%2=1 ↔ ∀ i, (options (p.1 i) (p.2 (x.1 i)) (x.2 i)).card=1 := by
  rw [answer_prod]
  let t (i : Fin m) := (options (p.1 i) (p.2 (x.1 i)) (x.2 i)).card
  change (∏ i, t i)%2=1 ↔ ∀ i,t i=1
  constructor
  · intro h i
    have hi : t i≤2 := by
      have ht := Finset.card_le_univ (s := options (p.1 i) (p.2 (x.1 i)) (x.2 i))
      simpa only [Fintype.card_bool] using ht
    have hh : (∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, t j)*t i=(∏ j, t j) :=
      Finset.prod_erase_mul Finset.univ t (Finset.mem_univ _)
    rw [← hh,Nat.mul_mod] at h
    by_contra ht
    have he : t i%2=0 := by omega
    simp [he] at h
  · intro h
    simp [h]

lemma width_sum {m : ℕ} (p : Probe m) (π : Perm m) :
    width p=∑ i, (pin (p.1 i)+pin (p.2 (π i))) := by
  have h (f : Fin m → Fin 4) : (pins f).card=∑ i, pin (f i) := by
    have he (i : Fin m) : pin (f i) = if f i≠3 then 1 else 0 := by
      by_cases hi : f i=3 <;> simp [pin,hi]
    simp only [he]
    rw [← Finset.sum_filter]
    simp [pins]
  unfold width
  rw [h,h,Finset.sum_add_distrib,Equiv.sum_comp π (fun i => pin (p.2 i))]

lemma width_from_unit {m : ℕ} (p : Probe m) (π : Perm m)
    (h : ∀ i, pin (p.1 i)+pin (p.2 (π i))=1) : width p=m := by
  rw [width_sum p π]
  simp [h]

lemma parity_iff {m : ℕ} (x : Hidden m) (p : Probe m) (hw : width p ≤ m) :
    ans x p%2=1 ↔
      width p=m ∧ valid p ∧ ∀ i, p.1 i≠3 ↔ p.2 (x.1 i)=3 := by
  have pin_iff (a b : Fin 4) : pin a+pin b=1 ↔ (a≠3 ↔ b=3) := by
    by_cases h₁ : a=3 <;> by_cases h₂ : b=3 <;> simp [pin,h₁,h₂]
  rw [odd_options]
  constructor
  · intro h
    have facts (i : Fin m) := (local_table (p.1 i) (p.2 (x.1 i)) (x.2 i)).1 (h i)
    have hv : valid p := by
      intro i
      refine ⟨(facts i).1,?_⟩
      simpa using (facts (x.1.symm i)).2.1
    let t (i : Fin m) := pin (p.1 i)+pin (p.2 (x.1 i))
    have hh (i : Fin m) : 1≤t i := (facts i).2.2
    have he (i : Fin m) : t i=1 := by
      by_contra hn
      have hi : 1<t i := lt_of_le_of_ne (hh i) (Ne.symm hn)
      have hu : (∑ j : Fin m, (1:ℕ)) < ∑ j : Fin m, t j :=
        Finset.sum_lt_sum (fun j _ => hh j) ⟨i,Finset.mem_univ _,hi⟩
      change (∑ j : Fin m, (1:ℕ)) < _ at hu
      rw [← width_sum p x.1] at hu
      simp at hu
      omega
    exact ⟨width_from_unit p x.1 he,hv,fun i => (pin_iff _ _).mp (he i)⟩
  · rintro ⟨_,hv,h⟩ i
    exact (local_table _ _ _).2 (hv i).1 (hv (x.1 i)).2 ((pin_iff _ _).2 (h i))

open Classical in
lemma pairing_count {m : ℕ} (A B : Finset (Fin m)) (hCard : A.card=B.card) :
    ((Finset.univ : Finset (Perm m)).filter (fun π => ∀ i, i∈A ↔ π i∈B)).card =
      A.card.factorial*(m-A.card).factorial := by
  let S : Finset (Perm m) := Finset.univ.filter (fun π => ∀ i, i∈A ↔ π i∈B)
  let p (i : Fin m) := i∈A
  let q (i : Fin m) := i∈B
  let E₀ : {i // p i} ⊕ {i // ¬p i} ≃ Fin m := Equiv.sumCompl p
  let E₁ : {i // q i} ⊕ {i // ¬q i} ≃ Fin m := Equiv.sumCompl q
  let X := ({i // p i} ≃ {i // q i}) × ({i // ¬p i} ≃ {i // ¬q i})
  let make (e : X) : Perm m := E₀.symm.trans ((Equiv.sumCongr e.1 e.2).trans E₁)
  have good (e : X) (i : Fin m) : i∈A ↔ make e i∈B := by
    by_cases hi : p i
    · have he : E₀.symm i=Sum.inl ⟨i,hi⟩ := Equiv.sumCompl_symm_apply_of_pos hi
      have ht : make e i=(e.1 ⟨i,hi⟩).val := by simp [make,he,E₁]
      exact ⟨fun _ => ht.symm ▸ (e.1 ⟨i,hi⟩).property,fun _ => hi⟩
    · have he : E₀.symm i=Sum.inr ⟨i,hi⟩ := Equiv.sumCompl_symm_apply_of_neg hi
      have ht : make e i=(e.2 ⟨i,hi⟩).val := by simp [make,he,E₁]
      exact ⟨fun h => (hi h).elim,fun h => ((e.2 ⟨i,hi⟩).property (ht ▸ h)).elim⟩
  have agree (π : ↥S) (i : Fin m) : i∈A ↔ π.val i∈B := by
    have hp : π.val∈Finset.univ.filter (fun π : Perm m => ∀ i, i∈A ↔ π i∈B) := π.property
    exact (Finset.mem_filter.mp hp).2 i
  let project (π : ↥S) : X :=
    (π.val.subtypeEquiv (agree π),π.val.subtypeEquiv (fun i => not_congr (agree π i)))
  let e : X ≃ ↥S := {
    toFun := fun a => ⟨make a,by
      change make a ∈ Finset.univ.filter (fun π : Perm m => ∀ i, i∈A ↔ π i∈B)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,good a⟩⟩
    invFun := project
    left_inv := fun z => by
      apply Prod.ext
      · apply Equiv.ext
        intro i
        apply Subtype.ext
        have he : E₀.symm i.val=Sum.inl i := Equiv.sumCompl_symm_apply_pos i
        simp [project,make,he,E₁]
      · apply Equiv.ext
        intro i
        apply Subtype.ext
        have he : E₀.symm i.val=Sum.inr i := Equiv.sumCompl_symm_apply_neg i
        simp [project,make,he,E₁]
    right_inv := fun π => by
      apply Subtype.ext
      apply Equiv.ext
      intro i
      by_cases hp : p i
      · have he : E₀.symm i=Sum.inl ⟨i,hp⟩ := Equiv.sumCompl_symm_apply_of_pos hp
        simp [make,project,he,E₁]
      · have he : E₀.symm i=Sum.inr ⟨i,hp⟩ := Equiv.sumCompl_symm_apply_of_neg hp
        simp [make,project,he,E₁] }
  have hA : Fintype.card {i // p i}=A.card := Fintype.card_coe _
  have hB : Fintype.card {i // q i}=A.card := (Fintype.card_coe _).trans hCard.symm
  have ha : Fintype.card {i // ¬p i}=m-A.card := by
    rw [Fintype.card_subtype_compl,Fintype.card_fin,hA]
  have hb : Fintype.card {i // ¬q i}=m-A.card := by
    rw [Fintype.card_subtype_compl,Fintype.card_fin,hB]
  let ea : ({i // p i} ≃ {i // q i}) ≃ Perm A.card :=
    Equiv.equivCongr (Fintype.equivFinOfCardEq hA) (Fintype.equivFinOfCardEq hB)
  let eb : ({i // ¬p i} ≃ {i // ¬q i}) ≃ Perm (m-A.card) :=
    Equiv.equivCongr (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb)
  have hc := Fintype.card_congr (e.symm.trans (Equiv.prodCongr ea eb))
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_perm,Fintype.card_fin] using hc

def yesSet {A : Type} [Fintype A] (f : A → Bool) : Finset A :=
  Finset.univ.filter (fun a => f a=true)

noncomputable def freq {A : Type} [Fintype A] (f : A → Bool) : ℝ :=
  (yesSet f).card / (Fintype.card A : ℝ)

noncomputable def mass (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

lemma freq_mem {A : Type} [Fintype A] (f : A → Bool) (h : 0<Fintype.card A) :
    freq f ∈ Set.Icc (0:ℝ) 1 := by
  have hN : (0:ℝ)<Fintype.card A := by exact_mod_cast h
  exact ⟨div_nonneg (by positivity) hN.le,(div_le_one hN).2 (by exact_mod_cast Finset.card_le_univ (s := yesSet f))⟩

lemma mass_pos {A : Type} [Fintype A] (f : A → Bool) (h : 0<Fintype.card A) (a : A) :
    0 < mass (freq f) (f a) := by
  have hN : (0:ℝ)<Fintype.card A := by exact_mod_cast h
  cases ha : f a
  · have hlt : (yesSet f).card<Fintype.card A := by
      rw [← Finset.card_univ]
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,fun he => ?_⟩
      have hh : a∈yesSet f := he.symm ▸ Finset.mem_univ a
      simp [yesSet,ha] at hh
    have hp : freq f<1 := (div_lt_one hN).2 (by exact_mod_cast hlt)
    simpa [mass,ha] using sub_pos.mpr hp
  · have hc : 0<(yesSet f).card := Finset.card_pos.mpr ⟨a,by simp [yesSet,ha]⟩
    simp only [ha,mass,ite_true]
    exact div_pos (by exact_mod_cast hc) hN

lemma mean_log {A : Type} [Fintype A] (f : A → Bool) (h : 0<Fintype.card A) :
    (∑ a : A, Real.log (mass (freq f) (f a))) = -(Fintype.card A:ℝ)*Real.binEntropy (freq f) := by
  classical
  let S := yesSet f
  let T := Finset.univ.filter (fun a : A => ¬f a=true)
  let N : ℝ := Fintype.card A
  let p := freq f
  have hN : 0<N := by
    change (0:ℝ)<Fintype.card A
    exact_mod_cast h
  have hST : S.card+T.card=Fintype.card A := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not (fun a : A => f a=true) (s := Finset.univ)
  have hS : (S.card:ℝ)=N*p := by
    dsimp [N,p,freq,S]
    field_simp [hN.ne']
  have hT : (T.card:ℝ)=N*(1-p) := by
    have hh : (S.card:ℝ)+(T.card:ℝ)=N := by
      change (S.card:ℝ)+(T.card:ℝ)=(Fintype.card A:ℝ)
      exact_mod_cast hST
    rw [hS] at hh
    linarith
  have split : (∑ a : A, Real.log (mass p (f a))) =
      (∑ a∈S, Real.log (mass p (f a)))+(∑ a∈T,Real.log (mass p (f a))) :=
    (Finset.sum_filter_add_sum_filter_not _ (fun a : A => f a=true) _).symm
  change (∑ a : A, Real.log (mass p (f a))) = -N*Real.binEntropy p
  rw [split]
  have ht : (∑ a∈S, Real.log (mass p (f a))) = (S.card:ℝ)*Real.log p := by
    calc
      _ = ∑ _a∈S, Real.log p := Finset.sum_congr rfl (fun a ha => by
        have he : f a=true := (Finset.mem_filter.mp ha).2
        simp [mass,he])
      _ = _ := by simp [nsmul_eq_mul]
  have hf : (∑ a∈T, Real.log (mass p (f a))) = (T.card:ℝ)*Real.log (1-p) := by
    calc
      _ = ∑ _a∈T, Real.log (1-p) := Finset.sum_congr rfl (fun a ha => by
        have he : ¬f a=true := (Finset.mem_filter.mp ha).2
        simp [mass,he])
      _ = _ := by simp [nsmul_eq_mul]
  rw [ht,hf,hS,hT,Real.binEntropy,Real.log_inv,Real.log_inv]
  ring

lemma entropy_lower {A : Type} [Fintype A] {q : ℕ} (code : A → Bits q)
    (hc : Function.Injective code) (hn : 0<Fintype.card A) :
    Real.log (Fintype.card A : ℝ) ≤ ∑ i : Fin q, Real.binEntropy (freq (fun a => code a i)) := by
  classical
  let N : ℝ := Fintype.card A
  have hN : 0<N := by
    change (0:ℝ)<Fintype.card A
    exact_mod_cast hn
  let p (i : Fin q) := freq (fun a => code a i)
  let P (x : Bits q) := ∏ i : Fin q, mass (p i) (x i)
  have hp (i : Fin q) := freq_mem (fun a => code a i) hn
  have pnonneg (x : Bits q) : 0≤P x := Finset.prod_nonneg (fun i _ => by
    cases h : x i
    · simpa [mass,h] using sub_nonneg.mpr (hp i).2
    · simpa [mass,h] using (hp i).1)
  have ppos (a : A) : 0<P (code a) :=
    Finset.prod_pos (fun i _ => mass_pos (fun a => code a i) hn a)
  have hNorm : (∑ x : Bits q, P x)=1 := by
    unfold P
    rw [← Fintype.prod_sum (fun (i : Fin q) (b : Bool) => mass (p i) b)]
    have hm (i : Fin q) : (∑ b : Bool, mass (p i) b)=1 := by
      rw [Fintype.univ_bool,Finset.sum_insert (by simp),Finset.sum_singleton]
      simp [mass]
    simp only [hm,Finset.prod_const_one]
  have hSum : (∑ a : A, P (code a)) ≤ 1 := calc
    _ = ∑ x∈(Finset.univ : Finset A).image code, P x :=
      (Finset.sum_image (fun _ _ _ _ h => hc h)).symm
    _ ≤ ∑ x : Bits q, P x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => pnonneg x)
    _ = _ := hNorm
  have logUpper : (∑ a : A, Real.log (N*P (code a))) ≤ 0 := calc
    _ ≤ ∑ a : A, (N*P (code a)-1) := Finset.sum_le_sum (fun a _ =>
      Real.log_le_sub_one_of_pos (mul_pos hN (ppos a)))
    _ = N*(∑ a : A, P (code a))-N := by rw [Finset.sum_sub_distrib,← Finset.mul_sum]; simp [N]
    _ ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left hSum hN.le]
  have per (a : A) : Real.log (N*P (code a)) =
      Real.log N + ∑ i : Fin q, Real.log (mass (p i) (code a i)) := by
    rw [Real.log_mul hN.ne' (ppos a).ne']
    congr 1
    exact Real.log_prod (fun i _ => (mass_pos (fun a => code a i) hn a).ne')
  have hlog : (∑ a : A, Real.log (N*P (code a))) =
      N*Real.log N + (-N)*(∑ i : Fin q, Real.binEntropy (p i)) := calc
    _ = ∑ a : A, (Real.log N + ∑ i : Fin q, Real.log (mass (p i) (code a i))) :=
      Finset.sum_congr rfl (fun a _ => per a)
    _ = N*Real.log N+∑ i : Fin q, ∑ a : A, Real.log (mass (p i) (code a i)) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · simp [N,nsmul_eq_mul]
      · exact Finset.sum_comm
    _ = _ := by
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => mean_log (fun a => code a i) hn)
  rw [hlog] at logUpper
  have hd : N*Real.log N ≤ N*(∑ i : Fin q, Real.binEntropy (p i)) := by linarith
  exact le_of_mul_le_mul_left hd hN

noncomputable def hEnt (k : ℕ) : ℝ :=
  Real.log (k:ℝ) - ((k-1:ℕ):ℝ)/(k:ℝ)*Real.log ((k-1:ℕ):ℝ)

lemma entropy_inverse (k : ℕ) (hk : 1≤k) : Real.binEntropy (1/(k:ℝ)) = hEnt k := by
  by_cases h : k=1
  · subst k; norm_num [hEnt]
  · have hk' : (1:ℝ)<k := by exact_mod_cast (show 1<k by omega)
    have hk0 : (0:ℝ)<k := by linarith
    have ht : ((k-1:ℕ):ℝ)=(k:ℝ)-1 := by rw [Nat.cast_sub hk,Nat.cast_one]
    have he : 1-(1/(k:ℝ))=((k:ℝ)-1)/(k:ℝ) := by field_simp
    have hz : (k:ℝ)-1≠0 := by linarith
    unfold hEnt Real.binEntropy
    rw [one_div,inv_inv,← one_div,he,Real.log_inv,Real.log_div hz hk0.ne',ht]
    field_simp
    ring

lemma entropy_nonneg (k : ℕ) (hk : 1≤k) : 0≤hEnt k := by
  rw [← entropy_inverse k hk]
  apply Real.binEntropy_nonneg (by positivity)
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast hk

lemma entropy_mono {j k : ℕ} (hj : 2≤j) (hk : j ≤ k) : hEnt k≤hEnt j := by
  rw [← entropy_inverse _ (by omega : 1≤k),← entropy_inverse _ (by omega : 1≤j)]
  have invBound (j : ℕ) (hj : 2≤j) : 1/(j:ℝ) ∈ Set.Icc 0 2⁻¹ := by
    refine ⟨by positivity,?_⟩
    simpa only [one_div] using
      one_div_le_one_div_of_le (by norm_num : 0 < (2:ℝ)) (by exact_mod_cast hj : (2:ℝ) ≤ j)
  apply Real.binEntropy_strictMonoOn.monotoneOn (invBound k (hj.trans hk)) (invBound j hj)
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk)

lemma entropy_ceiling {k : ℕ} (hk : 2≤k) : hEnt k ≤ (Real.log (k:ℝ)+1)/(k:ℝ) := by
  have hk1 : (1:ℝ)<k := by exact_mod_cast (show 1<k by omega)
  have hk0 : (0:ℝ)<k := by linarith
  have h' : 0<(k:ℝ)-1 := by linarith
  have hsub : ((k-1:ℕ):ℝ)=(k:ℝ)-1 := by exact_mod_cast Nat.cast_sub (by omega : 1≤k)
  have he : hEnt k = Real.log (k:ℝ)/(k:ℝ) + ((k:ℝ)-1)/(k:ℝ)*Real.log ((k:ℝ)/((k:ℝ)-1)) := by
    rw [hEnt,hsub,Real.log_div hk0.ne' h'.ne']
    field_simp
    ring
  have hlog := Real.log_le_sub_one_of_pos (div_pos hk0 h')
  rw [he]
  have hh := mul_le_mul_of_nonneg_left hlog (div_nonneg h'.le hk0.le)
  have he' : ((k:ℝ)-1)/(k:ℝ)*((k:ℝ)/((k:ℝ)-1)-1)=1/(k:ℝ) := by
    field_simp
    ring
  rw [he'] at hh
  rw [add_div]
  linarith

lemma choose_middle {m u : ℕ} (hu : 2 ≤ u) (hv : u+2 ≤ m) : m.choose 2 ≤ m.choose u := by
  have mono (k : ℕ) (h : 2 ≤ k) (h' : k ≤ m/2) : m.choose 2 ≤ m.choose k := by
    induction k,h using Nat.le_induction with
    | base => rfl
    | succ j h ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h : u ≤ m/2
  · exact mono u hu h
  · rw [← Nat.choose_symm (by omega : u ≤ m)]
    exact mono (m-u) (by omega) (by omega)

noncomputable def bitReport {m : ℕ} (p : Probe m) (π : Perm m) : Bool :=
  decide (ans (π,fun _ => false) p % 2 = 1)

lemma frequency_valid {m : ℕ} (p : Probe m) (hW : width p=m) (hV : valid p) :
    freq (bitReport p) = 1/(m.choose (pins p.1).card : ℝ) := by
  classical
  let A := pins p.1
  let B := Finset.univ \ pins p.2
  have hA (i : Fin m) : i∈A ↔ p.1 i≠3 := by simp [A,pins]
  have hB (i : Fin m) : i∈B ↔ p.2 i=3 := by simp [B,pins]
  have hCard : A.card=B.card := by
    change A.card= (Finset.univ \ pins p.2).card
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    change A.card+(pins p.2).card=m at hW
    omega
  have hSet : yesSet (bitReport p) = Finset.univ.filter (fun π : Perm m => ∀ i, i∈A ↔ π i∈B) := by
    ext π
    simp only [yesSet,Finset.mem_filter,Finset.mem_univ,true_and,bitReport,decide_eq_true_eq]
    rw [parity_iff _ _ hW.le]
    simp only [hW,hV,true_and,hA,hB]
  unfold freq
  rw [hSet,pairing_count A B hCard,Fintype.card_perm,Fintype.card_fin]
  change ((A.card.factorial*((m-A.card).factorial):ℕ):ℝ)/(m.factorial:ℝ) =
    1/(m.choose A.card:ℝ)
  have ha : A.card ≤ m := by simpa using Finset.card_le_univ (s := A)
  have H : (m.choose A.card:ℝ) * (A.card.factorial:ℝ) * ((m-A.card).factorial:ℝ) =
      (m.factorial:ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha
  have hN : (m.factorial:ℝ)≠0 := by positivity
  have hc : (m.choose A.card:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos ha)
  push_cast
  field_simp
  nlinarith

open Classical in
lemma probe_entropy {m : ℕ} (p : Probe m) (hm : 2 ≤ m) (hw : width p ≤ m) :
    Real.binEntropy (freq (bitReport p)) ≤ if cell p then hEnt m else hEnt (m.choose 2) := by
  classical
  have hm₂ : 1 ≤ m.choose 2 := Nat.choose_pos hm
  by_cases h : width p=m ∧ valid p
  · let u := (pins p.1).card
    have hu : u ≤ m := by simpa [u] using Finset.card_le_univ (s := pins p.1)
    rw [frequency_valid p h.1 h.2,entropy_inverse _ (Nat.choose_pos hu)]
    by_cases hc : cell p
    · rw [if_pos hc]
      rcases hc.2.2 with he|he
      · change u=1 at he
        rw [he,Nat.choose_one_right]
      · change u+1=m at he
        have h' : m-u=1 := by omega
        rw [← Nat.choose_symm hu,h',Nat.choose_one_right]
    · rw [if_neg hc]
      by_cases hu₀ : u=0
      · rw [hu₀,Nat.choose_zero_right]
        have hz : hEnt 1 = 0 := by simp [hEnt]
        rw [hz]
        exact entropy_nonneg _ hm₂
      · by_cases hu₁ : u=m
        · rw [hu₁,Nat.choose_self]
          have hz : hEnt 1 = 0 := by simp [hEnt]
          rw [hz]
          exact entropy_nonneg _ hm₂
        · have hr : ¬(u=1 ∨ u+1=m) := fun he => hc ⟨h.1,h.2,he⟩
          have hsmall : m.choose 2 ≥ 2 := by
            apply (show 2≤Nat.choose 3 2 by decide).trans
            exact Nat.choose_le_choose _ (by omega)
          exact entropy_mono hsmall (choose_middle (by omega : 2≤u) (by omega))
  · have hzero : ∀ π, bitReport p π=false := by
      intro π
      apply decide_eq_false
      intro hAns
      have he := (parity_iff (π,fun _ => false) p hw).1 hAns
      exact h ⟨he.1,he.2.1⟩
    have hc : ¬cell p := fun he => h ⟨he.1,he.2.1⟩
    simp [hc,freq,yesSet,hzero]
    exact entropy_nonneg _ hm₂

noncomputable def selected {m q : ℕ} (bank : Fin q → Probe m) : Finset (Fin q) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun j => cell (bank j))

set_option maxHeartbeats 1200000 in
lemma entropy_bank {m q : ℕ} (hm : 2 ≤ m) (bank : Fin q → Probe m) (h : recovers bank) :
    let s := (selected bank).card
    Real.log (m.factorial : ℝ) ≤ (s:ℝ)*hEnt m+((q-s:ℕ):ℝ)*hEnt (m.choose 2) := by
  classical
  let code (π : Perm m) : Bits q := fun j => bitReport (bank j) π
  have hi : Function.Injective code := by
    intro π σ he
    apply h.2 (π,fun _ => false) (σ,fun _ => false)
    intro j
    have hh := congrFun he j
    by_cases ha : ans (π,fun _ => false) (bank j)%2=1 <;>
      by_cases hb : ans (σ,fun _ => false) (bank j)%2=1 <;>
      simp [code,bitReport,ha,hb] at hh <;> omega
  have hCard : Fintype.card (Perm m)=m.factorial := by
    rw [Fintype.card_perm,Fintype.card_fin]
  have hl := entropy_lower code hi (hCard.symm ▸ Nat.factorial_pos m)
  rw [hCard] at hl
  let S := selected bank
  let T := Finset.univ.filter (fun j : Fin q => ¬cell (bank j))
  have hT : T.card=q-S.card := by
    have hh := Finset.card_filter_add_card_filter_not (fun j : Fin q => cell (bank j)) (s := Finset.univ)
    have hQT : S.card+T.card=q := by simpa only [S,selected,T,Finset.card_univ,Fintype.card_fin] using hh
    omega
  dsimp only
  apply hl.trans
  calc
    (∑ j : Fin q, Real.binEntropy (freq (fun π => code π j))) ≤
      ∑ j : Fin q, if cell (bank j) then hEnt m else hEnt (m.choose 2) :=
      Finset.sum_le_sum (fun j _ => probe_entropy (bank j) hm (h.1 j))
    _ = (∑ j∈S, if cell (bank j) then hEnt m else hEnt (m.choose 2)) +
          (∑ j∈T, if cell (bank j) then hEnt m else hEnt (m.choose 2)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ = (S.card:ℝ)*hEnt m+((q-S.card:ℕ):ℝ)*hEnt (m.choose 2) := by
      have hS : (∑ j∈S, if cell (bank j) then hEnt m else hEnt (m.choose 2)) =
          (S.card:ℝ)*hEnt m := calc
        _ = ∑ _j∈S, hEnt m := Finset.sum_congr rfl (fun j hj =>
          if_pos (show cell (bank j) from (Finset.mem_filter.mp hj).2))
        _ = _ := by simp [nsmul_eq_mul]
      have hT' : (∑ j∈T, if cell (bank j) then hEnt m else hEnt (m.choose 2)) =
          (T.card:ℝ)*hEnt (m.choose 2) := calc
        _ = ∑ _j∈T, hEnt (m.choose 2) := Finset.sum_congr rfl (fun j hj =>
          if_neg (show ¬cell (bank j) from (Finset.mem_filter.mp hj).2))
        _ = _ := by simp [nsmul_eq_mul]
      rw [hS,hT',hT]

lemma quantitative {m q s : ℕ} (hm : 2 ≤ m) (hs : s ≤ q) (hq : q ≤ m^2)
    (h : Real.log (m.factorial:ℝ) ≤ (s:ℝ)*hEnt m + ((q-s:ℕ):ℝ)*hEnt (m.choose 2)) :
    (m^2-s)*(1+Nat.clog 2 m) ≤ 30*m^2 := by
  by_cases hsmall : m ≤ 8
  · have hk : Nat.clog 2 m ≤ 3 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by simpa using hsmall)
    exact (Nat.mul_le_mul (Nat.sub_le _ _) (show 1+Nat.clog 2 m≤30 by omega)).trans_eq (Nat.mul_comm _ _)
  let M : ℝ := m
  let L : ℝ := Real.log M
  let x : ℝ := (m^2-s:ℕ)
  let C : ℕ := m.choose 2
  have hM : 9 ≤ M := by
    change (9:ℝ) ≤ (m:ℝ)
    exact_mod_cast (show 9 ≤ m by omega)
  have hM0 : 0 < M := by linarith
  have hL : 0≤L := Real.log_nonneg (by linarith)
  have hC : 2≤C := (show 2≤Nat.choose 3 2 by decide).trans (Nat.choose_le_choose _ (by omega))
  have hC0 : (0:ℝ)<C := by exact_mod_cast (show 0<C by omega)
  have hC_eq : (C:ℝ)*2=M*(M-1) := by
    have h := Nat.choose_succ_right_eq m 1
    simp only [Nat.choose_one_right] at h
    have hc : C*2=m*(m-1) := by simpa only [C,Nat.mul_comm] using h
    have hq : (C:ℝ)*2=(m:ℝ)*((m-1:ℕ):ℝ) := by exact_mod_cast hc
    rw [Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_one] at hq
    exact hq
  have hC' : (C:ℝ) ≤ M^2 := by nlinarith
  have hlogC : Real.log (C:ℝ) ≤ 2*L := by
    apply (Real.log_le_log hC0 hC').trans_eq
    simp [L,Real.log_pow]
  have hDiv : hEnt C*(C:ℝ) ≤ Real.log (C:ℝ)+1 :=
    (le_div_iff₀ hC0).mp (entropy_ceiling hC)
  let R := (L+1)/M
  have hcBound : hEnt C ≤ R/2 := by
    apply (le_div_iff₀ (by norm_num : 0 < (2:ℝ))).mpr
    change hEnt C*2 ≤ (L+1)/M
    apply (le_div_iff₀ hM0).mpr
    apply le_of_mul_le_mul_right _ hC0
    calc
      _ = (2*M)*(hEnt C*(C:ℝ)) := by ring
      _ ≤ (2*M)*(2*L+1) := mul_le_mul_of_nonneg_left (hDiv.trans (by linarith)) (by positivity)
      _ = M*(4*L+2) := by ring
      _ ≤ M*((M-1)/2*(L+1)) := by
        apply mul_le_mul_of_nonneg_left _ hM0.le
        have hh : 4 ≤ (M-1)/2 := by linarith
        exact (show 4*L+2 ≤ 4*(L+1) by linarith).trans
          (mul_le_mul_of_nonneg_right hh (by linarith))
      _ = _ := by
        have he : (C:ℝ)=M*(M-1)/2 := by linarith
        rw [he]; ring
  have hx : (0:ℝ)≤x := by positivity
  have hs' : (s:ℝ)+x=M^2 := by
    change (s:ℝ)+((m^2-s:ℕ):ℝ)=(m:ℝ)^2
    exact_mod_cast Nat.add_sub_of_le (hs.trans hq)
  have hQ : ((q-s:ℕ):ℝ) ≤ x := by
    change ((q-s:ℕ):ℝ) ≤ ((m^2-s:ℕ):ℝ)
    exact_mod_cast Nat.sub_le_sub_right hq s
  have hS := entropy_ceiling hm
  have hS' : hEnt m ≤ R := hS
  have hU : Real.log (m.factorial:ℝ) ≤ (s:ℝ)*R+x*(R/2) := by
    apply h.trans
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left hS' (by positivity)
    · exact (mul_le_mul_of_nonneg_right hQ (entropy_nonneg _ (by omega : 1 ≤ C))).trans
        (mul_le_mul_of_nonneg_left hcBound hx)
  have hLower : M*L-M≤Real.log (m.factorial:ℝ) := by
    have hh := Real.le_sum_log_nat (N := m)
    rwa [Real.sum_log_eq_log_factorial] at hh
  have he : M^2*R=M*(L+1) := by
    dsimp [R]
    field_simp
  have hGap : x*(R/2) ≤ 2*M := by
    have hU' : (s:ℝ)*R+x*(R/2) = M*(L+1)-x*(R/2) := calc
      _ = ((s:ℝ)+x)*R-x*(R/2) := by ring
      _ = _ := by rw [hs',he]
    rw [hU'] at hU
    linarith
  have hRate : x*(L+1)≤4*M^2 := calc
    _ = (2*M)*(x*(R/2)) := by
      dsimp [R]
      field_simp
    _ ≤ (2*M)*(2*M) := mul_le_mul_of_nonneg_left hGap (by positivity)
    _ = _ := by ring
  let d := Nat.clog 2 m
  have hd : 1≤d := by
    by_contra hh
    have hz : d=0 := by omega
    have hPower := Nat.le_pow_clog (by decide : 1<2) m
    change m ≤ 2^d at hPower
    rw [hz,pow_zero] at hPower
    omega
  have hp : 2^(d-1) < m := by
    by_contra! hp
    have := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr hp
    change d≤d-1 at this
    omega
  have hp' : (2:ℝ)^(d-1) ≤ M := by
    change (2:ℝ)^(d-1) ≤ (m:ℝ)
    exact_mod_cast hp.le
  have hln := Real.log_le_log (by positivity : 0<(2:ℝ)^(d-1)) hp'
  rw [Real.log_pow] at hln
  have h2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh ⊢
    exact hh
  have hcl : 1+(d:ℝ)≤2*(L+1) := by
    have hh := mul_le_mul_of_nonneg_left h2 (show 0≤((d-1:ℕ):ℝ) by positivity)
    rw [Nat.cast_sub hd,Nat.cast_one] at *
    change ((d:ℝ)-1)*Real.log 2≤L at hln
    linarith
  have hEnd : x*(1+(d:ℝ)) ≤ 30*M^2 := calc
    _ ≤ x*(2*(L+1)) := mul_le_mul_of_nonneg_left hcl hx
    _ = 2*(x*(L+1)) := by ring
    _ ≤ 2*(4*M^2) := mul_le_mul_of_nonneg_left hRate (by positivity)
    _ ≤ _ := by nlinarith
  change ((m^2-s:ℕ):ℝ)*(1+(Nat.clog 2 m:ℝ)) ≤ 30*(m:ℝ)^2 at hEnd
  exact_mod_cast hEnd

noncomputable def pointProbe {m : ℕ} (i j : Fin m) : Probe m :=
  ((fun k => if k=i then 1 else 3),(fun k => if k=j then 3 else 1))

lemma point_width {m : ℕ} (i j : Fin m) : width (pointProbe i j)=m := by
  have h₁ : pins (pointProbe i j).1 = {i} := by
    ext t
    by_cases h : t=i <;> simp [pins,pointProbe,h]
  have h₂ : pins (pointProbe i j).2 = Finset.univ.erase j := by
    ext t
    by_cases h : t=j <;> simp [pins,pointProbe,h]
  rw [width,h₁,h₂,Finset.card_singleton,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin]
  have := i.isLt
  omega

lemma point_answers {m : ℕ} (x : Hidden m) (i j : Fin m) :
    ans x (pointProbe i j)%2=1 ↔ x.1 i=j := by
  rw [parity_iff _ _ (point_width i j).le]
  have hv : valid (pointProbe i j) := by
    intro k
    constructor
    · by_cases h : k=i <;> simp [pointProbe,h]
    · by_cases h : k=j <;> simp [pointProbe,h]
  simp only [point_width,hv,true_and]
  constructor
  · intro h
    have hh := (h i).mp (by simp [pointProbe])
    by_contra h'
    simp [pointProbe,h'] at hh
  · intro h k
    by_cases hk : k=i
    · subst k; simp [pointProbe,h]
    · have h' : x.1 k≠j := fun he => hk (x.1.injective (he.trans h.symm))
      simp [pointProbe,hk,h']

lemma bank_upper (m : ℕ) (hm : 2 ≤ m) : ∃ bank : Fin ((m-1)^2) → Probe m, recovers bank := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  let e : Fin ((k+1-1)^2) ≃ Fin k × Fin k :=
    (finCongr (by simp [pow_two])).trans finProdFinEquiv.symm
  let bank (j : Fin ((k+1-1)^2)) : Probe (k+1) :=
    pointProbe (e j).1.castSucc (e j).2.castSucc
  refine ⟨bank,fun j => (point_width _ _).le,?_⟩
  intro x y he
  have each (i j : Fin k) : (x.1 i.castSucc=j.castSucc) ↔ y.1 i.castSucc=j.castSucc := by
    have hh := he (e.symm (i,j))
    change ans x (pointProbe (e (e.symm (i,j))).1.castSucc (e (e.symm (i,j))).2.castSucc)%2 =
        ans y (pointProbe (e (e.symm (i,j))).1.castSucc (e (e.symm (i,j))).2.castSucc)%2 at hh
    rw [Equiv.apply_symm_apply] at hh
    rw [← point_answers x,← point_answers y,hh]
  have hEarly (i : Fin k) : x.1 i.castSucc=y.1 i.castSucc := by
    rcases Fin.eq_castSucc_or_eq_last (x.1 i.castSucc) with ⟨j,hj⟩|h
    · exact hj.trans ((each i j).1 hj).symm
    · rcases Fin.eq_castSucc_or_eq_last (y.1 i.castSucc) with ⟨j,hj⟩|hy
      · exact ((Fin.castSucc_ne_last j) (((each i j).2 hj).symm.trans h)).elim
      · exact h.trans hy.symm
  apply Equiv.ext
  intro i
  refine Fin.lastCases ?_ hEarly i
  let j := y.1.symm (x.1 (Fin.last k))
  have hJ : y.1 j=x.1 (Fin.last k) := y.1.apply_symm_apply _
  rcases Fin.eq_castSucc_or_eq_last j with ⟨z,hz⟩|hj
  · rw [hz,← hEarly z] at hJ
    exact ((Fin.castSucc_ne_last z) (x.1.injective hJ)).elim
  · exact (hj ▸ hJ).symm

lemma main (m : ℕ) (hm : 2 ≤ m) :
    (∀ (q : ℕ) (bank : Fin q → Probe m), recovers bank →
      let s := (selected bank).card
      Real.log (m.factorial:ℝ) ≤ (s:ℝ)*hEnt m+((q-s:ℕ):ℝ)*hEnt (m.choose 2) ∧
        (q ≤ m^2 → (m^2-s)*(1+Nat.clog 2 m) ≤ 30*m^2)) ∧
    ∃ bank : Fin ((m-1)^2) → Probe m, recovers bank := by
  refine ⟨fun q b h => ?_,bank_upper m hm⟩
  let s := (selected b).card
  have hs : s ≤ q := by simpa using (Finset.card_le_univ (s := selected b))
  exact ⟨entropy_bank hm b h,fun hq => quantitative hm hs hq (entropy_bank hm b h)⟩

end PEqualNP.Outside.L_lib_1935_aux

theorem PEqualNP.Outside.L_lib_1935 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m : Nat, 2 ≤ m →
  let I := Fin m
  let Hidden := (Equiv.Perm I) × (I → Bool)
  let Probe := (I → Fin 4) × (I → Fin 4)
  let fits := fun (a : Fin 4) (v : Bool) => a = 3 ∨ a = (if v then 1 else 2)
  let ans := fun (x : Hidden) (probe : Probe) =>
    (Finset.univ.filter (fun s : I → Bool => ∀ i,
      fits (probe.1 i) (s i) ∧ fits (probe.2 (x.1 i)) (if x.2 i then !(s i) else s i))).card
  let width := fun (z : Probe) =>
    (Finset.univ.filter (fun i => z.1 i ≠ 3)).card +
    (Finset.univ.filter (fun i => z.2 i ≠ 3)).card
  let h := fun (k : Nat) => Real.log (k : ℝ) -
    ((k-1 : Nat) : ℝ)/(k : ℝ)*Real.log ((k-1 : Nat) : ℝ)
  let cell := fun (z : Probe) =>
    let u := (Finset.univ.filter (fun i => z.1 i ≠ 3)).card
    width z = m ∧ (∀ i, z.1 i ≠ 0 ∧ z.2 i ≠ 0) ∧ (u = 1 ∨ u+1 = m)
  let recovers := fun (q : Nat) (bank : Fin q → Probe) =>
    (∀ j, width (bank j) ≤ m) ∧ ∀ x y : Hidden,
      (∀ j, ans x (bank j) % 2 = ans y (bank j) % 2) → x.1 = y.1
  (∀ (q : Nat) (bank : Fin q → Probe), recovers q bank →
    let s := (Finset.univ.filter (fun j => cell (bank j))).card
    Real.log (Nat.factorial m : ℝ) ≤ (s : ℝ)*h m +
      ((q-s : Nat) : ℝ)*h (Nat.choose m 2) ∧
    (q ≤ m^2 → (m^2-s)*(1+Nat.clog 2 m) ≤ 30*m^2)) ∧
  ∃ bank : Fin ((m-1)^2) → Probe, recovers _ bank := by
  dsimp only
  intro m hm
  exact L_lib_1935_aux.main m hm
