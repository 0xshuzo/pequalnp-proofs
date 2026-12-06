import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2250_aux

open scoped Interval
open MeasureTheory

private abbrev Bank (A : Type) := Finset (Finset A)

private def ideal {A : Type} (F : Bank A) := ∀ x ∈ F, ∀ y ⊆ x, y ∈ F

private noncomputable def gen {A : Type} (F : Bank A) (u : ℝ) := ∑ x ∈ F, u^x.card

private theorem family_split {A : Type} [DecidableEq A] (F : Bank A) (i : A) :
    F = F.nonMemberSubfamily i ∪ (F.memberSubfamily i).image (insert i) := by
  rw [Finset.image_insert_memberSubfamily]
  ext s
  by_cases h : i ∈ s <;> simp [h]

private theorem gen_split {A : Type} [DecidableEq A] (F : Bank A) (i : A) (u : ℝ) :
    gen F u = gen (F.nonMemberSubfamily i) u + u*gen (F.memberSubfamily i) u := by
  let L := F.nonMemberSubfamily i
  let H := F.memberSubfamily i
  have hdis : Disjoint L (H.image (insert i)) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_nonMemberSubfamily.mp hx).2 (Finset.mem_insert_self _ _)
  have hi : Set.InjOn (insert i : Finset A → Finset A) (↑H : Set (Finset A)) := by
    intro x hx y hy he
    have h' := congrArg (fun z : Finset A => z.erase i) he
    rwa [Finset.erase_insert (Finset.mem_memberSubfamily.mp hx).2,
      Finset.erase_insert (Finset.mem_memberSubfamily.mp hy).2] at h'
  unfold gen
  conv_lhs => rw [family_split F i]
  rw [Finset.sum_union hdis,Finset.sum_image hi,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.card_insert_of_notMem (Finset.mem_memberSubfamily.mp hx).2,pow_succ]
  ring

private theorem ideal_lower {A : Type} [DecidableEq A] {F : Bank A} (hd : ideal F) (i : A) :
    ideal (F.nonMemberSubfamily i) := by
  intro x hx y hy
  obtain ⟨hF,hn⟩ := Finset.mem_nonMemberSubfamily.mp hx
  exact Finset.mem_nonMemberSubfamily.mpr ⟨hd x hF y hy,fun h => hn (hy h)⟩

private theorem ideal_upper {A : Type} [DecidableEq A] {F : Bank A} (hd : ideal F) (i : A) :
    ideal (F.memberSubfamily i) := by
  intro x hx y hy
  obtain ⟨hF,hn⟩ := Finset.mem_memberSubfamily.mp hx
  exact Finset.mem_memberSubfamily.mpr
    ⟨hd _ hF _ (Finset.insert_subset_insert _ hy),fun h => hn (hy h)⟩

private theorem upper_subset {A : Type} [DecidableEq A] {F : Bank A} (hd : ideal F) (i : A) :
    F.memberSubfamily i ⊆ F.nonMemberSubfamily i := by
  intro x hx
  obtain ⟨hF,hn⟩ := Finset.mem_memberSubfamily.mp hx
  exact Finset.mem_nonMemberSubfamily.mpr ⟨hd _ hF _ (Finset.subset_insert _ _),hn⟩

private theorem two_rpow_pos {p : ℝ} (hp : 0 < p) : 0 < (2:ℝ)^p-1 := by
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : 1 < (2:ℝ)) hp
  rw [Real.rpow_zero] at h
  linarith

private theorem rpow_split_strict {p a b : ℝ} (h₀ : 0 < p) (h₁ : p < 1)
    (hb : 0 < b) (hba : b < a) :
    (a+b)^p < a^p + ((2:ℝ)^p-1)*b^p := by
  let t := a+b
  have ht : 0 < t := by dsimp [t]; linarith
  let u := (a-b)/t
  let v := 2*b/t
  have hu : 0 < u := div_pos (sub_pos.mpr hba) ht
  have hv : 0 < v := div_pos (by positivity) ht
  have eadd : u+v = 1 := by
    dsimp [u,v,t]
    field_simp [show a+b ≠ 0 by exact ne_of_gt ht]
    ring
  have hA : u*t + v*(t/2) = a := by
    dsimp [u,v,t]
    field_simp [show a+b ≠ 0 by exact ne_of_gt ht]
    ring
  have hB : u*0 + v*(t/2) = b := by
    dsimp [u,v,t]
    field_simp [show a+b ≠ 0 by exact ne_of_gt ht]
    ring
  have hconc := (Real.strictConcaveOn_rpow h₀ h₁).2
  have hT : t ∈ Set.Ici (0:ℝ) := ht.le
  have hHalf : t/2 ∈ Set.Ici (0:ℝ) := by show 0 ≤ t/2; positivity
  have h1 := hconc hT hHalf (show t ≠ t/2 by linarith) hu hv eadd
  have h2 := hconc (show (0:ℝ) ∈ Set.Ici 0 by simp) hHalf (show (0:ℝ) ≠ t/2 by linarith) hu hv eadd
  simp only [smul_eq_mul] at h1 h2
  rw [hA] at h1
  rw [hB,Real.zero_rpow h₀.ne',mul_zero,zero_add] at h2
  have hTwo : (t/2)^p * (2:ℝ)^p = t^p := by
    rw [← Real.mul_rpow (show 0 ≤ t/2 by positivity) (by norm_num : 0 ≤ (2:ℝ))]
    have ee : t/2*2 = t := by ring
    rw [ee]
  have hSum : u*t^p+v*(t/2)^p+((2:ℝ)^p-1)*(v*(t/2)^p) = t^p := by
    calc
      _ = u*t^p + v*((t/2)^p*(2:ℝ)^p) := by ring
      _ = _ := by rw [hTwo,← add_mul,eadd,one_mul]
  apply lt_of_eq_of_lt hSum.symm
  exact add_lt_add h1 (mul_lt_mul_of_pos_left h2 (two_rpow_pos h₀))

private theorem rpow_split {p a b : ℝ} (h₀ : 0 < p) (h₁ : p < 1)
    (hb : 0 ≤ b) (hba : b ≤ a) :
    (a+b)^p ≤ a^p + ((2:ℝ)^p-1)*b^p := by
  by_cases hB : b = 0
  · simp [hB,Real.zero_rpow h₀.ne']
  by_cases h : b = a
  · subst b
    rw [show a+a = a*2 by ring,Real.mul_rpow hb (by norm_num : 0 ≤ (2:ℝ))]
    exact le_of_eq (by ring)
  · exact (rpow_split_strict h₀ h₁ (lt_of_le_of_ne hb (Ne.symm hB)) (lt_of_le_of_ne hba h)).le

private theorem gen_min {A : Type} [DecidableEq A] {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1)
    (F : Bank A) : ideal F →
    (F.card:ℝ)^p ≤ gen F ((2:ℝ)^p-1) ∧
    (F.Nonempty → gen F ((2:ℝ)^p-1) = (F.card:ℝ)^p → ∃ S : Finset A, F = S.powerset) := by
  classical
  let q := (2:ℝ)^p-1
  have hq : 0 < q := two_rpow_pos h₀
  refine Finset.memberFamily_induction_on F ?_ ?_ ?_
  · intro _
    simp [gen,Real.zero_rpow h₀.ne']
  · intro _
    exact ⟨by simp [gen],fun _ _ => ⟨∅,by simp⟩⟩
  · intro i F hl hh hD
    let L := F.nonMemberSubfamily i
    let H := F.memberSubfamily i
    obtain ⟨hL,hLC⟩ := hl (ideal_lower hD i)
    obtain ⟨hH,hHC⟩ := hh (ideal_upper hD i)
    have hcard := Finset.card_memberSubfamily_add_card_nonMemberSubfamily i F
    have hsub : H ⊆ L := upper_subset hD i
    have hle : (H.card:ℝ) ≤ L.card := by exact_mod_cast Finset.card_le_card hsub
    have he : (F.card:ℝ) = (L.card:ℝ)+H.card := by exact_mod_cast hcard.symm.trans (Nat.add_comm _ _)
    have hGen : gen F q = gen L q + q*gen H q := gen_split F i q
    have hLower : (F.card:ℝ)^p ≤ (L.card:ℝ)^p+q*(H.card:ℝ)^p := by
      rw [he]
      exact rpow_split h₀ h₁ (by positivity) hle
    have hg' : (L.card:ℝ)^p+q*(H.card:ℝ)^p ≤ gen L q+q*gen H q := by
      exact add_le_add hL (mul_le_mul_of_nonneg_left hH hq.le)
    refine ⟨hLower.trans (hGen ▸ hg'),fun hF hEq => ?_⟩
    change gen F q = _ at hEq
    have hLn : L.Nonempty := by
      obtain ⟨u,hu⟩ := hF
      exact ⟨∅,Finset.mem_nonMemberSubfamily.mpr ⟨hD u hu ∅ (Finset.empty_subset _),by simp⟩⟩
    have hEL : gen L q = (L.card:ℝ)^p := by
      by_contra h
      have he := add_lt_add_of_lt_of_le (lt_of_le_of_ne hL (Ne.symm h))
        (mul_le_mul_of_nonneg_left hH hq.le)
      rw [← hGen,hEq] at he
      exact (not_lt_of_ge hLower) he
    obtain ⟨S,hS⟩ := hLC hLn hEL
    change L = S.powerset at hS
    by_cases hEmpty : H = ∅
    · refine ⟨S,?_⟩
      rw [family_split F i]
      change L ∪ H.image (insert i) = S.powerset
      rw [hEmpty,Finset.image_empty,Finset.union_empty,hS]
    · have hEqH : H = L := by
        by_contra hn
        have hcH : 0 < (H.card:ℝ) := by
          exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
        have hcL : (H.card:ℝ) < L.card := by
          exact_mod_cast Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hn⟩)
        have he' := rpow_split_strict h₀ h₁ hcH hcL
        rw [← he] at he'
        exact (not_lt_of_ge (hEq ▸ hGen ▸ hg')) he'
      refine ⟨insert i S,?_⟩
      rw [family_split F i]
      change L ∪ H.image (insert i) = _
      rw [hEqH,hS,Finset.powerset_insert]

private theorem radix {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ (2:ℝ)^p = 1+q := by
  let p := Real.log (1+q) / Real.log 2
  have hpos : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hqpos : 0 < 1+q := by linarith
  refine ⟨p,div_pos (Real.log_pos (by linarith)) hpos,?_,?_⟩
  · apply (div_lt_one hpos).mpr
    exact Real.log_lt_log hqpos (by linarith : 1+q < (2:ℝ))
  · rw [Real.rpow_def_of_pos (by norm_num : 0 < (2:ℝ))]
    have he : Real.log 2 * p = Real.log (1+q) := by
      unfold p
      field_simp [hpos.ne']
    rw [he,Real.exp_log hqpos]

private theorem pow_reorder (p : ℝ) (d : Nat) : (((2^d:Nat):ℝ)^p) = ((2:ℝ)^p)^d := by
  calc
    _ = ((2:ℝ)^(d:ℝ))^p := by simp [Real.rpow_natCast]
    _ = (2:ℝ)^((d:ℝ)*p) := (Real.rpow_mul (by norm_num) _ _).symm
    _ = _ := by rw [mul_comm,Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),Real.rpow_natCast]

private theorem profile {A : Type} [DecidableEq A] (F : Bank A) (d : Nat)
    (hF : ideal F) (hsize : 2^d ≤ F.card) {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) :
    (1+q)^d ≤ gen F q ∧
      (gen F q = (1+q)^d → F.card = 2^d ∧ ∃ S : Finset A, F = S.powerset) := by
  obtain ⟨p,hp₀,hp₁,he⟩ := radix h₀ h₁
  obtain ⟨hi,hRec⟩ := gen_min hp₀ hp₁ F hF
  have hq : (2:ℝ)^p-1 = q := by linarith
  rw [hq] at hi hRec
  have hcast : ((2^d:Nat):ℝ) ≤ F.card := by exact_mod_cast hsize
  have hPow : (1+q)^d = (((2^d:Nat):ℝ)^p) := by rw [pow_reorder,he]
  have ht := Real.rpow_le_rpow (by positivity : 0 ≤ ((2^d:Nat):ℝ)) hcast hp₀.le
  refine ⟨hPow ▸ ht.trans hi,fun hx => ?_⟩
  have hEq : gen F q = (F.card:ℝ)^p := le_antisymm (by rw [hx,hPow]; exact ht) hi
  have hn : F.Nonempty := Finset.card_pos.mp ((pow_pos (by decide : 0 < (2:Nat)) d).trans_le hsize)
  refine ⟨?_,hRec hn hEq⟩
  by_contra hne
  have hw : ((2^d:Nat):ℝ) < F.card := by exact_mod_cast lt_of_le_of_ne hsize (Ne.symm hne)
  have hgt := Real.rpow_lt_rpow (by positivity : 0 ≤ ((2^d:Nat):ℝ)) hw hp₀
  rw [← hPow,← hEq,hx] at hgt
  exact (lt_irrefl _) hgt

private theorem profile_closed {A : Type} [DecidableEq A] (F : Bank A) (d : Nat)
    (hF : ideal F) (hsize : 2^d ≤ F.card) (q : ℝ) (hq : q ∈ Set.Icc 0 1) :
    (1+q)^d ≤ gen F q := by
  by_cases he : q = 0
  · subst q
    have hne := Finset.card_pos.mp ((pow_pos (by decide : 0 < (2:Nat)) d).trans_le hsize)
    obtain ⟨x,hx⟩ := hne
    have hz : (∅ : Finset A) ∈ F := hF x hx ∅ (Finset.empty_subset _)
    have ht := Finset.single_le_sum (f := fun x : Finset A => (0:ℝ)^x.card)
      (fun x _ => pow_nonneg (by norm_num) _) hz
    simpa [gen] using ht
  by_cases hf : q = 1
  · subst q
    simp [gen]
    exact_mod_cast hsize
  exact (profile F d hF hsize (lt_of_le_of_ne hq.1 (Ne.symm he)) (lt_of_le_of_ne hq.2 hf)).1

private noncomputable def mass {A : Type} (F : Bank A) :=
  ∑ x ∈ F, (1:ℝ)/((x.card:ℝ)+1)

private theorem gen_cont {A : Type} (F : Bank A) : Continuous (gen F) := by
  unfold gen
  fun_prop

private theorem gen_int {A : Type} [DecidableEq A] (F : Bank A) :
    (∫ q : ℝ in 0..1, gen F q) = mass F := by
  refine Finset.induction_on F ?_ ?_
  · simp [gen,mass]
  · intro x T hx ih
    have he : gen (insert x T) = fun q => q^x.card+gen T q := by
      funext q
      simp [gen,Finset.sum_insert hx]
    have hI : IntervalIntegrable (fun q : ℝ => q^x.card) volume 0 1 :=
      (continuous_id.pow _).intervalIntegrable _ _
    have hJ : IntervalIntegrable (gen T) volume 0 1 := (gen_cont T).intervalIntegrable _ _
    rw [he,intervalIntegral.integral_add hI hJ,ih,integral_pow]
    simp [mass,Finset.sum_insert hx]

private noncomputable def cost_cube (d : Nat) := ((2:ℝ)^(d+1)-1)/((d:ℝ)+1)

private theorem profile_int (d : Nat) : (∫ q : ℝ in 0..1, (1+q)^d) = cost_cube d := by
  conv_lhs => arg 1; intro q; rw [add_comm (1:ℝ)]
  rw [intervalIntegral.integral_comp_add_right (f := fun q : ℝ => q^d) 1,integral_pow]
  norm_num [cost_cube]

private theorem mass_lower {A : Type} [DecidableEq A] (F : Bank A) (d : Nat)
    (hF : ideal F) (hsize : 2^d ≤ F.card) :
    cost_cube d ≤ mass F ∧ (mass F = cost_cube d →
      F.card = 2^d ∧ ∃ S : Finset A, F = S.powerset) := by
  have hcc : Continuous (fun q : ℝ => (1+q)^d) := by fun_prop
  have hn : ∀ q ∈ Set.Icc (0:ℝ) 1, (1+q)^d ≤ gen F q := profile_closed F d hF hsize
  have ha : IntervalIntegrable (fun q : ℝ => (1+q)^d) volume 0 1 := hcc.intervalIntegrable _ _
  have hb : IntervalIntegrable (gen F) volume 0 1 := (gen_cont F).intervalIntegrable _ _
  have hInt := intervalIntegral.integral_mono_on
    (show (0:ℝ) ≤ 1 by norm_num) ha hb hn
  rw [gen_int,profile_int] at hInt
  refine ⟨hInt,fun hEq => ?_⟩
  obtain ⟨hl,hu⟩ := profile F d hF hsize (q := 1/2) (by norm_num) (by norm_num)
  apply hu
  by_contra hne
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show (0:ℝ) < 1 by norm_num) hcc.continuousOn (gen_cont F).continuousOn
    (fun q hq => hn q ⟨hq.1.le,hq.2⟩)
    ⟨1/2,by norm_num,lt_of_le_of_ne hl (Ne.symm hne)⟩
  rw [gen_int,profile_int,hEq] at hlt
  exact (lt_irrefl _) hlt

private def edges {A : Type} [DecidableEq A] (F : Bank A) (i : A) :=
  F.nonMemberSubfamily i ∩ F.memberSubfamily i

private theorem mem_edges {A : Type} [DecidableEq A] {F : Bank A} {i : A} {x : Finset A} :
    x ∈ edges F i ↔ x ∈ F ∧ i ∉ x ∧ insert i x ∈ F := by
  simp only [edges,Finset.mem_inter,Finset.mem_nonMemberSubfamily,Finset.mem_memberSubfamily]
  tauto

private theorem ideal_edges {A : Type} [DecidableEq A] {F : Bank A} (h : ideal F) (i : A) :
    edges F i = F.memberSubfamily i := Finset.inter_eq_right.mpr (upper_subset h i)

private theorem member_mass {A : Type} [DecidableEq A] {F : Bank A} (i : A) :
    mass (F.memberSubfamily i) = ∑ x ∈ F, if i ∈ x then (1:ℝ)/(x.card:ℝ) else 0 := by
  classical
  have hi : Set.InjOn (insert i : Finset A → Finset A) (↑(F.memberSubfamily i) : Set (Finset A)) := by
    intro x hx y hy h
    have he := congrArg (fun z : Finset A => z.erase i) h
    rwa [Finset.erase_insert (Finset.mem_memberSubfamily.mp hx).2,
      Finset.erase_insert (Finset.mem_memberSubfamily.mp hy).2] at he
  rw [← Finset.sum_filter,← Finset.image_insert_memberSubfamily,Finset.sum_image hi]
  unfold mass
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.card_insert_of_notMem (Finset.mem_memberSubfamily.mp hx).2]
  push_cast
  rfl

private theorem total_mass {A : Type} [Fintype A] [DecidableEq A] (F : Bank A)
    (hF : ideal F) (hz : ∅ ∈ F) : (∑ i : A, mass (edges F i)) = (F.card:ℝ)-1 := by
  classical
  simp_rw [ideal_edges hF,member_mass]
  rw [Finset.sum_comm]
  have eq (x : Finset A) :
      (∑ i : A, if i ∈ x then (1:ℝ)/(x.card:ℝ) else 0) = if x = ∅ then 0 else 1 := by
    by_cases hx : x = ∅
    · simp [hx]
    · rw [ite_eq_right hx,← Finset.sum_filter]
      have he : (Finset.univ : Finset A).filter (fun i => i ∈ x) = x := by ext i; simp
      rw [he,Finset.sum_const,nsmul_eq_mul]
      have hne : (x.card:ℝ) ≠ 0 := by
        exact_mod_cast (fun h => hx (Finset.card_eq_zero.mp h) : x.card ≠ 0)
      field_simp [hne]
  simp_rw [eq]
  have hsum := Finset.sum_erase_add (s := F) (f := fun x => if x = ∅ then (0:ℝ) else 1) hz
  have hE : (∑ x ∈ F.erase (∅ : Finset A), if x = ∅ then (0:ℝ) else 1) = ((F.erase (∅ : Finset A)).card:ℝ) := by
    calc
      _ = ∑ _ ∈ F.erase (∅ : Finset A), (1:ℝ) :=
        Finset.sum_congr rfl (fun x hx => ite_eq_right (Finset.mem_erase.mp hx).1)
      _ = _ := by simp
  rw [hE,Finset.card_erase_of_mem hz] at hsum
  have hc : 1 ≤ F.card := Finset.card_pos.mpr ⟨_,hz⟩
  rw [Nat.cast_sub hc] at hsum
  simpa using hsum.symm

private theorem low_shift {A : Type} [DecidableEq A] {F : Bank A} {i : A} {x : Finset A}
    (hi : i ∉ x) : x ∈ Down.compression i F ↔ x ∈ F ∨ insert i x ∈ F := by
  rw [Down.mem_compression,Finset.erase_eq_of_notMem hi]
  tauto

private theorem high_shift {A : Type} [DecidableEq A] {F : Bank A} {i : A} {x : Finset A}
    (hi : i ∉ x) : insert i x ∈ Down.compression i F ↔ x ∈ F ∧ insert i x ∈ F := by
  rw [Down.mem_compression,Finset.erase_insert hi,Finset.insert_idem]
  tauto

private theorem edge_self_shift {A : Type} [DecidableEq A] (F : Bank A) (i : A) :
    edges (Down.compression i F) i = edges F i := by
  ext x
  by_cases hi : i ∈ x
  · simp [mem_edges,hi]
  · rw [mem_edges,mem_edges,low_shift hi,high_shift hi]
    tauto

private def edge_map {A : Type} [DecidableEq A] (F : Bank A) (i j : A) (x : Finset A) :=
  if i ∈ x ∧ x.erase i ∉ edges F j then x.erase i else x

private theorem edge_map_into {A : Type} [DecidableEq A] (F : Bank A)
    {i j : A} (he : i ≠ j) {x : Finset A} (hx : x ∈ edges F j) :
    edge_map F i j x ∈ edges (Down.compression i F) j := by
  obtain ⟨hxF,hjx,hxj⟩ := mem_edges.mp hx
  by_cases hi : i ∈ x
  · let y := x.erase i
    have hix : insert i y = x := Finset.insert_erase hi
    have hiy : i ∉ y := Finset.notMem_erase _ _
    have hjy : j ∉ y := fun h => hjx (Finset.mem_of_mem_erase h)
    have hiyj : i ∉ insert j y := by simp [he,hiy]
    have hyT : insert i y ∈ F := hix.symm ▸ hxF
    have hY : insert i (insert j y) = insert j x := by rw [Finset.insert_comm,hix]
    have hyJ : insert i (insert j y) ∈ F := hY.symm ▸ hxj
    unfold edge_map
    by_cases hy : y ∈ edges F j
    · obtain ⟨hyF,_,hF⟩ := mem_edges.mp hy
      have hn : ¬ (i ∈ x ∧ x.erase i ∉ edges F j) := fun h => h.2 hy
      rw [ite_eq_right hn,mem_edges]
      refine ⟨hix ▸ (high_shift hiy).mpr ⟨hyF,hyT⟩,hjx,?_⟩
      exact hY ▸ (high_shift hiyj).mpr ⟨hF,hyJ⟩
    · have hn : i ∈ x ∧ x.erase i ∉ edges F j := ⟨hi,hy⟩
      rw [ite_eq_left hn,mem_edges]
      exact ⟨(low_shift hiy).mpr (Or.inr hyT),hjy,(low_shift hiyj).mpr (Or.inr hyJ)⟩
  · have hn : ¬ (i ∈ x ∧ x.erase i ∉ edges F j) := fun h => hi h.1
    rw [edge_map,ite_eq_right hn,mem_edges]
    have hiy : i ∉ insert j x := by simp [he,hi]
    exact ⟨(low_shift hi).mpr (Or.inl hxF),hjx,(low_shift hiy).mpr (Or.inl hxj)⟩

private theorem edge_map_inj {A : Type} [DecidableEq A] (F : Bank A) (i j : A) :
    Set.InjOn (edge_map F i j) (edges F j) := by
  intro x hx y hy he
  by_cases h₁ : i ∈ x ∧ x.erase i ∉ edges F j <;> by_cases h₂ : i ∈ y ∧ y.erase i ∉ edges F j
  · simp only [edge_map,ite_eq_left h₁,ite_eq_left h₂] at he
    rw [← Finset.insert_erase h₁.1,← Finset.insert_erase h₂.1,he]
  · simp only [edge_map,ite_eq_left h₁,ite_eq_right h₂] at he
    exact False.elim (h₁.2 (he.symm ▸ hy))
  · simp only [edge_map,ite_eq_right h₁,ite_eq_left h₂] at he
    exact False.elim (h₂.2 (he ▸ hx))
  · simpa only [edge_map,ite_eq_right h₁,ite_eq_right h₂] using he

private theorem edges_le_shift {A : Type} [DecidableEq A] (F : Bank A) (i j : A) :
    (edges F j).card ≤ (edges (Down.compression i F) j).card := by
  by_cases he : i = j
  · subst j
    rw [edge_self_shift]
  · exact Finset.card_le_card_of_injOn (edge_map F i j) (fun _ hx => edge_map_into F he hx)
      (edge_map_inj F i j)

private theorem same_single_fibers {A : Type} [DecidableEq A] (F : Bank A)
    {i j : A} (he : i ≠ j) (hEq : (edges (Down.compression i F) j).card = (edges F j).card)
    {x : Finset A} (hi : i ∉ x) (hj : j ∉ x) (hx : x ∈ Down.compression i F)
    (hy : insert j x ∈ Down.compression i F)
    (hxu : insert i x ∉ Down.compression i F)
    (hyu : insert i (insert j x) ∉ Down.compression i F) :
    (insert i x ∈ F ↔ insert i (insert j x) ∈ F) := by
  have hxy : i ∉ insert j x := by simp [he,hi]
  have hinj := edge_map_inj F i j
  have him : edges (Down.compression i F) j = (edges F j).image (edge_map F i j) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
      exact edge_map_into F he hw
    · rw [Finset.card_image_of_injOn hinj]
      exact hEq.le
  have hE := mem_edges.mpr ⟨hx,hj,hy⟩
  rw [him] at hE
  obtain ⟨w,hw,heq⟩ := Finset.mem_image.mp hE
  have hwF := mem_edges.mp hw
  by_cases hc : i ∈ w ∧ w.erase i ∉ edges F j
  · have hh : w.erase i = x := by simpa only [edge_map,ite_eq_left hc] using heq
    have hwx : w = insert i x := by rw [← hh,Finset.insert_erase hc.1]
    have hF' : insert i x ∈ F := hwx ▸ hwF.1
    have hJ' : insert i (insert j x) ∈ F := by rw [Finset.insert_comm,← hwx]; exact hwF.2.2
    exact iff_of_true hF' hJ'
  · have hh : w = x := by simpa only [edge_map,ite_eq_right hc] using heq
    subst w
    exact iff_of_false
      (fun h => hxu ((high_shift hi).mpr ⟨hwF.1,h⟩))
      (fun h => hyu ((high_shift hxy).mpr ⟨hwF.2.2,h⟩))

private def lower_closed {A : Type} [DecidableEq A] (F : Bank A) (i : A) :=
  ∀ x ∈ F, x.erase i ∈ F

private theorem commute_erase {A : Type} [DecidableEq A] {i j : A} (he : j ≠ i) (x : Finset A) :
    (insert j x).erase i = insert j (x.erase i) := by
  ext y
  simp only [Finset.mem_erase,Finset.mem_insert]
  by_cases h : y = j
  · simp [h,he]
  · simp [h]

private theorem compression_lower {A : Type} [DecidableEq A] (F : Bank A) (i : A) :
    lower_closed (Down.compression i F) i :=
  fun _ hx => Down.erase_mem_compression_of_mem_compression hx

private theorem compression_preserves {A : Type} [DecidableEq A] {F : Bank A} (i j : A)
    (h : lower_closed F j) : lower_closed (Down.compression i F) j := by
  by_cases he : i = j
  · subst j
    exact compression_lower F i
  intro x hx
  by_cases hi : i ∈ x
  · let y := x.erase i
    have hxY : insert i y = x := Finset.insert_erase hi
    have hY : i ∉ y := Finset.notMem_erase _ _
    rw [← hxY, high_shift hY] at hx
    rw [← hxY,commute_erase he,high_shift (fun hh => hY (Finset.mem_of_mem_erase hh))]
    exact ⟨h y hx.1,commute_erase he y ▸ h _ hx.2⟩
  · obtain hx | hx := (low_shift hi).mp hx
    · exact (low_shift (fun hh => hi (Finset.mem_of_mem_erase hh))).mpr (Or.inl (h _ hx))
    · exact (low_shift (fun hh => hi (Finset.mem_of_mem_erase hh))).mpr (Or.inr
      (commute_erase he x ▸ h _ hx))

private theorem ideal_of_all {A : Type} [DecidableEq A] {F : Bank A}
    (hc : ∀ i, lower_closed F i) : ideal F := by
  intro x
  refine Finset.strongInductionOn x ?_
  intro s ih hF y hy
  by_cases he : y = s
  · exact he.symm ▸ hF
  · obtain ⟨i,hi,hni⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hy,he⟩))
    exact ih _ (Finset.erase_ssubset hi) (hc i s hF) y
      (fun a ha => Finset.mem_erase.mpr ⟨fun e => hni (e ▸ ha),hy ha⟩)

private def face {A : Type} [DecidableEq A] (B e : Finset A) : Bank A :=
  B.powerset.image (fun y => e ∪ y)

private theorem mem_face {A : Type} [DecidableEq A] {B e x : Finset A} (hd : Disjoint B e) :
    x ∈ face B e ↔ x \ B = e := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    have hsub := Finset.mem_powerset.mp hy
    ext z
    simp only [Finset.mem_sdiff,Finset.mem_union]
    constructor
    · rintro ⟨hz,hn⟩
      exact hz.elim id (fun hz => (hn (hsub hz)).elim)
    · intro hz
      exact ⟨Or.inl hz,fun he => Finset.disjoint_left.mp hd he hz⟩
  · intro h
    refine Finset.mem_image.mpr ⟨x∩B,Finset.mem_powerset.mpr Finset.inter_subset_right,?_⟩
    rw [← h]
    ext z
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    tauto

private theorem face_card {A : Type} [DecidableEq A] {B e : Finset A} (hd : Disjoint B e) :
    (face B e).card = 2^B.card := by
  unfold face
  rw [Finset.card_image_of_injOn,Finset.card_powerset]
  intro x hx y hy he
  change e ∪ x = e ∪ y at he
  have hxe := Finset.mem_powerset.mp hx
  have hye := Finset.mem_powerset.mp hy
  ext z
  constructor
  · intro hz
    have hh := Finset.mem_union.mp (he ▸ Finset.mem_union_right e hz)
    exact hh.resolve_left fun hn => Finset.disjoint_left.mp hd (hxe hz) hn
  · intro hz
    have hh := Finset.mem_union.mp (he.symm ▸ Finset.mem_union_right e hz)
    exact hh.resolve_left fun hn => Finset.disjoint_left.mp hd (hye hz) hn

private theorem mem_anchor {A : Type} [DecidableEq A] (B e : Finset A) : e ∈ face B e :=
  Finset.mem_image.mpr ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _),by simp⟩

private theorem face_subset {A : Type} [DecidableEq A] {B e x : Finset A} (h : x ∈ face B e) :
    x ⊆ e ∪ B := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
  exact Finset.union_subset (Finset.subset_union_left) ((Finset.mem_powerset.mp hy).trans Finset.subset_union_right)

private theorem face_free_eq {A : Type} [DecidableEq A] {B e x : Finset A} (hd : Disjoint B e)
    (hx : x ∈ face B e) (h : Disjoint B x) : x = e := by
  have he := (mem_face hd).mp hx
  have he' : x \ B = x := Finset.sdiff_eq_self_iff_disjoint.mpr h.symm
  exact he'.symm.trans he

private def connected {A : Type} [DecidableEq A] (T : Bank A) (e : Finset A → Finset A) :=
  ∀ S ⊂ T, S.Nonempty → ∃ P ∈ S, ∃ Q ∈ T \ S, (face P (e P) ∩ face Q (e Q)).Nonempty

private structure Cover {A : Type} [Fintype A] [DecidableEq A] (b t : Nat)
    (F B : Bank A) (e : Finset A → Finset A) : Prop where
  card : B.card = b
  sizes : ∀ P ∈ B, P.card = t
  axes : B.biUnion id = Finset.univ
  disj : (↑B : Set (Finset A)).PairwiseDisjoint id
  anchors : ∀ P ∈ B, Disjoint P (e P)
  family : F = B.biUnion (fun P => face P (e P))
  conn : connected B e

private def sharp {A : Type} [DecidableEq A] (b t : Nat) (F : Bank A) :=
  ∅ ∈ F ∧ F.card = 1+b*(2^t-1) ∧ ∀ i : A, 2^(t-1) ≤ (edges F i).card

private theorem two_pow_eq {m n : Nat} (h : (2:Nat)^m = 2^n) : m = n := by
  exact pow_right_injective₀ (by decide : (0:Nat) < 2) (by decide : (2:Nat) ≠ 1) h

private theorem ideal_cover {A : Type} [Fintype A] [DecidableEq A] (b t : Nat)
    (hb : 0 < b) (ht : 0 < t) (ha : Fintype.card A = b*t)
    {F : Bank A} (hs : sharp b t F) (hF : ideal F) :
    (∀ i, (edges F i).card = 2^(t-1)) ∧ ∃ B e, Cover b t F B e := by
  classical
  let m := cost_cube (t-1)
  have hm (i : A) : m ≤ mass (edges F i) ∧
      (mass (edges F i) = m → (edges F i).card = 2^(t-1) ∧ ∃ T : Finset A, edges F i = T.powerset) := by
    apply mass_lower _ _ _ (hs.2.2 i)
    rw [ideal_edges hF]
    exact ideal_upper hF i
  have he : (∑ i : A, mass (edges F i)) = ∑ _ : A, m := by
    rw [total_mass F hF hs.1,Finset.sum_const,Finset.card_univ,ha,nsmul_eq_mul,hs.2.1]
    have ht' : t-1+1 = t := by omega
    have hcast : ((t-1:Nat):ℝ)+1 = (t:ℝ) := by exact_mod_cast ht'
    have hp : 1 ≤ (2:Nat)^t := pow_pos (by decide : (0:Nat) < 2) _
    unfold m cost_cube
    rw [ht',hcast,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hp,Nat.cast_pow,Nat.cast_mul]
    have hn : (t:ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp [hn]
    ring
  have hxEq (i : A) : mass (edges F i) = m := by
    by_contra hn
    have hlt : (∑ _ : A, m) < ∑ j : A, mass (edges F j) :=
      Finset.sum_lt_sum (fun j _ => (hm j).1)
        ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hm i).1 (Ne.symm hn)⟩
    rw [he] at hlt
    exact (lt_irrefl _) hlt
  have hData (i : A) := (hm i).2 (hxEq i)
  refine ⟨fun i => (hData i).1,?_⟩
  choose T hT using (fun i => (hData i).2)
  have htC (i : A) : (T i).card = t-1 := by
    have h := (hData i).1
    rw [hT i,Finset.card_powerset] at h
    exact two_pow_eq h
  let P (i : A) := insert i (T i)
  have hiT (i : A) : i ∉ T i := by
    have hh : T i ∈ edges F i := (hT i).symm ▸ Finset.mem_powerset_self _
    exact (mem_edges.mp hh).2.1
  have hPcard (i : A) : (P i).card = t := by
    rw [Finset.card_insert_of_notMem (hiT i),htC i]
    omega
  have hPin (i : A) : P i ∈ F := by
    have he := (hT i).symm ▸ Finset.mem_powerset_self (T i)
    exact (mem_edges.mp he).2.2
  have hPintro (i : A) (x : Finset A) (hx : x ∈ F) (hi : i ∈ x) : x ⊆ P i := by
    have hE : x.erase i ∈ edges F i := by
      rw [ideal_edges hF]
      exact Finset.mem_memberSubfamily.mpr
        ⟨(Finset.insert_erase hi).symm ▸ hx,Finset.notMem_erase _ _⟩
    rw [hT i] at hE
    have hh := Finset.insert_subset_insert i (Finset.mem_powerset.mp hE)
    rw [Finset.insert_erase hi] at hh
    exact hh
  have hSame (i j : A) (hj : j ∈ P i) : P i = P j :=
    Finset.eq_of_subset_of_card_le (hPintro j (P i) (hPin i) hj) (by rw [hPcard,hPcard])
  let U := Finset.univ.image P
  let e := fun _ : Finset A => (∅ : Finset A)
  have axes : U.biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    exact Finset.mem_biUnion.mpr
      ⟨P i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,Finset.mem_insert_self _ _⟩
  have sizes (X : Finset A) (hX : X ∈ U) : X.card = t := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hX
    exact hPcard i
  have dj : (↑U : Set (Finset A)).PairwiseDisjoint id := by
    intro X hx Y hy hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.disjoint_left.mpr fun k h1 h2 => hn ((hSame i k h1).trans (hSame j k h2).symm)
  have hC : U.card = b := by
    have he := congrArg Finset.card axes
    rw [Finset.card_biUnion dj,Finset.card_univ,ha] at he
    change (∑ X ∈ U, X.card) = b*t at he
    have eh : (∑ X ∈ U, X.card) = U.card*t := by
      calc
        _ = ∑ _ ∈ U, t := Finset.sum_congr rfl sizes
        _ = _ := by simp
    rw [eh] at he
    exact Nat.eq_of_mul_eq_mul_right ht he
  have hEq : F = U.biUnion (fun P => face P (e P)) := by
    have hU : U.Nonempty := Finset.card_pos.mp (hC.symm ▸ hb)
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · intro hx
      by_cases hn : x.Nonempty
      · obtain ⟨i,hi⟩ := hn
        refine ⟨P i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
        exact (mem_face (Finset.disjoint_empty_right _)).mpr
          (Finset.sdiff_eq_empty_iff_subset.mpr (hPintro i x hx hi))
      · have h0 := Finset.not_nonempty_iff_eq_empty.mp hn
        obtain ⟨P,hp⟩ := hU
        exact ⟨P,hp,h0.symm ▸ mem_anchor P ∅⟩
    · rintro ⟨X,hX,he⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hX
      exact hF _ (hPin i) _ (Finset.sdiff_eq_empty_iff_subset.mp
        ((mem_face (Finset.disjoint_empty_right _)).mp he))
  refine ⟨U,e,⟨hC,sizes,axes,dj,fun _ _ => Finset.disjoint_empty_right _,hEq,?_⟩⟩
  intro S hS hNe
  obtain ⟨P,hP⟩ := hNe
  obtain ⟨Q,hQ,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card (Finset.card_lt_card hS)
  exact ⟨P,hP,Q,Finset.mem_sdiff.mpr ⟨hQ,hnot⟩,∅,
    Finset.mem_inter.mpr ⟨mem_anchor P ∅,mem_anchor Q ∅⟩⟩

private inductive Built {A : Type} [DecidableEq A] (e : Finset A → Finset A) :
    Bank A → Bank A → Prop
  | root : Built e ∅ {∅}
  | add {P : Finset A} {S F : Bank A} :
      Built e S F → P ∉ S → e P ∈ F → (∀ x ∈ F, Disjoint P x) →
        Built e (insert P S) (F ∪ face P (e P))

private theorem built_family {A : Type} [DecidableEq A] {e : Finset A → Finset A}
    {S F : Bank A} (h : Built e S F) :
    F = insert ∅ (S.biUnion fun P => face P (e P)) := by
  induction h with
  | root => simp
  | @add P S F h hn he hd ih =>
    rw [ih,Finset.biUnion_insert]
    ext x
    simp only [Finset.mem_union,Finset.mem_insert]
    tauto

private theorem built_support {A : Type} [DecidableEq A] {e : Finset A → Finset A}
    {S F : Bank A} (h : Built e S F) : ∀ x ∈ F, x ⊆ S.biUnion id := by
  induction h with
  | root => simp
  | @add P S F h hn he hd ih =>
    intro x hx
    rw [Finset.biUnion_insert]
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (ih x hx).trans Finset.subset_union_right
    · exact (face_subset hx).trans (Finset.union_subset
        ((ih (e P) he).trans Finset.subset_union_right) Finset.subset_union_left)

private theorem build_from_cover {A : Type} [Fintype A] [DecidableEq A] {b t : Nat}
    {F B : Bank A} {e : Finset A → Finset A} (h : Cover b t F B e) (hz : ∅ ∈ F) :
    Built e B F := by
  classical
  have grow (n : Nat) : ∀ S G : Bank A, (B \ S).card = n → S ⊆ B → Built e S G → Built e B F := by
    refine Nat.strong_induction_on n ?_
    intro n ih S G hN hS hG
    by_cases he : S = B
    · subst S
      have hh := built_family hG
      rw [← h.family,Finset.insert_eq_of_mem hz] at hh
      exact hh ▸ hG
    have hlt : S ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hS,he⟩
    have hf (P : Finset A) (hP : P ∈ B \ S) : ∀ x ∈ G, Disjoint P x := by
      intro x hx
      apply Finset.disjoint_left.mpr
      intro i hi hx'
      obtain ⟨Q,hQ,hiQ⟩ := Finset.mem_biUnion.mp (built_support hG x hx hx')
      obtain ⟨hPB,hPN⟩ := Finset.mem_sdiff.mp hP
      have he : P ≠ Q := fun he => hPN (he.symm ▸ hQ)
      exact Finset.disjoint_left.mp (h.disj hPB (hS hQ) he) hi hiQ
    have hNext : ∃ P ∈ B \ S, e P ∈ G := by
      by_cases hne : S.Nonempty
      · obtain ⟨Q,hQ,P,hP,x,hx⟩ := h.conn S hlt hne
        obtain ⟨hQx,hPx⟩ := Finset.mem_inter.mp hx
        have hGx : x ∈ G := by
          rw [built_family hG]
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨Q,hQ,hQx⟩)
        have he := face_free_eq (h.anchors P (Finset.mem_sdiff.mp hP).1) hPx (hf P hP x hGx)
        exact ⟨P,hP,he ▸ hGx⟩
      · have hh : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hF' : (∅ : Finset A) ∈ B.biUnion (fun P => face P (e P)) := h.family ▸ hz
        obtain ⟨P,hP,hPa⟩ := Finset.mem_biUnion.mp hF'
        have he := face_free_eq (h.anchors P hP) hPa (Finset.disjoint_empty_right _)
        have hzg : (∅ : Finset A) ∈ G := by rw [built_family hG]; exact Finset.mem_insert_self _ _
        exact ⟨P,Finset.mem_sdiff.mpr ⟨hP,by simp [hh]⟩,he ▸ hzg⟩
    obtain ⟨P,hP,hep⟩ := hNext
    obtain ⟨hpB,hpS⟩ := Finset.mem_sdiff.mp hP
    have hh : B \ insert P S = (B \ S).erase P := by
      ext x
      simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
      tauto
    have hstrict : (B \ insert P S).card < n := by
      rw [hh,Finset.card_erase_of_mem hP,hN]
      have hpos := Finset.card_pos.mpr ⟨P,hP⟩
      omega
    exact ih _ hstrict _ _ rfl (Finset.insert_subset_iff.mpr ⟨hpB,hS⟩)
      (Built.add hG hpS hep (hf P hP))
  exact grow _ ∅ {∅} rfl (Finset.empty_subset _) Built.root

private theorem erase_face {A : Type} [DecidableEq A] {B e x : Finset A} {i : A}
    (hd : Disjoint B e) (hi : i ∈ B) (hx : x ∈ face B e) : x.erase i ∈ face B e := by
  apply (mem_face hd).mpr
  calc
    _ = x\B := by
      ext z
      simp only [Finset.mem_sdiff,Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun he => h.2 (he.symm ▸ hi),h.1⟩,h.2⟩⟩
    _ = _ := (mem_face hd).mp hx

private theorem edge_own {A : Type} [DecidableEq A] {e : Finset A → Finset A}
    {S F : Bank A} (h : Built e S F) :
    ∀ (x : Finset A) (i : A), x ∈ F → i ∉ x → insert i x ∈ F →
      ∃ P ∈ S, i ∈ P ∧ x ∈ face P (e P) ∧ insert i x ∈ face P (e P) := by
  induction h with
  | root =>
    intro x i hx hi hy
    have hn := Finset.mem_singleton.mp hy
    have hi' : i ∈ (∅ : Finset A) := hn ▸ Finset.mem_insert_self _ _
    exact (Finset.notMem_empty _ hi').elim
  | @add P S F h hP he hfree ih =>
    intro x i hx hi hy
    by_cases hY : insert i x ∈ F
    · have hX : x ∈ F := by
        rcases Finset.mem_union.mp hx with h | h
        · exact h
        · have hD : Disjoint P x := Finset.disjoint_left.mpr fun j hj hj' =>
            Finset.disjoint_left.mp (hfree _ hY) hj (Finset.mem_insert_of_mem hj')
          rw [face_free_eq (hfree _ he) h hD]
          exact he
      obtain ⟨B,hB,hiB,hs₁,hs₂⟩ := ih x i hX hi hY
      exact ⟨B,Finset.mem_insert_of_mem hB,hiB,hs₁,hs₂⟩
    · have hYY := (Finset.mem_union.mp hy).resolve_left hY
      have hiP : i ∈ P := by
        rcases Finset.mem_union.mp hx with hX | hX
        · by_contra hI
          have e1 : Disjoint P (insert i x) := Finset.disjoint_left.mpr fun j hj hj' =>
            (Finset.mem_insert.mp hj').elim (fun hi => hI (hi ▸ hj))
              (fun hx => Finset.disjoint_left.mp (hfree _ hX) hj hx)
          exact hY ((face_free_eq (hfree _ he) hYY e1).symm ▸ he)
        · by_contra hI
          have he' := ((mem_face (hfree _ he)).mp hYY).trans ((mem_face (hfree _ he)).mp hX).symm
          have hj : i ∈ insert i x \ P := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,hI⟩
          exact hi ((Finset.mem_sdiff.mp (he' ▸ hj)).1)
      refine ⟨P,Finset.mem_insert_self _ _,hiP,?_,hYY⟩
      simpa only [Finset.erase_insert hi] using erase_face (hfree _ he) hiP hYY

private theorem insert_face {A : Type} [DecidableEq A] {B e x : Finset A} {i : A}
    (hd : Disjoint B e) (hi : i ∈ B) (hx : x ∈ face B e) : insert i x ∈ face B e := by
  apply (mem_face hd).mpr
  calc
    _ = x \ B := by
      ext z
      simp only [Finset.mem_sdiff,Finset.mem_insert]
      exact ⟨fun h => ⟨h.1.resolve_left (fun he => h.2 (he.symm ▸ hi)),h.2⟩,
        fun h => ⟨Or.inr h.1,h.2⟩⟩
    _ = _ := (mem_face hd).mp hx

private theorem face_tail {A : Type} [DecidableEq A] {B e : Finset A} {i : A}
    (h : Disjoint B e) (hi : i ∈ B) :
    face (B.erase i) e = (face B e).nonMemberSubfamily i := by
  have hB : Disjoint (B.erase i) e := h.mono_left (Finset.erase_subset _ _)
  have hE : i ∉ e := fun he => Finset.disjoint_left.mp h hi he
  ext x
  rw [mem_face hB,Finset.mem_nonMemberSubfamily,mem_face h]
  constructor
  · intro he
    have hx : i ∉ x := fun hx => hE (he ▸ Finset.mem_sdiff.mpr ⟨hx,Finset.notMem_erase _ _⟩)
    have hh : x \ B.erase i = x \ B := by
      ext j
      by_cases hji : j = i
      · subst j
        simp [hx]
      · simp [Finset.mem_sdiff,Finset.mem_erase,hji]
    exact ⟨hh.symm.trans he,hx⟩
  · rintro ⟨he,hx⟩
    have hh : x \ B.erase i = x \ B := by
      ext j
      by_cases hji : j = i
      · subst j
        simp [hx]
      · simp [Finset.mem_sdiff,Finset.mem_erase,hji]
    exact hh.trans he

private theorem face_fixed {A : Type} [DecidableEq A] (B e : Finset A) {i : A}
    (hi : i ∉ B) (x : Finset A) (hx : x ∈ face B e) : i ∈ x ↔ i ∈ e := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  simp [show i ∉ y from fun h => hi (Finset.mem_powerset.mp hy h)]

private theorem face_path {A : Type} [DecidableEq A] {B e : Finset A} (he : Disjoint B e)
    (f : Finset A → Prop) (h : ∀ j ∈ B, ∀ x ∈ face B e, j ∉ x → (f x ↔ f (insert j x))) :
    ∀ x ∈ face B e, f x ↔ f e := by
  intro x
  refine Finset.strongInductionOn x ?_
  intro y ih hy
  by_cases hn : Disjoint B y
  · rw [face_free_eq he hy hn]
  · have hex : ∃ j ∈ B, j ∈ y := by
      by_contra! hh
      exact hn (Finset.disjoint_left.mpr hh)
    obtain ⟨j,hB,hY⟩ := hex
    have hjs : y.erase j ∈ face B e := erase_face he hB hy
    have hf := h j hB _ hjs (Finset.notMem_erase _ _)
    rw [Finset.insert_erase hY] at hf
    exact hf.symm.trans (ih _ (Finset.erase_ssubset hY) hjs)

private theorem connected_remove {A : Type} [DecidableEq A] {B : Bank A}
    {e : Finset A → Finset A} (h : connected B e)
    (hs : ∀ P ∈ B, ∀ Q ∈ B, P ≠ Q →
      (face P (e P) ∩ face Q (e Q)).Nonempty → e P = e Q) : ∀ P ∈ B, ∀ Q ∈ B, e P = e Q := by
  intro P hP Q hQ
  let C := B.filter fun X => e X = e P
  have hS : C ⊆ B := Finset.filter_subset _ _
  have hn : C.Nonempty := ⟨P,Finset.mem_filter.mpr ⟨hP,rfl⟩⟩
  have hC : C = B := by
    by_contra hne
    obtain ⟨x,hx,y,hy,hxy⟩ := h C (Finset.ssubset_iff_subset_ne.mpr ⟨hS,hne⟩) hn
    obtain ⟨hyB,hyn⟩ := Finset.mem_sdiff.mp hy
    have hxy' : x ≠ y := fun e => hyn (e ▸ hx)
    exact hyn (Finset.mem_filter.mpr ⟨hyB,(hs x (hS hx) y hyB hxy' hxy).symm.trans (Finset.mem_filter.mp hx).2⟩)
  exact ((Finset.mem_filter.mp (hC.symm ▸ hQ)).2).symm

private theorem face_low_unique {A : Type} [DecidableEq A] {B C a c x y : Finset A}
    (hB : Disjoint B a) (hC : Disjoint C c) (hBC : Disjoint B C)
    (hx : x ∈ face B a) (hy : y ∈ face B a) (hxC : x ∈ face C c) (hyC : y ∈ face C c) :
    x = y := by
  ext i
  by_cases hi : i ∈ B
  · have hn : i ∉ C := fun h => Finset.disjoint_left.mp hBC hi h
    exact (face_fixed C c hn x hxC).trans (face_fixed C c hn y hyC).symm
  · exact (face_fixed B a hi x hx).trans (face_fixed B a hi y hy).symm

private theorem face_without_point {A : Type} [DecidableEq A] {B a z : Finset A}
    (hd : Disjoint B a) (hz : z ∈ face B a) (f : Finset A → Prop)
    (h : ∀ j ∈ B, ∀ x ∈ face B a, j ∉ x → x ≠ z → insert j x ≠ z → (f x ↔ f (insert j x))) :
    ∃ t ∈ face B a, ∀ x ∈ face B a, x ≠ z → (f x ↔ f t) := by
  classical
  let t := a ∪ (B \ z)
  have ht : t ∈ face B a := Finset.mem_image.mpr
    ⟨B\z,Finset.mem_powerset.mpr Finset.sdiff_subset,rfl⟩
  refine ⟨t,ht,?_⟩
  let same (x : Finset A) := B.filter (fun j => (j ∈ x ↔ j ∈ z))
  have diff (x : Finset A) (hx : x ∈ face B a) (hn : x ≠ t) :
      ∃ j ∈ B, (j ∈ x ↔ j ∈ z) := by
    by_contra h'
    apply hn
    ext j
    by_cases hj : j ∈ B
    · have hIna : j ∉ a := fun ha => Finset.disjoint_left.mp hd hj ha
      have hh : j ∈ x ↔ j ∉ z := by
        have hne : ¬ (j ∈ x ↔ j ∈ z) := fun he => h' ⟨j,hj,he⟩
        by_cases hZ : j ∈ z
        · simpa [hZ] using hne
        · simpa [hZ] using hne
      exact hh.trans (by simp [t,hIna,hj])
    · exact (face_fixed B a hj x hx).trans (face_fixed B a hj t ht).symm
  have GO (n : Nat) : ∀ x ∈ face B a, x ≠ z → (same x).card = n → (f x ↔ f t) := by
    refine Nat.strong_induction_on n ?_
    intro n ih x hx hxz hN
    by_cases hx' : x = t
    · subst x
      rfl
    obtain ⟨j,hj,he⟩ := diff x hx hx'
    let y := if j ∈ x then x.erase j else insert j x
    have hy : y ∈ face B a := by
      unfold y
      split
      · exact erase_face hd hj hx
      · exact insert_face hd hj hx
    have hsame : same y = (same x).erase j := by
      ext k
      simp only [same,Finset.mem_filter,Finset.mem_erase]
      by_cases hk : k = j
      · subst k
        by_cases hJ : j ∈ x
        · have hz' := he.mp hJ
          simp [y,hJ,hz']
        · have hz' : j ∉ z := fun hh => hJ (he.mpr hh)
          simp [y,hJ,hz']
      · by_cases hJ : j ∈ x <;> simp [y,hJ,hk,Finset.mem_insert,Finset.mem_erase]
    have hyv : y ≠ z := by
      intro hz'
      have hmem : j ∈ same y := by
        rw [hz']
        exact Finset.mem_filter.mpr ⟨hj,Iff.rfl⟩
      rw [hsame] at hmem
      exact Finset.notMem_erase _ _ hmem
    have hlt : (same y).card < n := by
      have hc : j ∈ same x := Finset.mem_filter.mpr ⟨hj,he⟩
      rw [hsame,Finset.card_erase_of_mem hc,hN]
      have hh := Finset.card_pos.mpr ⟨j,hc⟩
      omega
    have hstep : f x ↔ f y := by
      by_cases hJ : j ∈ x
      · have hY : y = x.erase j := ite_eq_left hJ
        have hn : j ∉ y := hY.symm ▸ Finset.notMem_erase _ _
        have he : insert j y = x := by rw [hY,Finset.insert_erase hJ]
        have hh := h j hj y hy hn hyv (he.symm ▸ hxz)
        rw [he] at hh
        exact hh.symm
      · have hY : y = insert j x := ite_eq_right hJ
        have hh := h j hj x hx hJ hxz (hY ▸ hyv)
        rw [hY]
        exact hh
    exact hstep.trans (ih _ hlt y hy hyv rfl)
  exact fun x hx hne => GO _ x hx hne rfl

private theorem undo {A : Type} [Fintype A] [DecidableEq A] {b t : Nat} {F B : Bank A} {i : A}
    {e : Finset A → Finset A} (ht : 0 < t) (hz : ∅ ∈ F)
    (hC : Cover b t (Down.compression i F) B e)
    (hEq : ∀ j, (edges (Down.compression i F) j).card = (edges F j).card) :
    ∃ a, Cover b t F B a := by
  classical
  obtain ⟨C,hCB,hiC⟩ := Finset.mem_biUnion.mp (hC.axes.symm ▸ Finset.mem_univ i)
  let V := Down.compression i F
  have hv0 : ∅ ∈ V := (low_shift (Finset.notMem_empty _)).mpr (Or.inl hz)
  have built : Built e B V := build_from_cover hC hv0
  have cdis (P : Finset A) (hP : P ∈ B) (hn : P ≠ C) : Disjoint P C := hC.disj hP hCB hn
  have no_i (P : Finset A) (hP : P ∈ B) (hn : P ≠ C) : i ∉ P :=
    fun h => Finset.disjoint_left.mp (cdis P hP hn) h hiC
  have hV : V = B.biUnion (fun P => face P (e P)) := hC.family
  have inV (P : Finset A) (hp : P ∈ B) (x : Finset A) (hx : x ∈ face P (e P)) : x ∈ V := by
    rw [hV]
    exact Finset.mem_biUnion.mpr ⟨P,hp,hx⟩
  have upper (x : Finset A) (hx : x ∈ V) (hix : i ∈ x) : x ∈ face C (e C) := by
    have he : x.erase i ∈ V := compression_lower F i x hx
    have hh : insert i (x.erase i) ∈ V := by rw [Finset.insert_erase hix]; exact hx
    obtain ⟨P,hP,hiP,_,hP'⟩ := edge_own built _ i he (Finset.notMem_erase _ _) hh
    have hPC : P = C := by by_contra h; exact no_i P hP h hiP
    subst P
    rwa [Finset.insert_erase hix] at hP'
  have low_except (P : Finset A) (hP : P ∈ B) (hn : P ≠ C) : i ∉ e P := by
    intro H
    let x := e P
    let y := e P ∪ P
    have hx : x ∈ face P (e P) := mem_anchor _ _
    have hy : y ∈ face P (e P) := Finset.mem_image.mpr ⟨P,Finset.mem_powerset_self _,rfl⟩
    have hxC := upper x (inV _ hP _ hx) H
    have hyC := upper y (inV _ hP _ hy) (Finset.mem_union_left _ H)
    have ee := ((mem_face (hC.anchors C hCB)).mp hxC).trans ((mem_face (hC.anchors C hCB)).mp hyC).symm
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (by rw [hC.sizes P hP]; exact ht)
    have hnj : j ∉ C := fun hf => Finset.disjoint_left.mp (cdis P hP hn) hj hf
    have hyj : j ∈ y\C := Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hj,hnj⟩
    have hxj := (Finset.mem_sdiff.mp (ee.symm ▸ hyj)).1
    exact Finset.disjoint_left.mp (hC.anchors P hP) hj hxj
  let lowC := face (C.erase i) (e C)
  have hLow : lowC = (face C (e C)).nonMemberSubfamily i := face_tail (hC.anchors C hCB) hiC
  let R := B.erase C
  let lifted (x : Finset A) := insert i x ∈ F
  have lowC_no (x : Finset A) (hx : x ∈ lowC) : i ∉ x := by
    rw [hLow] at hx
    exact (Finset.mem_nonMemberSubfamily.mp hx).2
  have lowC_pair (x : Finset A) (hx : x ∈ lowC) : x ∈ F ∧ insert i x ∈ F := by
    have hX : x ∈ face C (e C) := (Finset.mem_nonMemberSubfamily.mp (hLow ▸ hx)).1
    exact (high_shift (lowC_no x hx)).mp (inV C hCB _ (insert_face (hC.anchors C hCB) hiC hX))
  have no_high (x : Finset A) (hx : i ∉ x) (hn : x ∉ lowC) : insert i x ∉ V := by
    intro h
    have hp := upper (insert i x) h (Finset.mem_insert_self _ _)
    have he := erase_face (hC.anchors C hCB) hiC hp
    rw [Finset.erase_insert hx] at he
    exact hn (hLow.symm ▸ Finset.mem_nonMemberSubfamily.mpr ⟨he,hx⟩)
  let Rest := R.biUnion (fun P => face P (e P))
  have rest_low (x : Finset A) (hx : x ∈ Rest) : i ∉ x ∧ x ∈ V := by
    obtain ⟨P,hP,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hNe,hPB⟩ := Finset.mem_erase.mp hP
    exact ⟨fun h => low_except P hPB hNe ((face_fixed P _ (no_i P hPB hNe) x hx).mp h),
      inV P hPB x hx⟩
  have low_ofC (x : Finset A) (hx : x ∈ face C (e C)) (hi : i ∉ x) : x ∈ lowC :=
    hLow.symm ▸ Finset.mem_nonMemberSubfamily.mpr ⟨hx,hi⟩
  have C_oflow (x : Finset A) (hx : x ∈ lowC) : x ∈ face C (e C) :=
    (Finset.mem_nonMemberSubfamily.mp (hLow ▸ hx)).1
  have onRest (P : Finset A) (hp : P ∈ R) (x : Finset A) (hx : x ∈ face P (e P)) : i ∉ x ∧ x ∈ V :=
    rest_low x (Finset.mem_biUnion.mpr ⟨P,hp,hx⟩)
  have stable (P : Finset A) (hp : P ∈ R) :
      ∃ bit : Bool, ∀ x ∈ face P (e P), x ∉ lowC → (lifted x ↔ bit = true) := by
    obtain ⟨hNe,hPB⟩ := Finset.mem_erase.mp hp
    have hStep (j : A) (hj : j ∈ P) (x : Finset A) (hx : x ∈ face P (e P))
        (hJ : j ∉ x) (hX : x ∉ lowC) (hY : insert j x ∉ lowC) :
        lifted x ↔ lifted (insert j x) := by
      have hy := insert_face (hC.anchors P hPB) hj hx
      have hhX := onRest P hp x hx
      have hhY := onRest P hp _ hy
      have hne : i ≠ j := fun he => no_i P hPB hNe (he.symm ▸ hj)
      exact same_single_fibers F hne (hEq j) hhX.1 hJ hhX.2 hhY.2
        (no_high x hhX.1 hX) (no_high _ hhY.1 hY)
    by_cases hI : (face P (e P) ∩ lowC).Nonempty
    · obtain ⟨z,hz⟩ := hI
      obtain ⟨hzP,hzC⟩ := Finset.mem_inter.mp hz
      have hU (x : Finset A) (hx : x ∈ face P (e P)) : x ∉ lowC ↔ x ≠ z := by
        constructor
        · intro hh he
          exact hh (he.symm ▸ hzC)
        · intro hh hl
          exact hh (face_low_unique (hC.anchors P hPB) (hC.anchors C hCB) (cdis P hPB hNe)
            hx hzP (C_oflow x hl) (C_oflow z hzC))
      obtain ⟨u,hu,h⟩ := face_without_point (hC.anchors P hPB) hzP lifted
        (fun j hj x hx hjx he hy => hStep j hj x hx hjx ((hU x hx).mpr he)
          ((hU _ (insert_face (hC.anchors P hPB) hj hx)).mpr hy))
      exact ⟨decide (lifted u),fun x hx hn => (h x hx ((hU x hx).mp hn)).trans (by simp)⟩
    · have hn (x : Finset A) (hx : x ∈ face P (e P)) : x ∉ lowC :=
        fun h => hI ⟨x,Finset.mem_inter.mpr ⟨hx,h⟩⟩
      have he := face_path (hC.anchors P hPB) lifted (fun j hj x hx hjx =>
        hStep j hj x hx hjx (hn x hx) (hn _ (insert_face (hC.anchors P hPB) hj hx)))
      exact ⟨decide (lifted (e P)),fun x hx _ => (he x hx).trans (by simp)⟩
  let bit (P : R) := Classical.choose (stable P.val P.property)
  have bit_spec (P : R) := Classical.choose_spec (stable P.val P.property)
  let a (P : Finset A) := if hp : P ∈ R then if bit ⟨P,hp⟩ then insert i (e P) else e P else e P
  have aC : a C = e C := by simp [a,R]
  have a_eq (P : R) : a P.val = if bit P then insert i (e P.val) else e P.val := by
    unfold a
    rw [dite_eq_left P.property]
  have aD (P : Finset A) (hP : P ∈ B) : Disjoint P (a P) := by
    by_cases h : P ∈ R
    · rw [a_eq (⟨P,h⟩ : R)]
      by_cases he : bit ⟨P,h⟩ = true
      · simp only [he,ite_true]
        have hn : i ∉ P := no_i P hP (Finset.mem_erase.mp h).1
        exact Finset.disjoint_left.mpr fun j hj hI => (Finset.mem_insert.mp hI).elim
          (fun hh => hn (hh ▸ hj)) (fun hh => Finset.disjoint_left.mp (hC.anchors P hP) hj hh)
      · rw [ite_eq_right he]
        exact hC.anchors P hP
    · unfold a
      rw [dite_eq_right h]
      exact hC.anchors P hP
  let move (P : R) (x : Finset A) := if bit P then insert i x else x
  have img (P : R) : face P.val (a P.val) = (face P.val (e P.val)).image (move P) := by
    have he (y : Finset A) : a P.val ∪ y = move P (e P.val ∪ y) := by
      rw [a_eq P]
      unfold move
      cases bit P <;> simp [Finset.insert_union]
    simp only [face,Finset.image_image]
    congr 1
    funext y
    exact he y
  have moved (P : R) (x : Finset A) (hx : x ∈ face P.val (e P.val)) :
      move P x ∈ face P.val (a P.val) := by
    rw [img]
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have lifted_mem (P : R) (x : Finset A) (hx : x ∈ face P.val (e P.val)) : move P x ∈ F := by
    by_cases hM : x ∈ lowC
    · have hF := lowC_pair x hM
      unfold move
      split
      · exact hF.2
      · exact hF.1
    · have hOn := onRest P.val P.property x hx
      have hSpec := bit_spec P x hx hM
      by_cases hBit : bit P = true
      · unfold move
        rw [ite_eq_left hBit]
        exact hSpec.mpr hBit
      · unfold move
        rw [ite_eq_right hBit]
        exact ((low_shift hOn.1).mp hOn.2).resolve_right (fun h => hBit (hSpec.mp h))
  have rest_find (x : Finset A) (hx : x ∈ V) (hi : i ∉ x) (hN : x ∉ lowC) :
      ∃ P : R, x ∈ face P.val (e P.val) := by
    obtain ⟨P,hPB,hP⟩ := Finset.mem_biUnion.mp (hV ▸ hx)
    have hNe : P ≠ C := fun he => hN (low_ofC x (he ▸ hP) hi)
    exact ⟨⟨P,Finset.mem_erase.mpr ⟨hNe,hPB⟩⟩,hP⟩
  refine ⟨a,⟨hC.card,hC.sizes,hC.axes,hC.disj,aD,?_,?_⟩⟩
  · ext x
    rw [Finset.mem_biUnion]
    constructor
    · intro hx
      by_cases hi : i ∈ x
      · let y := x.erase i
        have eX : insert i y = x := Finset.insert_erase hi
        have hn : i ∉ y := Finset.notMem_erase _ _
        have hy := (low_shift hn).mpr (Or.inr (eX.symm ▸ hx))
        by_cases hL : y ∈ lowC
        · refine ⟨C,hCB,?_⟩
          rw [aC,← eX]
          exact insert_face (hC.anchors C hCB) hiC (C_oflow y hL)
        · obtain ⟨P,hP⟩ := rest_find y hy hn hL
          have hF : lifted y := by change insert i y ∈ F; exact eX.symm ▸ hx
          have he := (bit_spec P y hP hL).mp hF
          refine ⟨P.val,Finset.mem_of_mem_erase P.property,?_⟩
          have hh := moved P y hP
          unfold move at hh
          rw [ite_eq_left he,eX] at hh
          exact hh
      · have hy := (low_shift hi).mpr (Or.inl hx)
        by_cases hL : x ∈ lowC
        · exact ⟨C,hCB,aC.symm ▸ C_oflow x hL⟩
        · obtain ⟨P,hP⟩ := rest_find x hy hi hL
          have hN : ¬ lifted x := fun h => no_high x hi hL ((high_shift hi).mpr ⟨hx,h⟩)
          have hbit : bit P ≠ true := fun h => hN ((bit_spec P x hP hL).mpr h)
          have hh := moved P x hP
          unfold move at hh
          rw [ite_eq_right hbit] at hh
          exact ⟨P.val,Finset.mem_of_mem_erase P.property,hh⟩
    · rintro ⟨P,hP,hx⟩
      by_cases h : P = C
      · subst P
        rw [aC] at hx
        by_cases hi : i ∈ x
        · have he := erase_face (hC.anchors C hCB) hiC hx
          have hn : i ∉ x.erase i := Finset.notMem_erase _ _
          have hh := (lowC_pair _ (low_ofC _ he hn)).2
          rwa [Finset.insert_erase hi] at hh
        · exact (lowC_pair _ (low_ofC _ hx hi)).1
      · let Q : R := ⟨P,Finset.mem_erase.mpr ⟨h,hP⟩⟩
        change x ∈ face Q.val (a Q.val) at hx
        rw [img Q] at hx
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
        exact lifted_mem Q v hv
  · intro S hS hNe
    obtain ⟨P,hP,Q,hQ,x,hx⟩ := hC.conn S hS hNe
    obtain ⟨hXP,hXQ⟩ := Finset.mem_inter.mp hx
    obtain ⟨hQB,hQS⟩ := Finset.mem_sdiff.mp hQ
    have hPB := hS.le hP
    have through (X : R) (hx : x ∈ face X.val (e X.val)) (hCore : x ∈ lowC) :
        (face X.val (a X.val) ∩ face C (a C)).Nonempty := by
      refine ⟨move X x,Finset.mem_inter.mpr ⟨moved X x hx,?_⟩⟩
      rw [aC]
      unfold move
      split
      · exact insert_face (hC.anchors C hCB) hiC (C_oflow x hCore)
      · exact C_oflow x hCore
    by_cases hPC : P = C
    · subst P
      let Y : R := ⟨Q,Finset.mem_erase.mpr ⟨fun h => hQS (h.symm ▸ hP),hQB⟩⟩
      have hl := low_ofC x hXP (onRest Q Y.property x hXQ).1
      exact ⟨C,hP,Q,hQ,by rw [Finset.inter_comm]; exact through Y hXQ hl⟩
    · let X : R := ⟨P,Finset.mem_erase.mpr ⟨hPC,hPB⟩⟩
      by_cases hQC : Q = C
      · subst Q
        exact ⟨P,hP,C,hQ,through X hXP (low_ofC x hXQ (onRest P X.property x hXP).1)⟩
      let Y : R := ⟨Q,Finset.mem_erase.mpr ⟨hQC,hQB⟩⟩
      by_cases hl : x ∈ lowC
      · by_cases hc : C ∈ S
        · exact ⟨C,hc,Q,hQ,by rw [Finset.inter_comm]; exact through Y hXQ hl⟩
        · exact ⟨P,hP,C,Finset.mem_sdiff.mpr ⟨hCB,hc⟩,through X hXP hl⟩
      · have he : (bit X = true) ↔ (bit Y = true) :=
          ((bit_spec X x hXP hl).symm.trans (bit_spec Y x hXQ hl))
        have hh : bit X = bit Y := by
          cases h₁ : bit X <;> cases h₂ : bit Y <;> simp [h₁,h₂] at he ⊢
        have hMove : move X x = move Y x := by unfold move; rw [hh]
        exact ⟨P,hP,Q,hQ,move X x,Finset.mem_inter.mpr ⟨moved X x hXP,hMove.symm ▸ moved Y x hXQ⟩⟩

private theorem classify {A : Type} [Fintype A] [DecidableEq A] (b t : Nat)
    (hb : 0 < b) (ht : 0 < t) (ha : Fintype.card A = b*t) (F : Bank A) (hs : sharp b t F) :
    (∀ i, (edges F i).card = 2^(t-1)) ∧ ∃ B e, Cover b t F B e := by
  classical
  have go (S : Finset A) :
      ∀ F : Bank A, sharp b t F → (∀ i ∉ S, lower_closed F i) →
        (∀ i, (edges F i).card = 2^(t-1)) ∧ ∃ B e, Cover b t F B e := by
    refine Finset.induction_on S ?_ ?_
    · intro F hF h
      exact ideal_cover b t hb ht ha hF (ideal_of_all (fun i => h i (by simp)))
    · intro i S hi ih F hF hPrev
      let V := Down.compression i F
      have hV : sharp b t V := ⟨(low_shift (Finset.notMem_empty _)).mpr (Or.inl hF.1),
        (Down.card_compression _ _).trans hF.2.1,
        fun j => (hF.2.2 j).trans (edges_le_shift F i j)⟩
      have hAll (j : A) (hj : j ∉ S) : lower_closed V j := by
        by_cases he : j = i
        · subst j
          exact compression_lower F i
        · exact compression_preserves i j (hPrev j (by simp [he,hj]))
      obtain ⟨hEq,B,e,hCover⟩ := ih V hV hAll
      have hOld (j : A) : (edges F j).card = 2^(t-1) := by
        exact le_antisymm ((edges_le_shift F i j).trans_eq (hEq j)) (hF.2.2 j)
      obtain ⟨a,ha'⟩ := undo ht hF.1 hCover (fun j => (hEq j).trans (hOld j).symm)
      exact ⟨hOld,B,a,ha'⟩
  exact go Finset.univ F hs (by simp)


open Finset

private def flip {A : Type} [DecidableEq A] (x : Finset A) (i : A) :=
  if i ∈ x then x.erase i else insert i x

private theorem mem_flip {A : Type} [DecidableEq A] (x : Finset A) (i j : A) :
    j ∈ flip x i ↔ if j=i then j∉x else j∈x := by
  by_cases h : j=i
  · subst j
    by_cases hi : i∈x <;> simp [flip,hi]
  · by_cases hi : i∈x <;> simp [flip,hi,h]

private theorem flip_twice {A : Type} [DecidableEq A] (x : Finset A) (i : A) :
    flip (flip x i) i = x := by
  ext j
  by_cases h : j=i <;> simp [mem_flip,h]

private theorem flip_face {A : Type} [DecidableEq A] {P e x : Finset A} {i : A}
    (h : Disjoint P e) (hi : i∈P) (hx : x∈face P e) : flip x i ∈ face P e := by
  by_cases H : i∈x
  · simpa [flip,H] using erase_face h hi hx
  · simpa [flip,H] using insert_face h hi hx

private theorem owner {A : Type} [DecidableEq A] {e : Finset A → Finset A}
    {B V : Bank A} (h : Built e B V) {x : Finset A} {i : A}
    (hx : x∈V) (hf : flip x i∈V) :
    ∃ P∈B, i∈P ∧ x∈face P (e P) ∧ flip x i∈face P (e P) := by
  by_cases hi : i∈x
  · have H : insert i (x.erase i) = x := insert_erase hi
    have hf' : x.erase i∈V := by simpa [flip,hi] using hf
    obtain ⟨P,hP,hiP,ha,hb⟩ := edge_own h (x.erase i) i hf' (notMem_erase _ _)
      (H.symm ▸ hx)
    exact ⟨P,hP,hiP,H ▸ hb,by simpa [flip,hi] using ha⟩
  · simpa [flip,hi] using edge_own h x i hx hi (by simpa [flip,hi] using hf)

private def graft {A : Type} [DecidableEq A] (P e x : Finset A) := e ∪ (x ∩ P)

private theorem graft_face {A : Type} [DecidableEq A] (P e x : Finset A) :
    graft P e x ∈ face P e :=
  mem_image.mpr ⟨x∩P,mem_powerset.mpr inter_subset_right,rfl⟩

private theorem graft_read {A : Type} [DecidableEq A] {P e x : Finset A} {i : A}
    (h : Disjoint P e) (hi : i∈P) : i∈graft P e x ↔ i∈x := by
  simp [graft,hi,show i∉e from fun he => disjoint_left.mp h hi he]

private theorem graft_eq {A : Type} [DecidableEq A] {P e x : Finset A}
    (h : Disjoint P e) (hx : x∈face P e) : graft P e x=x := by
  ext i
  by_cases hi : i∈P
  · exact graft_read h hi
  · simp [graft,hi,(face_fixed P e hi x hx)]

private theorem built_covers {A : Type} [DecidableEq A] {e : Finset A → Finset A}
    {B V : Bank A} (h : Built e B V) (hB : B.Nonempty) {x : Finset A} (hx : x∈V) :
    ∃ P∈B, x∈face P (e P) := by
  induction h with
  | root => simp at hB
  | @add P S F h hP he hfree ih =>
    rcases mem_union.mp hx with hx | hx
    · by_cases hne : S.Nonempty
      · obtain ⟨Q,hQ,hx⟩ := ih hne hx
        exact ⟨Q,mem_insert_of_mem hQ,hx⟩
      · have H : F = {∅} := by rw [built_family h,not_nonempty_iff_eq_empty.mp hne]; simp
        rw [H,mem_singleton] at hx he
        exact ⟨P,mem_insert_self _ _,(hx.trans he.symm).symm ▸ mem_anchor P (e P)⟩
    · exact ⟨P,mem_insert_self _ _,hx⟩

private theorem disjoint_anchor {A : Type} [DecidableEq A] {e : Finset A → Finset A}
    {B V : Bank A} (h : Built e B V) : ∀ P∈B, Disjoint P (e P) := by
  induction h with
  | root => simp
  | @add Q S F h hQ he hf ih =>
    intro P hP
    rcases mem_insert.mp hP with rfl | hP
    · exact hf _ he
    · exact ih P hP

private theorem exit_face {A : Type} [DecidableEq A] {e : Finset A → Finset A}
    {B V : Bank A} (h : Built e B V) (hn : ∀ P∈B, P.Nonempty)
    (hd : (↑B : Set (Finset A)).PairwiseDisjoint id) :
    ∀ P∈B, ∀ x∈V, x∉face P (e P) → ∃ i∉P, flip (graft P (e P) x) i∈V := by
  induction h with
  | root => simp
  | @add Q S F h hQ he hfree ih =>
    intro P hP x hx hout
    by_cases hpq : P=Q
    · subst P
      have hxF := (mem_union.mp hx).resolve_right hout
      have hS : S.Nonempty := by
        by_contra H
        have hF : F = {∅} := by rw [built_family h,not_nonempty_iff_eq_empty.mp H]; simp
        rw [hF,mem_singleton] at hxF he
        exact hout ((hxF.trans he.symm).symm ▸ mem_anchor Q (e Q))
      obtain ⟨P,hP,hP'⟩ := built_covers h hS he
      obtain ⟨i,hi⟩ := hn P (mem_insert_of_mem hP)
      have hdiff : Q≠P := fun he => hQ (he.symm ▸ hP)
      have hiQ : i∉Q := fun hiQ => disjoint_left.mp
        (hd (mem_insert_self _ _) (mem_insert_of_mem hP) hdiff) hiQ hi
      have hG : graft Q (e Q) x = e Q := by
        have E : x∩Q = ∅ := eq_empty_iff_forall_notMem.mpr
          fun i hi => disjoint_left.mp (hfree x hxF) (mem_inter.mp hi).2 (mem_inter.mp hi).1
        rw [graft,E,union_empty]
      have hflip := flip_face (disjoint_anchor h _ hP) hi hP'
      refine ⟨i,hiQ,?_⟩
      rw [hG]
      apply mem_union_left
      rw [built_family h]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨P,hP,hflip⟩)
    · have hPS := (mem_insert.mp hP).resolve_left hpq
      have hNS : ∀ P∈S, (P : Finset A).Nonempty := fun P hP => hn P (mem_insert_of_mem hP)
      have hDS : (↑S : Set (Finset A)).PairwiseDisjoint id :=
        fun U hU R hR hne => hd (mem_insert_of_mem hU) (mem_insert_of_mem hR) hne
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨i,hi,hf⟩ := ih hNS hDS P hPS x hx hout
        exact ⟨i,hi,mem_union_left _ hf⟩
      · have hdPQ := hd hP (mem_insert_self _ _) hpq
        have hG : graft P (e P) x = graft P (e P) (e Q) := by
          unfold graft
          congr 1
          ext i
          by_cases hi : i∈P
          · simp [hi,face_fixed Q (e Q) (fun h => disjoint_left.mp hdPQ hi h) x hx]
          · simp [hi]
        by_cases H : e Q ∈ face P (e P)
        · have HP : Disjoint P (e P) := disjoint_anchor h _ hPS
          obtain ⟨i,hi⟩ := hn Q (mem_insert_self _ _)
          refine ⟨i,fun H => disjoint_left.mp hdPQ H hi,?_⟩
          rw [hG,graft_eq HP H]
          exact mem_union_right _ (flip_face (hfree _ he) hi (mem_anchor Q (e Q)))
        · obtain ⟨i,hi,hf⟩ := ih hNS hDS P hPS _ he H
          exact ⟨i,hi,hG ▸ mem_union_left _ hf⟩

private noncomputable def atRow {A : Type} [DecidableEq A] (B : Bank A)
    (e : Finset A → Finset A) (x : Finset A) : Bank A := by
  classical exact B.filter (fun P => x∈face P (e P))

private theorem atRow_iff {A : Type} [DecidableEq A] {B : Bank A}
    {e : Finset A → Finset A} {x P : Finset A} : P∈atRow B e x ↔ P∈B ∧ x∈face P (e P) := by
  simp [atRow]

private theorem joint_two {A : Type} [DecidableEq A] {B : Bank A}
    {e : Finset A → Finset A} {p P Q : Finset A} (hP : P∈B) (hQ : Q∈B) (hne : P≠Q)
    (hp : p∈face P (e P)) (hq : p∈face Q (e Q)) : 2 ≤ (atRow B e p).card :=
  Nat.succ_le_of_lt (Finset.one_lt_card.mpr
    ⟨P,atRow_iff.mpr ⟨hP,hp⟩,Q,atRow_iff.mpr ⟨hQ,hq⟩,hne⟩)

private theorem cover_mem {A : Type} [DecidableEq A] [Fintype A]
    {b t : ℕ} {B V : Bank A} {e : Finset A → Finset A}
    (h : Cover b t V B e) {x : Finset A} :
    x∈V ↔ ∃ P∈B, x∈face P (e P) := by rw [h.family,mem_biUnion]

private theorem graft_joint {A : Type} [DecidableEq A] [Fintype A]
    {b t : ℕ} {B V : Bank A} {e : Finset A → Finset A}
    (h : Cover b t V B e) (ht : 0<t) (hb : Built e B V)
    {P x : Finset A} (hP : P∈B) (hx : x∈V) (hn : x∉face P (e P)) :
    2 ≤ (atRow B e (graft P (e P) x)).card := by
  have hp := graft_face P (e P) x
  obtain ⟨i,hi,hf⟩ := exit_face hb (fun Q hQ => card_pos.mp ((h.sizes Q hQ).symm ▸ ht))
    h.disj P hP x hx hn
  obtain ⟨Q,hQ,hiQ,hq,_⟩ := owner hb ((cover_mem h).mpr ⟨P,hP,hp⟩) hf
  exact joint_two hP hQ (fun H => hi (H.symm ▸ hiQ)) hp hq

private noncomputable def directions {A : Type} [DecidableEq A] [Fintype A]
    (V : Bank A) (x : Finset A) : Finset A := by
  classical exact univ.filter (fun i => flip x i ∈ V)

private theorem mem_dir {A : Type} [DecidableEq A] [Fintype A]
    {V : Bank A} {x : Finset A} {i : A} : i∈directions V x ↔ flip x i ∈ V := by
  simp [directions]

private theorem degree {A : Type} [DecidableEq A] [Fintype A]
    {b t : ℕ} {B V : Bank A} {e : Finset A → Finset A}
    (h : Cover b t V B e) (ht : 0<t) (hb : Built e B V)
    {x : Finset A} (hx : x∈V) : (directions V x).card / t = (atRow B e x).card := by
  classical
  have he : directions V x = (atRow B e x).biUnion id := by
    ext i
    rw [mem_dir,mem_biUnion]
    constructor
    · intro hi
      obtain ⟨P,hP,hI,hX,_⟩ := owner hb hx hi
      exact ⟨P,atRow_iff.mpr ⟨hP,hX⟩,hI⟩
    · rintro ⟨P,hP,hI⟩
      obtain ⟨hB,hX⟩ := atRow_iff.mp hP
      exact (cover_mem h).mpr ⟨P,hB,flip_face (h.anchors _ hB) hI hX⟩
  rw [he,Finset.card_biUnion (fun P hP Q hQ hpq =>
    h.disj (atRow_iff.mp hP).1 (atRow_iff.mp hQ).1 hpq)]
  have ht' : ∑ P ∈ atRow B e x, (id P).card = ∑ _ ∈ atRow B e x, t :=
    sum_congr rfl fun P hp => h.sizes P (atRow_iff.mp hp).1
  rw [ht',sum_const,nsmul_eq_mul,Nat.cast_id]
  exact Nat.mul_div_cancel _ ht

private def bit {A : Type} [DecidableEq A] (x : Finset A) (i : A) : Bool := decide (i∈x)

private theorem bit_eq {A : Type} [DecidableEq A] {x y : Finset A} {i : A} :
    bit x i = bit y i ↔ (i∈x ↔ i∈y) := by simp [bit,decide_eq_decide]

private theorem bit_other {A : Type} [DecidableEq A] (x : Finset A) {i j : A} (h : j≠i) :
    bit (flip x i) j = bit x j := bit_eq.mpr (by simp [mem_flip,h])

private theorem bit_flipped {A : Type} [DecidableEq A] (x : Finset A) (i : A) :
    bit (flip x i) i = !bit x i := by simp [bit,mem_flip,decide_not]

private abbrev Code (A : Type) := Bool ⊕ (A × Bool)

private def value {A : Type} [DecidableEq A] (x : Finset A) (s : Code A) : Bool :=
  Sum.elim id (fun l => bit x l.1 == l.2) s

private def maj (a b c : Bool) := (a && b) || (a && c) || (b && c)

private theorem maj_first : ∀ a b : Bool, maj a a b = a := by decide +kernel
private theorem maj_mid : ∀ a b : Bool, maj a b a = a := by decide +kernel
private theorem maj_last : ∀ a b : Bool, maj b a a = a := by decide +kernel
private theorem maj_test : ∀ a b c d : Bool,
    (maj a b c == d) = maj (a == d) (b == d) (c == d) := by decide +kernel

private def median {A : Type} [DecidableEq A] (x y z : Finset A) :=
  (x∩y) ∪ (x∩z) ∪ (y∩z)

private theorem bit_median {A : Type} [DecidableEq A] (x y z : Finset A) (i : A) :
    bit (median x y z) i = maj (bit x i) (bit y i) (bit z i) := by
  simp [bit,median,maj,Bool.or_assoc]

private theorem value_median {A : Type} [DecidableEq A] (x y z : Finset A) (s : Code A) :
    value (median x y z) s = maj (value x s) (value y s) (value z s) := by
  cases s with
  | inl b => exact (maj_first b b).symm
  | inr l => change (bit (median x y z) l.1 == l.2) = _
             rw [bit_median,maj_test]
             rfl

private def Closed {A H : Type} [DecidableEq A] (T : Finset A → (H→Bool) → Prop) :=
  ∀ x y z a b c, T x a → T y b → T z c →
    T (median x y z) (fun j => maj (a j) (b j) (c j))

private def allowed {A H : Type} (T : Finset A → (H→Bool) → Prop)
    (j : H) (x : Finset A) (b : Bool) := ∃ a, T x a ∧ a j=b

private theorem pair_trigger {A H : Type} [DecidableEq A] [Fintype A]
    {T : Finset A → (H→Bool) → Prop} (hT : Closed T) (j : H) (b : Bool) (x : Finset A)
    (hx : ∃ a, T x a) (hglob : ∃ y, allowed T j y b) (hbad : ¬ allowed T j x b) :
    ∃ i, ∀ y, bit y i=bit x i → ¬ allowed T j y b := by
  classical
  by_contra! h
  obtain ⟨base,hbase⟩ := hx
  have lift (S : Finset A) : ∃ y, allowed T j y b ∧ ∀ i∈S, bit y i=bit x i := by
    refine Finset.strongInductionOn S ?_
    intro S ih
    by_cases H : 1 < S.card
    · obtain ⟨i,hi,k,hk,hik⟩ := one_lt_card.mp H
      obtain ⟨y,⟨a,ha,he⟩,hy⟩ := ih (S.erase i) (erase_ssubset hi)
      obtain ⟨z,⟨c,hc,he'⟩,hz⟩ := ih (S.erase k) (erase_ssubset hk)
      refine ⟨median x y z,⟨_,hT _ _ _ _ _ _ hbase ha hc,by simp [he,he',maj_last]⟩,?_⟩
      intro u hu
      rw [bit_median]
      by_cases e : u=i
      · subst u
        rw [hz _ (mem_erase.mpr ⟨hik,hu⟩),maj_mid]
      · rw [hy _ (mem_erase.mpr ⟨e,hu⟩),maj_first]
    · by_cases hs : S = ∅
      · obtain ⟨y,hy⟩ := hglob
        exact ⟨y,hy,by simp [hs]⟩
      · obtain ⟨i,hi⟩ := card_eq_one.mp (by have := card_pos.mpr (nonempty_iff_ne_empty.mpr hs); omega : S.card=1)
        obtain ⟨y,hy,ha⟩ := h i
        exact ⟨y,ha,by simp [hi,hy]⟩
  obtain ⟨y,hy,he⟩ := lift univ
  have H : y=x := by ext i; exact bit_eq.mp (he i (mem_univ _))
  exact hbad (H ▸ hy)

private theorem other_bool : ∀ a b : Bool, a≠b → (!a)=b := by decide +kernel
private theorem avoid_bool : ∀ a b : Bool, a≠b → a=(!b) := by decide +kernel
private theorem third_bool : ∀ a b c : Bool, a≠b → c≠b → a=c := by decide +kernel
private theorem no_same_not : ∀ a : Bool, a≠(!a) := by decide +kernel

private theorem witness_bit {A H : Type} {T : Finset A → (H→Bool) → Prop} {j : H}
    {x : Finset A} {b : Bool} (h : ¬allowed T j x b) {a} (ha : T x a) : a j = !b :=
  avoid_bool _ _ (fun e => h ⟨a,ha,e⟩)

private theorem median_graft {A : Type} [DecidableEq A] {P e x y : Finset A}
    (he : Disjoint P e) (hy : y∈face P e) :
    median x y (graft P e x) = graft P e x := by
  ext i
  apply bit_eq.mp
  rw [bit_median]
  by_cases hi : i∈P
  · rw [bit_eq.mpr (graft_read (x := x) he hi),maj_mid]
  · have h := (face_fixed P e hi y hy).trans
        (face_fixed P e hi _ (graft_face P e x)).symm
    rw [bit_eq.mpr h,maj_last]

private theorem one_code {A H : Type} [DecidableEq A] [Fintype A]
    {b t : ℕ} {B V : Bank A} {e : Finset A → Finset A}
    (h : Cover b t V B e) (ht : 0<t) (hb : Built e B V)
    {T : Finset A → (H→Bool) → Prop} (hc : Closed T)
    (proj : ∀ x∈V, ∃ a,T x a)
    (unique : ∀ x∈V, 2 ≤ (atRow B e x).card → ∀ a a', T x a → T x a' → a=a')
    (j : H) : ∃ c : Code A, ∀ x∈V, allowed T j x (value x c) := by
  classical
  by_cases hT : ∀ x∈V, allowed T j x true
  · exact ⟨.inl true,hT⟩
  by_cases hF : ∀ x∈V, allowed T j x false
  · exact ⟨.inl false,hF⟩
  push_neg at hT hF
  obtain ⟨v,hv,hvn⟩ := hT
  obtain ⟨u,hu,hun⟩ := hF
  have glob (a : Bool) : ∃ x, allowed T j x a := by
    cases a with
    | false =>
      obtain ⟨w,hw⟩ := proj v hv
      exact ⟨v,w,hw,witness_bit hvn hw⟩
    | true =>
      obtain ⟨w,hw⟩ := proj u hu
      exact ⟨u,w,hw,witness_bit hun hw⟩
  let has (P : Finset A) (a : Bool) := ∃ x∈face P (e P), ¬allowed T j x a
  have mixed : ∃ P∈B, has P false ∧ has P true := by
    by_contra no
    let U := B.filter (fun P => has P false)
    obtain ⟨D,hD,hDu⟩ := (cover_mem h).mp hu
    obtain ⟨E,hE,hEv⟩ := (cover_mem h).mp hv
    have hDU : D∈U := mem_filter.mpr ⟨hD,u,hDu,hun⟩
    have hEU : E∉U := fun H => no ⟨E,hE,(mem_filter.mp H).2,v,hEv,hvn⟩
    have hUB : U ⊂ B := Finset.ssubset_iff_subset_ne.mpr
      ⟨filter_subset _ _,fun H => hEU (H.symm ▸ hE)⟩
    obtain ⟨P,hP,Q,hQ,x,hx⟩ := h.conn U hUB ⟨D,hDU⟩
    obtain ⟨hPB,hPos⟩ := mem_filter.mp hP
    obtain ⟨hQB,hNeg⟩ := mem_sdiff.mp hQ
    obtain ⟨hxP,hxQ⟩ := mem_inter.mp hx
    have hxV := (cover_mem h).mpr ⟨P,hPB,hxP⟩
    obtain ⟨a,ha⟩ := proj x hxV
    have hjoint := joint_two hPB hQB (fun e => hNeg (e ▸ hP)) hxP hxQ
    have hn : ¬allowed T j x (!(a j)) := by
      rintro ⟨c,hc,hh⟩
      have H := unique x hxV hjoint a c ha hc
      exact no_same_not _ ((congrFun H j).trans hh)
    cases he : a j with
    | false =>
      have H : ¬allowed T j x true := by simpa [he] using hn
      exact no ⟨P,hPB,hPos,x,hxP,H⟩
    | true =>
      have H : ¬allowed T j x false := by simpa [he] using hn
      exact hNeg (mem_filter.mpr ⟨hQB,x,hxQ,H⟩)
  obtain ⟨P,hP,⟨u,hu,hun⟩,⟨v,hv,hvn⟩⟩ := mixed
  have hp := h.anchors P hP
  have hV (x : Finset A) (hx : x∈face P (e P)) : x∈V := (cover_mem h).mpr ⟨P,hP,hx⟩
  obtain ⟨i,hit⟩ := pair_trigger hc j false u (proj _ (hV _ hu)) (glob false) hun
  obtain ⟨k,hkt⟩ := pair_trigger hc j true v (proj _ (hV _ hv)) (glob true) hvn
  have both_bad (x : Finset A) (hx : x∈face P (e P))
      (hi : bit x i=bit u i) (hk : bit x k=bit v k) : False := by
    obtain ⟨w,hw⟩ := proj x (hV x hx)
    cases H : w j with
    | false => exact (hit x hi) ⟨w,hw,H⟩
    | true => exact (hkt x hk) ⟨w,hw,H⟩
  have hiP : i∈P := by
    by_contra H
    exact both_bad v hv (bit_eq.mpr ((face_fixed P (e P) H v hv).trans
      (face_fixed P (e P) H u hu).symm)) rfl
  have he : i=k := by
    by_contra H
    by_cases hd : bit v i=bit u i
    · exact both_bad v hv hd rfl
    · exact both_bad (flip v i) (flip_face hp hiP hv)
        ((bit_flipped _ _).trans (other_bool _ _ hd)) (bit_other _ (Ne.symm H))
  subst k
  have hdiff : bit u i ≠ bit v i := fun H => both_bad u hu rfl H
  let code : Code A := .inr (i,bit u i)
  have predict (x : Finset A) (hx : x∈face P (e P)) (a : H→Bool) (ha : T x a) :
      a j = value x code := by
    by_cases H : bit x i=bit u i
    · exact (witness_bit (hit x H) ha).trans (by simp [code,value,H])
    · have H' : bit x i=bit v i := third_bool _ _ _ H (Ne.symm hdiff)
      exact (witness_bit (hkt x H') ha).trans (by simp [code,value,H])
  refine ⟨code,fun x hx => ?_⟩
  obtain ⟨a,ha⟩ := proj x hx
  by_cases H : x∈face P (e P)
  · exact ⟨a,ha,predict x H a ha⟩
  let p := graft P (e P) x
  have hpF : p∈face P (e P) := graft_face _ _ _
  have hj := graft_joint h ht hb hP hx H
  obtain ⟨c,hc'⟩ := proj p (hV p hpF)
  have feed : ∃ y∈face P (e P), ∃ w, T y w ∧ w j=a j := by
    cases eA : a j with
    | false =>
      obtain ⟨w,hw⟩ := proj v (hV _ hv)
      exact ⟨v,hv,w,hw,witness_bit hvn hw⟩
    | true =>
      obtain ⟨w,hw⟩ := proj u (hV _ hu)
      exact ⟨u,hu,w,hw,witness_bit hun hw⟩
  obtain ⟨y,hy,w,hw,he⟩ := feed
  let ac := fun j => maj (a j) (w j) (c j)
  have haC : T p ac := by
    have H : median x y p = p := median_graft hp hy
    have hc'' := hc x y p a w c ha hw hc'
    rwa [H] at hc''
  have hEq := congrFun (unique p (hV _ hpF) hj ac c haC hc') j
  change maj (a j) (w j) (c j)=c j at hEq
  rw [he,maj_first] at hEq
  have hvx : value p code = value x code := by
    change (bit p i == bit u i) = (bit x i == bit u i)
    rw [bit_eq.mpr (graft_read (x := x) hp hiP)]
  exact ⟨a,ha,hEq.trans ((predict p hpF c hc').trans hvx)⟩

private theorem make_section {A H : Type} [DecidableEq A] [Fintype A]
    [DecidableEq H] [Fintype H] {b t : ℕ} {B V : Bank A} {e : Finset A → Finset A}
    (h : Cover b t V B e) (ht : 0<t) (hb : Built e B V)
    {T : Finset A → (H→Bool) → Prop} (hc : Closed T)
    (proj : ∀ x∈V, ∃ a,T x a)
    (unique : ∀ x∈V, 2 ≤ (atRow B e x).card → ∀ a a', T x a → T x a' → a=a') :
    ∃ s : H → Code A, ∀ x∈V, T x (fun j => value x (s j)) := by
  classical
  have grow (S : Finset H) : ∃ s : H → Code A, ∀ x∈V,
      ∃ a, T x a ∧ ∀ j∈S, a j=value x (s j) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => .inl false,fun x hx => by simpa using proj x hx⟩
    | @insert j S hj ih =>
      obtain ⟨s,hs⟩ := ih
      let U (x : Finset A) (a : H→Bool) := T x a ∧ ∀ j∈S, a j=value x (s j)
      have hUc : Closed U := by
        intro x y z a b c ha hb' hd
        refine ⟨hc _ _ _ _ _ _ ha.1 hb'.1 hd.1,fun j hj => ?_⟩
        simpa only [value_median,ha.2 j hj,hb'.2 j hj,hd.2 j hj]
      obtain ⟨code,hcode⟩ := one_code h ht hb hUc hs
        (fun x hx hx' a c ha hc => unique x hx hx' a c ha.1 hc.1) j
      refine ⟨Function.update s j code,fun x hx => ?_⟩
      obtain ⟨a,⟨ha,ha'⟩,hv⟩ := hcode x hx
      refine ⟨a,ha,fun k hk => ?_⟩
      by_cases hK : k=j
      · subst k
        rwa [Function.update_self]
      · rw [Function.update_of_ne hK]
        exact ha' k ((mem_insert.mp hk).resolve_left hK)
  obtain ⟨s,hs⟩ := grow univ
  refine ⟨s,fun x hx => ?_⟩
  obtain ⟨a,ha,hh⟩ := hs x hx
  have H : a = fun j => value x (s j) := funext (fun j => hh j (mem_univ _))
  exact H ▸ ha

private abbrev Lit (A H : Type) := (A ⊕ H) × Bool
private abbrev Clause (A H : Type) := Lit A H × Lit A H

private def Sat {A H : Type} [DecidableEq A] (F : Finset (Clause A H)) (x : Finset A) (a : H→Bool) :=
  ∀ c ∈ F, Sum.elim (bit x) a c.1.1 ≠ c.1.2 ∨ Sum.elim (bit x) a c.2.1 ≠ c.2.2

private theorem maj_clause : ∀ a b c d e f s t : Bool,
    (a ≠ s ∨ d ≠ t) → (b ≠ s ∨ e ≠ t) → (c ≠ s ∨ f ≠ t) →
      maj a b c ≠ s ∨ maj d e f ≠ t := by decide +kernel

private theorem sat_closed {A H : Type} [DecidableEq A] (F : Finset (Clause A H)) : Closed (Sat F) := by
  intro x y z a b c hx hy hz C hC
  have he (l : A ⊕ H) : Sum.elim (bit (median x y z)) (fun j => maj (a j) (b j) (c j)) l =
      maj (Sum.elim (bit x) a l) (Sum.elim (bit y) b l) (Sum.elim (bit z) c l) := by
    cases l with
    | inl i => exact bit_median _ _ _ _
    | inr j => rfl
  rw [he,he]
  exact maj_clause _ _ _ _ _ _ _ _ (hx C hC) (hy C hC) (hz C hC)

private def coord {A H : Type} (s : H → Code A) : A ⊕ H → Option A :=
  Sum.elim some (fun j => Sum.elim (fun _ => none) (fun l => some l.1) (s j))

private def observe {A H : Type} [DecidableEq A] (s : H → Code A) (x : Finset A) : A ⊕ H → Bool :=
  Sum.elim (bit x) (fun j => value x (s j))

private theorem coord_change {A H : Type} [DecidableEq A] (s : H → Code A) (x : Finset A)
    (i : A) (u : A ⊕ H) (h : observe s (flip x i) u ≠ observe s x u) :
    coord s u = some i := by
  cases u with
  | inl k =>
    by_cases H : k=i
    · subst k; rfl
    · exact (h (bit_other x H)).elim
  | inr j =>
    cases E : s j with
    | inl b => exact (h (by simp [observe,value,E])).elim
    | inr l =>
      by_cases H : l.1=i
      · simp [coord,E,H]
      · exact (h (by simp [observe,value,E,bit_other x H])).elim

private theorem flip_comm {A : Type} [DecidableEq A] (x : Finset A) (i j : A) :
    flip (flip x i) j = flip (flip x j) i := by
  by_cases h : i=j
  · subst j; rfl
  ext k
  by_cases hi : k=i
  · subst k; simp [mem_flip,h]
  by_cases hj : k=j
  · subst k; simp [mem_flip,Ne.symm h]
  · simp [mem_flip,hi,hj]

private theorem common_face_point {A : Type} [DecidableEq A] {P Q e f x y : Finset A}
    (h : Disjoint P Q) (hxp : x∈face P e) (hxq : x∈face Q f)
    (hyp : y∈face P e) (hyq : y∈face Q f) : x=y := by
  ext i
  by_cases hi : i∈P
  · have hn : i∉Q := fun H => disjoint_left.mp h hi H
    exact (face_fixed Q f hn x hxq).trans (face_fixed Q f hn y hyq).symm
  · exact (face_fixed P e hi x hxp).trans (face_fixed P e hi y hyp).symm

private theorem pair_exact {A : Type} [DecidableEq A] {a b i j : A}
    (hi : i∈({a,b} : Finset A)) (hj : j∈({a,b} : Finset A)) (hn : i≠j) :
    ({a,b} : Finset A) = {i,j} := by
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with h | h
  · exact (hn h.symm).elim
  · rw [h]
  · rw [h,pair_comm]
  · exact (hn h.symm).elim

private structure PairSplit {A : Type} [DecidableEq A] (G : Bank A) where
  left : Finset A
  right : Finset A
  ne : left ≠ right
  eq_pair : G = {left,right}

private noncomputable def pairSplit {A : Type} [DecidableEq A] {G : Bank A} (h : G.card=2) : PairSplit G :=
  Classical.choice (by obtain ⟨P,Q,hne,hEq⟩ := card_eq_two.mp h; exact ⟨⟨P,Q,hne,hEq⟩⟩)

private theorem selected_clause {A H : Type} [DecidableEq A] [Fintype A]
    [DecidableEq H] {b t : ℕ} {B V : Bank A} {e : Finset A → Finset A}
    (h : Cover b t V B e) (hb : Built e B V)
    (F : Finset (Clause A H)) (proj : ∀ x, (∃ a, Sat F x a) ↔ x∈V)
    (s : H → Code A) (hs : ∀ x∈V, Sat F x (fun j => value x (s j)))
    {p P Q : Finset A} (hP : P∈atRow B e p) (hQ : Q∈atRow B e p)
    (hpq : P≠Q) {i j : A} (hi : i∈P) (hj : j∈Q) :
    ∃ c : ↥F, ({coord s c.val.1.1, coord s c.val.2.1} : Finset (Option A)) = {some i,some j} := by
  classical
  obtain ⟨hPB,hpP⟩ := atRow_iff.mp hP
  obtain ⟨hQB,hpQ⟩ := atRow_iff.mp hQ
  have hdis := h.disj hPB hQB hpq
  have hij : i≠j := fun h => disjoint_left.mp hdis hi (h.symm ▸ hj)
  let x := flip p i
  let y := flip p j
  let z := flip x j
  have z' : flip y i = z := (flip_comm p j i)
  have hx : x∈V := (cover_mem h).mpr ⟨P,hPB,flip_face (h.anchors P hPB) hi hpP⟩
  have hy : y∈V := (cover_mem h).mpr ⟨Q,hQB,flip_face (h.anchors Q hQB) hj hpQ⟩
  have hn : z∉V := by
    intro hz
    obtain ⟨R,hR,hjR,hxR,_⟩ := owner hb hx hz
    have he : R=Q := by
      by_contra he
      exact disjoint_left.mp (h.disj hR hQB he) hjR hj
    subst R
    have hnq : i∉Q := fun H => disjoint_left.mp hdis hi H
    have hh := bit_eq.mpr ((face_fixed Q (e Q) hnq x hxR).trans
      (face_fixed Q (e Q) hnq p hpQ).symm)
    exact no_same_not _ (hh.symm.trans (bit_flipped p i))
  have fail : ¬ Sat F z (fun t => value z (s t)) := fun H => hn ((proj z).mp ⟨_,H⟩)
  have failed : ∃ c∈F, observe s z c.1.1=c.1.2 ∧ observe s z c.2.1=c.2.2 := by
    by_contra H
    apply fail
    intro c hc
    by_cases A : observe s z c.1.1 = c.1.2
    · exact Or.inr (fun B => H ⟨c,hc,A,B⟩)
    · exact Or.inl A
  obtain ⟨c,hc,h₁,h₂⟩ := failed
  have changed (u : Finset A) (hu : u∈V) (k : A) (he : flip u k = z) :
      some k∈({coord s c.1.1,coord s c.2.1} : Finset (Option A)) := by
    have H : observe s u c.1.1 ≠ c.1.2 ∨ observe s u c.2.1 ≠ c.2.2 := hs u hu c hc
    rw [mem_insert,mem_singleton]
    rcases H with h'|h'
    · exact Or.inl (coord_change s u k _ (fun hu => h' (hu.symm.trans (he.symm ▸ h₁)))).symm
    · exact Or.inr (coord_change s u k _ (fun hu => h' (hu.symm.trans (he.symm ▸ h₂)))).symm
  exact ⟨⟨c,hc⟩,pair_exact (changed y hy i z') (changed x hx j rfl) (by simpa using hij)⟩

private theorem clause_bound {A H : Type} [DecidableEq A] [Fintype A]
    [DecidableEq H] {b t : ℕ} {B V : Bank A} {e : Finset A → Finset A}
    (h : Cover b t V B e) (hb : Built e B V)
    (F : Finset (Clause A H)) (proj : ∀ x, (∃ a, Sat F x a) ↔ x∈V)
    (s : H → Code A) (hs : ∀ x∈V, Sat F x (fun j => value x (s j))) :
    t^2 * (∑ p ∈ V, (atRow B e p).card.choose 2) ≤ F.card := by
  classical
  let K (p : ↥V) := (atRow B e p.val).powersetCard 2
  let split (p : ↥V) (k : ↥(K p)) : PairSplit k.val :=
    pairSplit (mem_powersetCard.mp k.property).2
  let D (p : ↥V) (k : ↥(K p)) := ↥((split p k).left) × ↥((split p k).right)
  let I := Σ p : ↥V, Σ k : ↥(K p), D p k
  have memP (p : ↥V) (k : ↥(K p)) : (split p k).left ∈ atRow B e p.val := by
    apply (mem_powersetCard.mp k.property).1
    exact (congrArg (fun q : Bank A => (split p k).left∈q) (split p k).eq_pair).mpr (by simp)
  have memQ (p : ↥V) (k : ↥(K p)) : (split p k).right ∈ atRow B e p.val := by
    apply (mem_powersetCard.mp k.property).1
    exact (congrArg (fun q : Bank A => (split p k).right∈q) (split p k).eq_pair).mpr (by simp)
  have assign (w : I) : ∃ c : ↥F,
      ({coord s c.val.1.1,coord s c.val.2.1} : Finset (Option A)) = {some w.2.2.1.val,some w.2.2.2.val} :=
    selected_clause h hb F proj s hs (memP w.1 w.2.1) (memQ w.1 w.2.1) (split w.1 w.2.1).ne
      w.2.2.1.property w.2.2.2.property
  let f (w : I) : ↥F := Classical.choose (assign w)
  have f_spec (w : I) : ({coord s (f w).val.1.1,coord s (f w).val.2.1} : Finset (Option A)) =
      {some w.2.2.1.val,some w.2.2.2.val} := Classical.choose_spec (assign w)
  have every (i : A) : ∃ P∈B, i∈P := by
    have h' : i∈B.biUnion id := h.axes.symm ▸ mem_univ i
    exact mem_biUnion.mp h'
  let ofAxis (i : A) := Classical.choose (every i)
  have axis_spec {i : A} {P : Finset A} (hP : P∈B) (hi : i∈P) : ofAxis i = P := by
    obtain ⟨hA,hiA⟩ := Classical.choose_spec (every i)
    by_contra! H
    exact disjoint_left.mp (h.disj hA hP H) hiA hi
  have f_inj : Function.Injective f := by
    rintro ⟨p,k,i,j⟩ ⟨p',k',i',j'⟩ he
    have axes : ({(i : A),(j : A)} : Finset A) = {(i' : A),(j' : A)} := by
      have H := (f_spec ⟨p,k,i,j⟩).symm.trans ((congrArg (fun c : ↥F =>
        ({coord s c.val.1.1,coord s c.val.2.1} : Finset (Option A))) he).trans (f_spec ⟨p',k',i',j'⟩))
      ext x
      have H' := congrArg (fun q : Finset (Option A) => some x∈q) H
      simpa only [mem_insert,mem_singleton,Option.some.injEq] using Iff.of_eq H'
    have blocks : k.val=k'.val := by
      have H := congrArg (fun q : Finset A => q.image ofAxis) axes
      simp only [image_insert,image_singleton,
        axis_spec (atRow_iff.mp (memP p k)).1 i.property,
        axis_spec (atRow_iff.mp (memQ p k)).1 j.property,
        axis_spec (atRow_iff.mp (memP p' k')).1 i'.property,
        axis_spec (atRow_iff.mp (memQ p' k')).1 j'.property] at H
      exact (split p k).eq_pair.trans (H.trans (split p' k').eq_pair.symm)
    have qP : (split p k).left∈atRow B e p'.val := by
      apply (mem_powersetCard.mp k'.property).1
      rw [← blocks]
      exact (congrArg (fun q : Bank A => (split p k).left∈q) (split p k).eq_pair).mpr (by simp)
    have qQ : (split p k).right∈atRow B e p'.val := by
      apply (mem_powersetCard.mp k'.property).1
      rw [← blocks]
      exact (congrArg (fun q : Bank A => (split p k).right∈q) (split p k).eq_pair).mpr (by simp)
    have dj := h.disj (atRow_iff.mp (memP p k)).1 (atRow_iff.mp (memQ p k)).1 (split p k).ne
    have rows : p=p' := Subtype.ext (common_face_point dj
      (atRow_iff.mp (memP p k)).2 (atRow_iff.mp (memQ p k)).2
      (atRow_iff.mp qP).2 (atRow_iff.mp qQ).2)
    subst p'
    have kk : k=k' := Subtype.ext blocks
    subst k'
    have hi : i.val=i'.val := by
      have H : i.val ∈ ({i'.val,j'.val} : Finset A) := axes ▸ mem_insert_self _ _
      rcases mem_insert.mp H with H|H
      · exact H
      · exact (disjoint_left.mp dj i.property ((mem_singleton.mp H).symm ▸ j'.property)).elim
    have hj : j.val=j'.val := by
      have H : j.val ∈ ({i'.val,j'.val} : Finset A) := axes ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp H with H|H
      · exact (disjoint_left.mp dj (H.symm ▸ i'.property) j.property).elim
      · exact mem_singleton.mp H
    have HI : i=i' := Subtype.ext hi
    have HJ : j=j' := Subtype.ext hj
    subst i'; subst j'; rfl
  have count_cell (p : ↥V) (k : ↥(K p)) : Nat.card (D p k) = t^2 := by
    change Nat.card (↥((split p k).left) × ↥((split p k).right)) = _
    rw [Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
      Fintype.card_coe,Fintype.card_coe,h.sizes _ (atRow_iff.mp (memP p k)).1,
      h.sizes _ (atRow_iff.mp (memQ p k)).1,pow_two]
  have count_row (p : ↥V) : Nat.card (Σ k : ↥(K p), D p k) =
      t^2 * (atRow B e p.val).card.choose 2 := by
    rw [Nat.card_sigma]
    simp_rw [count_cell]
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_coe]
    unfold K
    rw [card_powersetCard,mul_comm]
  have cardI : Nat.card I = t^2 * (∑ p ∈ V, (atRow B e p).card.choose 2) := by
    dsimp only [I]
    rw [Nat.card_sigma]
    simp_rw [count_row]
    rw [sum_coe_sort V (fun p => t^2 * (atRow B e p).card.choose 2),← Finset.mul_sum]
  have hle := Nat.card_le_card_of_injective f f_inj
  rwa [cardI,Nat.card_eq_fintype_card,Fintype.card_coe] at hle

private def shift {A : Type} [DecidableEq A] (r x : Finset A) : Finset A :=
  (r \ x) ∪ (x \ r)

private theorem bit_shift {A : Type} [DecidableEq A] (r x : Finset A) (i : A) :
    bit (shift r x) i = Bool.xor (bit r i) (bit x i) := by
  by_cases hr : i∈r <;> by_cases hx : i∈x <;> simp [bit,shift,hr,hx]

private theorem shift_twice {A : Type} [DecidableEq A] (r x : Finset A) :
    shift r (shift r x)=x := by
  ext i
  apply bit_eq.mp
  rw [bit_shift,bit_shift]
  cases bit r i <;> cases bit x i <;> rfl

private theorem shift_inj {A : Type} [DecidableEq A] (r : Finset A) :
    Function.Injective (shift r) := by
  intro x y H
  exact (shift_twice r x).symm.trans ((congrArg (shift r) H).trans (shift_twice r y))

private theorem shift_flip {A : Type} [DecidableEq A] (r x : Finset A) (i : A) :
    shift r (flip x i) = flip (shift r x) i := by
  ext k
  apply bit_eq.mp
  by_cases H : k=i
  · subst k
    rw [bit_shift,bit_flipped,bit_flipped,bit_shift]
    cases bit r i <;> cases bit x i <;> rfl
  · rw [bit_shift,bit_other _ H,bit_other _ H,bit_shift]

private theorem shift_mem {A : Type} [DecidableEq A] (r : Finset A) (V : Bank A) (x : Finset A) :
    x ∈ V.image (shift r) ↔ shift r x∈V := by
  constructor
  · rintro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa only [shift_twice] using hy
  · intro h
    exact mem_image.mpr ⟨shift r x,h,shift_twice r x⟩

private def rotateEdge {A : Type} [DecidableEq A] (r : Finset A) (i : A) (x : Finset A) :=
  shift r (if i∈r then flip x i else x)

private theorem rot_bit {A : Type} [DecidableEq A] (r : Finset A) (i : A) (x : Finset A) :
    bit (rotateEdge r i x) i = bit x i := by
  by_cases H : i∈r
  · have h : bit r i=true := by simp [bit,H]
    rw [rotateEdge,if_pos H,bit_shift,bit_flipped,h]
    cases bit x i <;> rfl
  · have h : bit r i=false := by simp [bit,H]
    rw [rotateEdge,if_neg H,bit_shift,h]
    cases bit x i <;> rfl

private theorem rot_flip {A : Type} [DecidableEq A] (r : Finset A) (i : A) (x : Finset A) :
    flip (rotateEdge r i x) i = rotateEdge r i (flip x i) := by
  by_cases H : i∈r
  · simp [rotateEdge,H,← shift_flip,flip_twice]
  · simp [rotateEdge,H,← shift_flip]

private theorem rot_twice {A : Type} [DecidableEq A] (r : Finset A) (i : A) (x : Finset A) :
    rotateEdge r i (rotateEdge r i x) = x := by
  by_cases H : i∈r
  · simp [rotateEdge,H,← shift_flip,flip_twice,shift_twice]
  · simp [rotateEdge,H,shift_twice]

private theorem edge_iff {A : Type} [DecidableEq A] {V : Bank A} {x : Finset A} {i : A} :
    x∈edges V i ↔ x∈V ∧ i∉x ∧ flip x i∈V := by
  by_cases H : i∈x <;> simp [mem_edges,flip,H]

private theorem shift_edges {A : Type} [DecidableEq A] (V : Bank A) (r : Finset A) (i : A) :
    (edges (V.image (shift r)) i).card = (edges V i).card := by
  let W := V.image (shift r)
  let R := rotateEdge r i
  have through (x : Finset A) : R x∈edges W i ↔ x∈edges V i := by
    have h := (bit_eq.mp (rot_bit r i x)).not
    rw [edge_iff,edge_iff,rot_flip, h]
    unfold W R rotateEdge
    simp only [shift_mem,shift_twice]
    by_cases H : i∈r
    · simp only [if_pos H,flip_twice]
      tauto
    · simp only [if_neg H]
  have img : edges W i = (edges V i).image R := by
    ext x
    constructor
    · intro hx
      have hR : R (R x)=x := rot_twice r i x
      exact mem_image.mpr ⟨R x,(through (R x)).mp (by rwa [hR]),hR⟩
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (through y).mpr hy
  change (edges W i).card=_
  rw [img,card_image_of_injOn]
  exact fun x _ y _ he => (rot_twice r i x).symm.trans ((congrArg R he).trans (rot_twice r i y))

private theorem shift_directions {A : Type} [DecidableEq A] [Fintype A]
    (V : Bank A) (r x : Finset A) :
    directions (V.image (shift r)) (shift r x) = directions V x := by
  ext i
  simp only [mem_dir,←shift_flip,shift_mem,shift_twice]

private noncomputable def cost {A : Type} [DecidableEq A] [Fintype A] (V : Bank A) (t : ℕ) :=
  t^2 * (∑ p ∈ V, ((directions V p).card / t).choose 2)

private theorem shift_cost {A : Type} [DecidableEq A] [Fintype A]
    (V : Bank A) (r : Finset A) (t : ℕ) :
    cost (V.image (shift r)) t = cost V t := by
  classical
  unfold cost
  rw [Finset.sum_image (fun a _ b _ h => shift_inj r h)]
  simp only [shift_directions]

private def renameLit {A H : Type} [DecidableEq A] (r : Finset A) (c : Lit A H) : Lit A H :=
  (c.1,Sum.elim (fun i => Bool.xor (bit r i) c.2) (fun _ => c.2) c.1)

private def renameClause {A H : Type} [DecidableEq A] (r : Finset A) (c : Clause A H) : Clause A H :=
  (renameLit r c.1,renameLit r c.2)

private theorem renameLit_twice {A H : Type} [DecidableEq A] (r : Finset A) (c : Lit A H) :
    renameLit r (renameLit r c)=c := by
  obtain ⟨u,b⟩ := c
  cases u with
  | inl i =>
    change (Sum.inl i,Bool.xor (bit r i) (Bool.xor (bit r i) b)) = (Sum.inl i,b)
    cases bit r i <;> cases b <;> rfl
  | inr j => rfl

private theorem renameClause_inj {A H : Type} [DecidableEq A] (r : Finset A) :
    Function.Injective (renameClause (H := H) r) := by
  intro a b he
  simpa [renameClause,renameLit_twice] using congrArg (renameClause r) he

private theorem xor_ne : ∀ a b c : Bool, (b ≠ Bool.xor a c) ↔ (Bool.xor a b ≠ c) := by decide +kernel
private theorem xor_beq : ∀ a b c : Bool, (b == Bool.xor a c) = (Bool.xor a b == c) := by decide +kernel

private theorem sat_rename {A H : Type} [DecidableEq A] [DecidableEq H]
    (r : Finset A) (F : Finset (Clause A H)) (x : Finset A) (a : H→Bool) :
    Sat (F.image (renameClause r)) x a ↔ Sat F (shift r x) a := by
  have He (l : Lit A H) :
      (Sum.elim (bit x) a (renameLit r l).1 ≠ (renameLit r l).2) ↔
        (Sum.elim (bit (shift r x)) a l.1 ≠ l.2) := by
    obtain ⟨u,b⟩ := l
    cases u with
    | inl i =>
      change (bit x i ≠ Bool.xor (bit r i) b) ↔ (bit (shift r x) i ≠ b)
      rw [bit_shift]
      exact xor_ne _ _ _
    | inr j => rfl
  constructor
  · intro h c hc
    have hh := h (renameClause r c) (mem_image_of_mem _ hc)
    exact hh.imp (He c.1).mp (He c.2).mp
  · intro h c hc
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
    exact (h d hd).imp (He d.1).mpr (He d.2).mpr

private def restore {A : Type} [DecidableEq A] (r : Finset A) (c : Code A) : Code A :=
  Sum.elim Sum.inl (fun l => .inr (l.1,Bool.xor (bit r l.1) l.2)) c

private theorem restore_val {A : Type} [DecidableEq A] (r x : Finset A) (c : Code A) :
    value x (restore r c) = value (shift r x) c := by
  cases c with
  | inl b => rfl
  | inr l =>
    change (bit x l.1 == Bool.xor (bit r l.1) l.2) = (bit (shift r x) l.1 == l.2)
    rw [bit_shift]
    exact xor_beq _ _ _

private theorem solve_bank {A H : Type} [DecidableEq A] [Fintype A]
    [DecidableEq H] [Fintype H] (b t : ℕ) (hb : 0<b) (ht : 0<t)
    (hA : Fintype.card A = b*t) (V : Bank A) (hV : V.card = 1+b*(2^t-1))
    (loads : ∀ i : A, 2^(t-1) ≤ (edges V i).card)
    (F : Finset (Clause A H)) (proj : ∀ x, (∃ a, Sat F x a) ↔ x∈V)
    (unique : ∀ p∈V, 2 ≤ (directions V p).card/t → ∃! a, Sat F p a) :
    (∃ s : H → Code A, ∀ x, Sat F x (fun j => value x (s j)) ↔ x∈V) ∧ cost V t ≤ F.card := by
  classical
  have hN : 0 < V.card := by omega
  obtain ⟨r,hr⟩ := card_pos.mp hN
  let W := V.image (shift r)
  let G := F.image (renameClause r)
  have hW : (∅ : Finset A)∈W := (shift_mem _ _ _).mpr (by simpa [shift] using hr)
  have hCard : W.card = V.card := card_image_of_injective _ (shift_inj r)
  have hSharp : sharp b t W := ⟨hW,hCard.trans hV,fun i => by
    rw [show (edges W i).card = (edges V i).card from shift_edges V r i]
    exact loads i⟩
  obtain ⟨_,B,e,hB⟩ := classify b t hb ht hA W hSharp
  have bw := build_from_cover hB hW
  have pg (x : Finset A) : (∃ a, Sat G x a) ↔ x∈W := by
    change (∃ a, Sat (F.image (renameClause r)) x a) ↔ x∈V.image (shift r)
    simp only [sat_rename,shift_mem,proj]
  have ug (x : Finset A) (hx : x∈W) (hj : 2 ≤ (atRow B e x).card)
      (a a' : H→Bool) (h₁ : Sat G x a) (h₂ : Sat G x a') : a=a' := by
    have hd := degree hB ht bw hx
    have he : directions W x = directions V (shift r x) := by
      simpa only [shift_twice] using shift_directions V r (shift r x)
    rw [he] at hd
    obtain ⟨z,_,hz⟩ := unique _ ((shift_mem r V x).mp hx) (hd.symm ▸ hj)
    exact (hz _ ((sat_rename r F x a).mp h₁)).trans (hz _ ((sat_rename r F x a').mp h₂)).symm
  obtain ⟨s,hs⟩ := make_section hB ht bw (sat_closed G) (fun x hx => (pg x).mpr hx) ug
  constructor
  · refine ⟨restore r ∘ s,fun x => ⟨fun h => (proj x).mp ⟨_,h⟩,?_⟩⟩
    intro hx
    have hw : shift r x∈W := mem_image_of_mem _ hx
    have H := (sat_rename r F (shift r x) _).mp (hs (shift r x) hw)
    simpa only [Function.comp_apply,restore_val,shift_twice] using H
  · calc
      cost V t = cost W t := (shift_cost V r t).symm
      _ = t^2 * (∑ p ∈ W, (atRow B e p).card.choose 2) := by
        unfold cost
        apply congrArg (fun k : ℕ => t^2*k)
        exact sum_congr rfl (fun p hp => congrArg (fun d : ℕ => d.choose 2) (degree hB ht bw hp))
      _ ≤ G.card := clause_bound hB bw G pg s hs
      _ = F.card := card_image_of_injective _ (renameClause_inj r)


open Finset

private abbrev PD {A : Type} (B : Bank A) := (↑B : Set (Finset A)).PairwiseDisjoint id

private theorem inside_built {A : Type} [DecidableEq A] {e : Finset A → Finset A} {B V : Bank A}
    (h : Built e B V) {P p : Finset A} (hP : P∈B) (hp : p∈face P (e P)) : p∈V := by
  rw [built_family h]
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨P,hP,hp⟩)

private theorem built_zero {A : Type} [DecidableEq A] {e : Finset A → Finset A} {B V : Bank A}
    (h : Built e B V) : ∅∈V := by
  rw [built_family h]
  exact mem_insert_self _ _

private theorem outside_bit {A : Type} [DecidableEq A] {P e x : Finset A} {i : A}
    (hx : x∈face P e) (hi : i∉P) : bit x i=bit e i :=
  bit_eq.mpr (face_fixed P e hi x hx)

private theorem bit_separates {A : Type} [DecidableEq A] {x y : Finset A} (h : x≠y) :
    ∃ i, bit x i≠bit y i := by
  classical
  by_contra hn
  apply h
  ext i
  apply bit_eq.mp
  by_contra hi
  exact hn ⟨i,hi⟩

private theorem face_separates {A : Type} [DecidableEq A] {P e x y : Finset A}
    (hx : x∈face P e) (hy : y∈face P e) (h : x≠y) :
    ∃ i∈P,bit x i≠bit y i := by
  obtain ⟨i,hi⟩ := bit_separates h
  exact ⟨i,by
    by_contra hp
    exact hi ((outside_bit hx hp).trans (outside_bit hy hp).symm),hi⟩

private theorem first_axis {A : Type} [DecidableEq A] {e : Finset A → Finset A} {B V : Bank A}
    (hb : Built e B V) : PD B → ∀ p∈V,∀ x∈V,p≠x →
      ∃ P∈B, p∈face P (e P) ∧ ∃ i∈P,bit x i≠bit p i := by
  induction hb with
  | root => simp
  | @add Q B V hb hQ hq hfree ih =>
    intro hd p hp x hx hne
    have hD : PD B := fun X hX Y hY hxy => hd (mem_insert_of_mem hX) (mem_insert_of_mem hY) hxy
    have localQ (hp : p∈face Q (e Q)) (hx : x∈face Q (e Q)) :
        ∃ P∈insert Q B,p∈face P (e P) ∧ ∃ i∈P,bit x i≠bit p i :=
      ⟨Q,mem_insert_self _ _,hp,face_separates hx hp hne.symm⟩
    rcases mem_union.mp hp with hp|hp
    · rcases mem_union.mp hx with hx|hx
      · obtain ⟨P,hP,hp',i,hi,hxi⟩ := ih hD p hp x hx hne
        exact ⟨P,mem_insert_of_mem hP,hp',i,hi,hxi⟩
      · by_cases he : p=e Q
        · exact localQ (he.symm ▸ mem_anchor Q (e Q)) hx
        · obtain ⟨P,hP,hp',i,hi,hxi⟩ := ih hD p hp (e Q) hq he
          have hiQ : i∉Q := fun hqi => disjoint_left.mp
            (hd (mem_insert_of_mem hP) (mem_insert_self _ _) (fun h => hQ (h ▸ hP))) hi hqi
          rw [←outside_bit hx hiQ] at hxi
          exact ⟨P,mem_insert_of_mem hP,hp',i,hi,hxi⟩
    · rcases mem_union.mp hx with hx|hx
      · by_cases he : p=e Q
        · have hOld : p∈V := he.symm ▸ hq
          obtain ⟨P,hP,hp',i,hi,hxi⟩ := ih hD p hOld x hx hne
          exact ⟨P,mem_insert_of_mem hP,hp',i,hi,hxi⟩
        · obtain ⟨i,hi,hdiff⟩ := face_separates (mem_anchor Q (e Q)) hp (Ne.symm he)
          have hxi : i∉x := fun H => disjoint_left.mp (hfree x hx) hi H
          have hei : i∉e Q := fun H => disjoint_left.mp (hfree (e Q) hq) hi H
          have E : bit x i=bit (e Q) i := by simp [bit,hxi,hei]
          exact ⟨Q,mem_insert_self _ _,hp,i,hi,fun H => hdiff (E.symm.trans H)⟩
      · exact localQ hp hx

private def NoCross {A : Type} [DecidableEq A] (e : Finset A → Finset A) (B : Bank A)
    (x : Finset A) : Prop :=
  ∀ P∈B,∀ Q∈B,P≠Q → ∀ p∈face P (e P),p∈face Q (e Q) →
    ∀ i∈P,∀ j∈Q,bit x i=bit p i ∨ bit x j=bit p j

private theorem noCross_of_mem {A : Type} [DecidableEq A] {e : Finset A → Finset A} {B V : Bank A}
    (hb : Built e B V) : PD B → ∀ x∈V,NoCross e B x := by
  induction hb with
  | root => simp [NoCross]
  | @add R B V hb hR hr hfree ih =>
    intro hd x hx P hp Q hq hne p hpP hpQ i hi j hj
    have hD : PD B := fun X hX Y hY hxy => hd (mem_insert_of_mem hX) (mem_insert_of_mem hY) hxy
    have newClause (T : Finset A) (hT : T∈B) (hpR : p∈face R (e R)) (hpT : p∈face T (e T))
        (u : A) (hu : u∈R) (v : A) (hv : v∈T) : bit x u=bit p u ∨ bit x v=bit p v := by
      have hPV := inside_built hb hT hpT
      have hpa : p=e R := face_free_eq (hfree _ hr) hpR (hfree _ hPV)
      rcases mem_union.mp hx with hx|hx
      · exact Or.inl (by
          have hxu : u∉x := fun H => disjoint_left.mp (hfree x hx) hu H
          have hpu : u∉p := fun H => disjoint_left.mp (hfree p hPV) hu H
          simp [bit,hxu,hpu])
      · right
        rw [hpa]
        apply outside_bit hx
        intro hn
        exact disjoint_left.mp
          (hd (mem_insert_of_mem hT) (mem_insert_self _ _) (fun he => hR (he ▸ hT))) hv hn
    rcases mem_insert.mp hp with he|hP
    · subst P
      exact newClause Q ((mem_insert.mp hq).resolve_left hne.symm) hpP hpQ i hi j hj
    · rcases mem_insert.mp hq with he|hQ
      · subst Q
        exact (newClause P hP hpQ hpP j hj i hi).elim Or.inr Or.inl
      · rcases mem_union.mp hx with hx|hx
        · exact ih hD x hx P hP Q hQ hne p hpP hpQ i hi j hj
        · have oldOutside (T : Finset A) (ht : T∈B) (u : A) (hu : u∈T) : u∉R :=
            fun H => disjoint_left.mp
              (hd (mem_insert_of_mem ht) (mem_insert_self _ _) (fun he => hR (he ▸ ht))) hu H
          rw [outside_bit hx (oldOutside _ hP _ hi),outside_bit hx (oldOutside _ hQ _ hj)]
          exact ih hD (e R) hr P hP Q hQ hne p hpP hpQ i hi j hj

private theorem mem_of_noCross {A : Type} [DecidableEq A] {e : Finset A → Finset A} {B V : Bank A}
    (hb : Built e B V) : PD B → ∀ x, x⊆B.biUnion id → NoCross e B x → x∈V := by
  classical
  induction hb with
  | root => simp
  | @add R B V hb hR hr hfree ih =>
    intro hd x hx hc
    have hD : PD B := fun X hX Y hY hxy => hd (mem_insert_of_mem hX) (mem_insert_of_mem hY) hxy
    let y := x\R
    have hy : y⊆B.biUnion id := by
      intro i hi
      obtain ⟨hI,hout⟩ := mem_sdiff.mp hi
      have HH := hx hI
      rw [biUnion_insert] at HH
      exact (mem_union.mp HH).resolve_left hout
    have hcY : NoCross e B y := by
      intro P hp Q hq hPQ p hpP hpQ i hi j hj
      have read (T : Finset A) (ht : T∈B) (s : A) (hs : s∈T) : bit y s=bit x s := by
        apply bit_eq.mpr
        have hn : s∉R := fun H => disjoint_left.mp
          (hd (mem_insert_of_mem ht) (mem_insert_self _ _) (fun he => hR (he ▸ ht))) hs H
        simp [y,hn]
      rw [read P hp i hi,read Q hq j hj]
      exact hc P (mem_insert_of_mem hp) Q (mem_insert_of_mem hq) hPQ p hpP hpQ i hi j hj
    have hyV : y∈V := ih hD y hy hcY
    by_cases h : Disjoint R x
    · exact mem_union_left _ ((Finset.sdiff_eq_self_iff_disjoint.mpr h.symm) ▸ hyV)
    · have hxy : y=e R := by
        by_contra hn
        obtain ⟨P,hP,hface,i,hi,hdiff⟩ := first_axis hb hD (e R) hr y hyV (Ne.symm hn)
        obtain ⟨j,hj,hjx⟩ := Finset.not_disjoint_iff.mp h
        have hPR : P≠R := fun H => hR (H ▸ hP)
        have hIR : i∉R := fun H => disjoint_left.mp
          (hd (mem_insert_of_mem hP) (mem_insert_self _ _) hPR) hi H
        have he : bit y i=bit x i := bit_eq.mpr (by simp [y,hIR])
        have hJ : j∉e R := fun H => disjoint_left.mp (hfree _ hr) hj H
        rcases hc P (mem_insert_of_mem hP) R (mem_insert_self _ _) hPR (e R)
          hface (mem_anchor R (e R)) i hi j hj with hI|hJ'
        · exact hdiff (he.trans hI)
        · exact hJ ((bit_eq.mp hJ').mp hjx)
      exact mem_union_right _ ((mem_face (hfree _ hr)).mpr hxy)

private noncomputable abbrev Choices {A : Type} [DecidableEq A] (B : Bank A) (e : Finset A→Finset A) (p : Finset A) :=
  (atRow B e p).powersetCard 2

private noncomputable def splitAt {A : Type} [DecidableEq A] {B : Bank A} {e : Finset A→Finset A}
    {p : Finset A} (k : ↥(Choices B e p)) : PairSplit k.val :=
  pairSplit (mem_powersetCard.mp k.property).2

private abbrev Cell {A : Type} [DecidableEq A] {B : Bank A} {e : Finset A→Finset A}
    {p : Finset A} (k : ↥(Choices B e p)) :=
  ↥((splitAt k).left) × ↥((splitAt k).right)

private abbrev Corners {A : Type} [DecidableEq A] (B V : Bank A) (e : Finset A→Finset A) :=
  Σ p : ↥V, Σ k : ↥(Choices B e p.val), Cell k

private theorem split_mem {A : Type} [DecidableEq A] {B : Bank A} {e : Finset A→Finset A}
    {p : Finset A} (k : ↥(Choices B e p)) :
    (splitAt k).left∈atRow B e p ∧ (splitAt k).right∈atRow B e p := by
  have hs := (mem_powersetCard.mp k.property).1
  rw [(splitAt k).eq_pair] at hs
  exact ⟨hs (mem_insert_self _ _),hs (mem_insert_of_mem (mem_singleton_self _))⟩

private theorem pair_roles {A : Type} [DecidableEq A] {B : Bank A} (s : PairSplit B)
    {P Q : Finset A} (he : B={P,Q}) :
    (s.left=P ∧ s.right=Q) ∨ (s.left=Q ∧ s.right=P) := by
  have hEq : ({s.left,s.right}:Bank A)={P,Q} := s.eq_pair.symm.trans he
  have hL : s.left∈({P,Q}:Bank A) := hEq ▸ mem_insert_self _ _
  have hR : s.right∈({P,Q}:Bank A) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at hL hR
  rcases hL with ha|ha <;> rcases hR with hb|hb
  · exact (s.ne (ha.trans hb.symm)).elim
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact (s.ne (ha.trans hb.symm)).elim

private theorem choice_pair {A : Type} [DecidableEq A]
    {B : Bank A} {e : Finset A→Finset A} {p P Q : Finset A}
    (hP : P∈atRow B e p) (hQ : Q∈atRow B e p) (hne : P≠Q) :
    ({P,Q}:Bank A)∈Choices B e p := by
  apply mem_powersetCard.mpr
  refine ⟨?_,by simp [hne]⟩
  intro S hS
  simp only [mem_insert,mem_singleton] at hS
  rcases hS with rfl|rfl <;> assumption

private theorem check_corners {A : Type} [DecidableEq A] {B V : Bank A} {e : Finset A→Finset A}
    (hb : Built e B V) {x : Finset A}
    (h : ∀ a : Corners B V e,
      bit x a.2.2.1.val=bit a.1.val a.2.2.1.val ∨ bit x a.2.2.2.val=bit a.1.val a.2.2.2.val) :
    NoCross e B x := by
  intro P hP Q hQ hpq p hp hq i hi j hj
  let pV : ↥V := ⟨p,inside_built hb hP hp⟩
  let k : ↥(Choices B e p) :=
    ⟨{P,Q},choice_pair (atRow_iff.mpr ⟨hP,hp⟩) (atRow_iff.mpr ⟨hQ,hq⟩) hpq⟩
  rcases pair_roles (splitAt k) (show k.val={P,Q} from rfl) with ⟨hL,hR⟩|⟨hL,hR⟩
  · exact h ⟨pV,k,⟨i,hL.symm ▸ hi⟩,⟨j,hR.symm ▸ hj⟩⟩
  · exact (h ⟨pV,k,⟨j,hL.symm ▸ hj⟩,⟨i,hR.symm ▸ hi⟩⟩).elim Or.inr Or.inl

private theorem one_corner {A : Type} [DecidableEq A] {B V : Bank A} {e : Finset A→Finset A}
    {x : Finset A} (h : NoCross e B x) (a : Corners B V e) :
    bit x a.2.2.1.val=bit a.1.val a.2.2.1.val ∨ bit x a.2.2.2.val=bit a.1.val a.2.2.2.val := by
  obtain ⟨hL,hR⟩ := split_mem a.2.1
  exact h _ (atRow_iff.mp hL).1 _ (atRow_iff.mp hR).1 (splitAt a.2.1).ne
    _ (atRow_iff.mp hL).2 (atRow_iff.mp hR).2 _ a.2.2.1.property _ a.2.2.2.property

private def skippedCell {A : Type} [DecidableEq A] {B V : Bank A} {e : Finset A→Finset A}
    (L R : Bank A) (a : Corners B V e) : Prop :=
  a.1.val=∅ ∧ ∃ P∈L, ∃ Q∈R, a.2.1.val={P,Q}

private def physical {A : Type} [DecidableEq A] {B V : Bank A} {e : Finset A→Finset A}
    (a : Corners B V e) : Clause A (Fin 1) :=
  ((Sum.inl a.2.2.1.val,!(bit a.1.val a.2.2.1.val)),
   (Sum.inl a.2.2.2.val,!(bit a.1.val a.2.2.2.val)))

private abbrev PinsAtRoot {A : Type} [DecidableEq A] (B : Bank A) (e : Finset A→Finset A) :=
  Σ P : ↥(atRow B e ∅), ↥(P.val)

private def sideOf {A : Type} [DecidableEq A] (L : Bank A) (P : Finset A) : Bool := decide (P∈L)

private def guardLit {A : Type} [DecidableEq A] {B : Bank A} {e : Finset A→Finset A}
    (L : Bank A) (z : PinsAtRoot B e) : Clause A (Fin 1) :=
  ((Sum.inl z.2.val,true),(Sum.inr 0,!(sideOf L z.1.val)))

private noncomputable def skippedCells {A : Type} [DecidableEq A] {B V : Bank A} {e : Finset A→Finset A}
    (L R : Bank A) : Finset (Corners B V e) := by
  classical exact univ.filter (skippedCell L R)

private noncomputable def splitFormula {A : Type} [DecidableEq A] {B V : Bank A} {e : Finset A→Finset A}
    (L R : Bank A) : Finset (Clause A (Fin 1)) := by
  classical
  exact ((univ \ (skippedCells L R : Finset (Corners B V e))).image physical) ∪
    (univ.image (guardLit (B:=B) (e:=e) L))

private def Obey {A : Type} [DecidableEq A] (B : Bank A) (e : Finset A→Finset A)
    (L : Bank A) (x : Finset A) (a : Fin 1→Bool) : Prop :=
  ∀ P∈atRow B e ∅,∀ i∈P,bit x i=true → a 0=sideOf L P

private theorem not_complement : ∀ a b : Bool,a≠(!b) ↔ a=b := by decide +kernel
private theorem bool_neq_false : ∀ a : Bool, a≠false → a=true := by decide +kernel

private theorem split_sat {A : Type} [DecidableEq A] {B V : Bank A} {e : Finset A→Finset A}
    (hb : Built e B V) (L R : Bank A) (hd : Disjoint L R) (x : Finset A) (a : Fin 1→Bool) :
    Sat (splitFormula (B:=B) (V:=V) (e:=e) L R) x a ↔ NoCross e B x ∧ Obey B e L x a := by
  classical
  constructor
  · intro hSat
    have hObey : Obey B e L x a := by
      intro P hP i hi hx
      let z : PinsAtRoot B e := ⟨⟨P,hP⟩,⟨i,hi⟩⟩
      have h := hSat (guardLit L z) (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
      change bit x i≠true ∨ a 0≠(!(sideOf L P)) at h
      exact (not_complement _ _).mp (h.resolve_left (fun hn => hn hx))
    refine ⟨check_corners hb ?_,hObey⟩
    intro v
    by_cases hskip : skippedCell L R v
    · obtain ⟨h0,P,hP,Q,hQ,hk⟩ := hskip
      have hRoot := split_mem v.2.1
      have hLroot : (splitAt v.2.1).left∈atRow B e ∅ := h0 ▸ hRoot.1
      have hRroot : (splitAt v.2.1).right∈atRow B e ∅ := h0 ▸ hRoot.2
      have hOpp : sideOf L (splitAt v.2.1).left≠sideOf L (splitAt v.2.1).right := by
        have hn : Q∉L := fun hm => disjoint_left.mp hd hm hQ
        rcases pair_roles (splitAt v.2.1) hk with ⟨hL,hR⟩|⟨hL,hR⟩ <;>
          simp [sideOf,hL,hR,hP,hn]
      have ha : bit v.1.val v.2.2.1.val=false :=
        (congrArg (fun p => bit p v.2.2.1.val) h0).trans (by simp [bit])
      have hb' : bit v.1.val v.2.2.2.val=false :=
        (congrArg (fun p => bit p v.2.2.2.val) h0).trans (by simp [bit])
      rw [ha,hb']
      by_contra hz
      have h1 := hObey _ hLroot _ v.2.2.1.property (bool_neq_false _ (fun h => hz (Or.inl h)))
      have h2 := hObey _ hRroot _ v.2.2.2.property (bool_neq_false _ (fun h => hz (Or.inr h)))
      exact hOpp (h1.symm.trans h2)
    · have keep : v∈(univ \ skippedCells L R : Finset (Corners B V e)) :=
        mem_sdiff.mpr ⟨mem_univ _,fun hm => hskip (mem_filter.mp hm).2⟩
      have h := hSat (physical v) (mem_union_left _ (mem_image_of_mem _ keep))
      change bit x v.2.2.1.val≠(!(bit v.1.val v.2.2.1.val)) ∨
        bit x v.2.2.2.val≠(!(bit v.1.val v.2.2.2.val)) at h
      exact h.imp (not_complement _ _).mp (not_complement _ _).mp
  · rintro ⟨hc,hb⟩ u hu
    rcases mem_union.mp hu with h|h
    · obtain ⟨z,_,rfl⟩ := mem_image.mp h
      exact (one_corner hc z).imp (not_complement _ _).mpr (not_complement _ _).mpr
    · obtain ⟨z,_,rfl⟩ := mem_image.mp h
      change bit x z.2.val≠true ∨ a 0≠(!(sideOf L z.1.val))
      by_cases hp : bit x z.2.val=true
      · exact Or.inr ((not_complement _ _).mpr (hb _ z.1.property _ z.2.property hp))
      · exact Or.inl hp

private theorem cell_card {A : Type} [DecidableEq A] [Fintype A] {b t : Nat} {B V : Bank A}
    {e : Finset A→Finset A} (hc : Cover b t V B e) {p : Finset A} (k : ↥(Choices B e p)) :
    Nat.card (Cell k)=t^2 := by
  change Nat.card (↥((splitAt k).left) × ↥((splitAt k).right))=_
  rw [Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_coe,
    hc.sizes _ (atRow_iff.mp (split_mem k).1).1,hc.sizes _ (atRow_iff.mp (split_mem k).2).1,pow_two]

private theorem all_cor_card {A : Type} [DecidableEq A] [Fintype A] {b t : Nat} {B V : Bank A}
    {e : Finset A→Finset A} (hc : Cover b t V B e) :
    Nat.card (Corners B V e)=t^2*(∑ p∈V,(atRow B e p).card.choose 2) := by
  classical
  have ha (p : ↥V) : Nat.card (Σ k : ↥(Choices B e p.val), Cell k)=t^2*(atRow B e p.val).card.choose 2 := by
    rw [Nat.card_sigma]
    simp_rw [cell_card hc]
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_coe,card_powersetCard,mul_comm]
  unfold Corners
  rw [Nat.card_sigma]
  simp_rw [ha]
  rw [sum_coe_sort V (fun p => t^2*(atRow B e p).card.choose 2),←Finset.mul_sum]

private theorem guard_card {A : Type} [DecidableEq A] [Fintype A] {b t : Nat} {B V : Bank A}
    {e : Finset A→Finset A} (hc : Cover b t V B e) :
    Nat.card (PinsAtRoot B e)=t*(atRow B e ∅).card := by
  classical
  unfold PinsAtRoot
  rw [Nat.card_sigma]
  have he (i : ↥(atRow B e ∅)) : Nat.card (↥i.val)=t := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,hc.sizes _ (atRow_iff.mp i.property).1]
  simp_rw [he]
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_coe,mul_comm]

private theorem xpair_inj {A : Type} [DecidableEq A] {L R : Bank A} (hd : Disjoint L R) :
    (↑(L×ˢR) : Set (Finset A × Finset A)).InjOn (fun a => ({a.1,a.2}:Bank A)) := by
  intro a ha b hb he
  have hA := mem_product.mp ha
  have hB := mem_product.mp hb
  change ({a.1,a.2}:Bank A)={b.1,b.2} at he
  have h₁ : a.1∈({b.1,b.2}:Bank A) := he ▸ mem_insert_self _ _
  have h₂ : a.2∈({b.1,b.2}:Bank A) := he ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at h₁ h₂
  have h₁' := h₁.resolve_right (fun hh => disjoint_left.mp hd hA.1 (hh.symm ▸ hB.2))
  have h₂' := h₂.resolve_left (fun hh => disjoint_left.mp hd (hh.symm ▸ hB.1) hA.2)
  exact Prod.ext h₁' h₂'

private theorem skipped_card {A : Type} [DecidableEq A] [Fintype A] {b t : Nat} {B V : Bank A}
    {e : Finset A→Finset A} (hc : Cover b t V B e) (hz : ∅∈V) {L R : Bank A}
    (hL : L⊆atRow B e ∅) (hR : R⊆atRow B e ∅) (hd : Disjoint L R) :
    t^2*L.card*R.card≤(skippedCells (B:=B) (V:=V) (e:=e) L R).card := by
  classical
  let xpair (a : Finset A×Finset A) : Bank A := {a.1,a.2}
  let X := (L×ˢR).image xpair
  have hX : X.card=L.card*R.card := by
    rw [show X=(L×ˢR).image xpair from rfl,card_image_of_injOn (xpair_inj hd),card_product]
  have hx : X⊆Choices B e ∅ := by
    intro k hk
    obtain ⟨⟨P,Q⟩,hm,rfl⟩ := mem_image.mp hk
    have h := mem_product.mp hm
    exact choice_pair (hL h.1) (hR h.2) (fun H => disjoint_left.mp hd h.1 (H.symm ▸ h.2))
  let att (j : ↥X) : ↥(Choices B e ∅) := ⟨j.val,hx j.property⟩
  let pv : ↥V := ⟨∅,hz⟩
  let Big := Σ k : ↥X, Cell (att k)
  have occupied (j : ↥X) (c : Cell (att j)) :
      (⟨pv,att j,c⟩ : Corners B V e)∈skippedCells L R := by
    obtain ⟨⟨P,Q⟩,hp,hq⟩ := mem_image.mp j.property
    obtain ⟨hP,hQ⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_univ _,rfl,P,hP,Q,hQ,hq.symm⟩
  let f : Big → ↥(skippedCells (B:=B) (V:=V) (e:=e) L R) := fun p =>
    ⟨⟨pv,att p.1,p.2⟩,occupied p.1 p.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ hu
    have he := congrArg Subtype.val hu
    have hi : i=j := Subtype.ext (congrArg (fun a : Corners B V e => a.2.1.val) he)
    subst j
    change (⟨pv,att i,u⟩ : Corners B V e)=⟨pv,att i,v⟩ at he
    have hv : (⟨att i,u⟩ : Σ k : ↥(Choices B e ∅), Cell k)=⟨att i,v⟩ :=
      eq_of_heq (Sigma.mk.inj_iff.mp he).2
    have huv : u=v := eq_of_heq (Sigma.mk.inj_iff.mp hv).2
    subst v
    rfl
  have hBig : Nat.card Big=t^2*L.card*R.card := by
    dsimp only [Big]
    rw [Nat.card_sigma]
    simp_rw [cell_card hc]
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_coe,hX]
    ring
  have hh := Nat.card_le_card_of_injective f hinj
  rwa [hBig,Nat.card_eq_fintype_card,Fintype.card_coe] at hh

private theorem split_count {A : Type} [DecidableEq A] [Fintype A] {b t : Nat} {B V : Bank A}
    {e : Finset A→Finset A} (hc : Cover b t V B e) (hz : ∅∈V) {L R : Bank A}
    (hL : L⊆atRow B e ∅) (hR : R⊆atRow B e ∅) (hd : Disjoint L R) :
    (splitFormula (B:=B) (V:=V) (e:=e) L R).card+t^2*L.card*R.card ≤
       t^2*(∑ p∈V,(atRow B e p).card.choose 2)+t*(atRow B e ∅).card := by
  classical
  let Banned := skippedCells (B:=B) (V:=V) (e:=e) L R
  let C := (univ : Finset (Corners B V e))
  let T := C\Banned
  let S : Finset (PinsAtRoot B e) := univ
  have hU : (splitFormula (B:=B) (V:=V) (e:=e) L R).card≤T.card+S.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hs : t^2*L.card*R.card≤Banned.card := skipped_card hc hz hL hR hd
  have ht : T.card+Banned.card=C.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  have hC : C.card=t^2*(∑ p∈V,(atRow B e p).card.choose 2) := by
    dsimp only [C]
    rw [card_univ,←Nat.card_eq_fintype_card,all_cor_card hc]
  have hS : S.card=t*(atRow B e ∅).card := by
    dsimp only [S]
    rw [card_univ,←Nat.card_eq_fintype_card,guard_card hc]
  omega

private theorem split_gain (t n : Nat) (ht : 3 ≤ t) (hn : 2 ≤ n) :
    t*n < t^2*(n/2)*(n-n/2) := by
  let a := n/2
  let b := n-a
  have h₁ : 1≤a := by dsimp [a]; omega
  have h₂ : 1≤b := by dsimp [b,a]; omega
  have hp : 0<a*b := Nat.mul_pos h₁ h₂
  have hA : a≤a*b := by simpa using Nat.mul_le_mul_left a h₂
  have hB : b≤a*b := by simpa using Nat.mul_le_mul_right b h₁
  have hs : a+b=n := Nat.add_sub_of_le (by dsimp [a]; omega)
  have he : n≤2*(a*b) := by omega
  have hf : 3*(a*b)≤t*(a*b) := Nat.mul_le_mul_right _ ht
  have hn' : n<t*(a*b) := by omega
  calc
    _ < t*(t*(a*b)) := Nat.mul_lt_mul_of_pos_left hn' (by omega)
    _ = _ := by change t*(t*(a*b))=t^2*a*b; ring

private noncomputable def witnesses {A H : Type} [de : DecidableEq A] [Fintype H]
    (F : Finset (Clause A H)) (x : Finset A) : Finset (H→Bool) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun a => @Sat A H de F x a)

private noncomputable def witnessCount {A H : Type} [DecidableEq A] [Fintype H]
    (F : Finset (Clause A H)) (x : Finset A) : Nat := (witnesses F x).card

private theorem mem_wits {A H : Type} [DecidableEq A] [Fintype H]
    {F : Finset (Clause A H)} {x : Finset A} {a : H→Bool} :
    a∈witnesses F x ↔ Sat F x a := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  simp only [witnesses,mem_filter,mem_univ,true_and]

private theorem wits_pos {A H : Type} [DecidableEq A] [Fintype H]
    {F : Finset (Clause A H)} {x : Finset A} : 0<witnessCount F x ↔ ∃ a,Sat F x a := by
  unfold witnessCount
  rw [card_pos]
  exact ⟨fun ⟨a,ha⟩ => ⟨a,mem_wits.mp ha⟩,fun ⟨a,ha⟩ => ⟨a,mem_wits.mpr ha⟩⟩

private theorem wits_one {A H : Type} [DecidableEq A] [Fintype H]
    {F : Finset (Clause A H)} {x : Finset A} : witnessCount F x=1 ↔ ∃! a,Sat F x a := by
  classical
  unfold witnessCount
  rw [card_eq_one]
  constructor
  · rintro ⟨a,ha⟩
    have ha' : a∈witnesses F x := ha.symm ▸ mem_singleton_self _
    refine ⟨a,mem_wits.mp ha',fun b hb => ?_⟩
    have hb' := mem_wits.mpr hb
    rw [ha] at hb'
    exact mem_singleton.mp hb'
  · rintro ⟨a,ha,hu⟩
    refine ⟨a,?_⟩
    ext b
    rw [mem_wits,mem_singleton]
    exact ⟨hu b,fun e => e.symm ▸ ha⟩

private theorem partition_copies {A : Type} [DecidableEq A] [Fintype A]
    {b t : Nat} {B V : Bank A} {e : Finset A→Finset A} (hc : Cover b t V B e) (hb : Built e B V)
    {L R : Bank A} (hd : Disjoint L R) :
    ∀ x : Finset A, witnessCount (splitFormula (B:=B) (V:=V) (e:=e) L R) x =
      if x=∅ then 2 else if x∈V then 1 else 0 := by
  classical
  let F := splitFormula (B:=B) (V:=V) (e:=e) L R
  have mem_F (x : Finset A) (a : Fin 1→Bool) (h : Sat F x a) : x∈V := by
    apply mem_of_noCross hb hc.disj x ?_ ((split_sat hb L R hd x a).mp h).1
    rw [hc.axes]
    exact subset_univ _
  intro x
  change witnessCount F x=_
  by_cases h0 : x=∅
  · subst x
    rw [if_pos rfl]
    have he : witnesses F ∅=univ := by
      ext a
      rw [mem_wits]
      refine iff_of_true ((split_sat hb L R hd ∅ a).mpr ⟨noCross_of_mem hb hc.disj _ (built_zero hb),?_⟩) (mem_univ _)
      intro P hP i hi hn
      simp [bit] at hn
    rw [witnessCount,he,card_univ]
    have hcard (I : Fintype (Fin 1→Bool)) : @Fintype.card _ I=2 := by
      let J : Fintype (Fin 1→Bool) := @Pi.instFintype (Fin 1) (fun _ => Bool) (instDecidableEqFin 1)
        (Fin.fintype 1) (fun _ => Bool.fintype)
      have hh : @Fintype.card (Fin 1→Bool) J=2 := by decide +kernel
      exact (congrArg (@Fintype.card (Fin 1→Bool)) (Subsingleton.elim I J)).trans hh
    exact hcard _
  · rw [if_neg h0]
    by_cases hx : x∈V
    · rw [if_pos hx,wits_one]
      obtain ⟨P,hP,hP0,i,hi,hxi⟩ := first_axis hb hc.disj ∅ (built_zero hb) x hx (Ne.symm h0)
      have ht : bit x i=true := bool_neq_false _ (by simpa [bit] using hxi)
      let a : Fin 1→Bool := fun _ => sideOf L P
      have hC := noCross_of_mem hb hc.disj _ hx
      have hO : Obey B e L x a := by
        intro Q hQ j hj hxd
        by_cases hEq : Q=P
        · rw [hEq]
        · have h := hC P hP Q (atRow_iff.mp hQ).1 (Ne.symm hEq) ∅ hP0 (atRow_iff.mp hQ).2 i hi j hj
          rw [ht,hxd] at h
          simp [bit] at h
      refine ⟨a,(split_sat hb L R hd _ a).mpr ⟨hC,hO⟩,fun c hc' => ?_⟩
      have he := (split_sat hb L R hd _ c).mp hc'
      have at_zero := he.2 P (atRow_iff.mpr ⟨hP,hP0⟩) i hi ht
      funext k
      have hk : k=0 := Subsingleton.elim _ _
      rw [hk]
      exact at_zero
    · rw [if_neg hx]
      have hn : ¬0 < witnessCount F x := fun h => by
        obtain ⟨a,ha⟩ := wits_pos.mp h
        exact hx (mem_F x a ha)
      omega

private theorem normal_partition {A : Type} [DecidableEq A] [Fintype A]
    {b t : Nat} (ht : 3≤t) {B V : Bank A} {e : Finset A→Finset A}
    (hc : Cover b t V B e) (hb : Built e B V) (hj : 2≤(atRow B e ∅).card) :
    ∃ F : Finset (Clause A (Fin 1)),
      (∀ x,witnessCount F x=if x=∅ then 2 else if x∈V then 1 else 0) ∧
      F.card < cost V t ∧
      F.card+t^2*((atRow B e ∅).card/2)*((atRow B e ∅).card-(atRow B e ∅).card/2)≤
        cost V t+t*(atRow B e ∅).card := by
  classical
  let S := atRow B e ∅
  let d := S.card
  obtain ⟨L,hL,hL'⟩ := Finset.exists_subset_card_eq (s:=S) (Nat.div_le_self d 2)
  let R := S\L
  have hR : R⊆S := sdiff_subset
  have hR' : R.card=d-d/2 := by
    dsimp only [R]
    rw [card_sdiff_of_subset hL,hL']
  have hSep : Disjoint L R := Finset.disjoint_left.mpr (fun P hP hQ => (mem_sdiff.mp hQ).2 hP)
  have hC := split_count hc (built_zero hb) hL hR hSep
  rw [hL',hR'] at hC
  have he : cost V t=t^2*(∑ p∈V,(atRow B e p).card.choose 2) := by
    unfold cost
    apply congrArg (fun n : Nat => t^2*n)
    exact sum_congr rfl (fun p hp => congrArg (fun k : Nat => k.choose 2)
      (degree hc (by omega) hb hp))
  rw [←he] at hC
  change (splitFormula (B:=B) (V:=V) (e:=e) L R).card+t^2*(d/2)*(d-d/2)≤cost V t+t*d at hC
  have hh := split_gain t d ht hj
  exact ⟨splitFormula L R,partition_copies hc hb hSep,by omega,hC⟩

private theorem rename_count {A H : Type} [DecidableEq A] [DecidableEq H] [Fintype H]
    (r : Finset A) (F : Finset (Clause A H)) (x : Finset A) :
    witnessCount (F.image (renameClause r)) x=witnessCount F (shift r x) := by
  classical
  unfold witnessCount
  apply congrArg Finset.card
  ext a
  exact mem_wits.trans ((sat_rename r F x a).trans mem_wits.symm)

private theorem shift_zero_iff {A : Type} [DecidableEq A] (p x : Finset A) : shift p x=∅ ↔ x=p := by
  have hh : shift p p=∅ := by simp [shift]
  exact ⟨fun he => shift_inj p (he.trans hh.symm),fun he => he.symm ▸ hh⟩

private theorem rooted_upper {A : Type} [DecidableEq A] [Fintype A]
    (b t : Nat) (hb : 0<b) (ht : 3≤t) (hA : Fintype.card A=b*t)
    (V : Bank A) (hV : V.card=1+b*(2^t-1)) (loads : ∀ i : A,2^(t-1)≤(edges V i).card)
    (p : Finset A) (hp : p∈V) (hJ : 2≤(directions V p).card/t) :
    ∃ F : Finset (Clause A (Fin 1)),
      (∀ x,witnessCount F x=if x=p then 2 else if x∈V then 1 else 0) ∧
      F.card<cost V t ∧
      F.card+t^2*(((directions V p).card/t)/2)*((directions V p).card/t-((directions V p).card/t)/2)≤
        cost V t+t*((directions V p).card/t) := by
  classical
  let W := V.image (shift p)
  have hZ : shift p p=∅ := by simp [shift]
  have hW : (∅ : Finset A)∈W := hZ ▸ mem_image_of_mem _ hp
  have hCard : W.card=V.card := card_image_of_injective _ (shift_inj p)
  have hSharp : sharp b t W := ⟨hW,hCard.trans hV,fun i => by
    rw [show (edges W i).card=(edges V i).card from shift_edges V p i]
    exact loads i⟩
  obtain ⟨_,B,e,hB⟩ := classify b t hb (by omega) hA W hSharp
  have hBuilt := build_from_cover hB hW
  have hD := degree hB (show 0<t by omega) hBuilt hW
  have he : directions W ∅=directions V p :=
    hZ ▸ shift_directions V p p
  rw [he] at hD
  obtain ⟨G,hCopies,hLt,hLe⟩ := normal_partition ht hB hBuilt (hD ▸ hJ)
  refine ⟨G.image (renameClause p),?_,?_,?_⟩
  · intro x
    rw [rename_count,hCopies]
    have hm : shift p x∈W ↔ x∈V := by
      rw [show W=V.image (shift p) from rfl,shift_mem,shift_twice]
    by_cases h : x=p
    · rw [if_pos ((shift_zero_iff p x).mpr h),if_pos h]
    · rw [if_neg (fun he => h ((shift_zero_iff p x).mp he)),if_neg h]
      by_cases hx : x∈V
      · rw [if_pos (hm.mpr hx),if_pos hx]
      · rw [if_neg (fun hy => hx (hm.mp hy)),if_neg hx]
  · rw [card_image_of_injective _ (renameClause_inj p)]
    exact hLt.trans_le (shift_cost V p t).le
  · rw [card_image_of_injective _ (renameClause_inj p)]
    rwa [←hD,shift_cost V p t] at hLe

end PEqualNP.Outside.L_lib_2250_aux

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_2250 :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ b t : Nat, 0 < b → 3 ≤ t →
    let I := Fin (b*t)
    let W := Finset I
    let flip := fun (x : W) (i : I) => if i ∈ x then x.erase i else insert i x
    ∀ V : Finset W, V.card = 1+b*(2^t-1) →
      (∀ i : I, 2^(t-1) ≤ (V.filter (fun x => i ∉ x ∧ insert i x ∈ V)).card) →
      let d := fun (p : W) => ((Finset.univ : W).filter (fun i => flip p i ∈ V)).card / t
      let joints := V.filter (fun p => 2 ≤ d p)
      let price := t^2 * (∑ p ∈ V, (d p).choose 2)
      let C := fun (h : Nat) => ((I ⊕ Fin h) × Bool) × ((I ⊕ Fin h) × Bool)
      let sat := fun (h : Nat) (F : Finset (C h)) (x : W) (a : Fin h → Bool) =>
        let read := Sum.elim (fun i : I => decide (i ∈ x)) a
        ∀ c ∈ F, read c.1.1 ≠ c.1.2 ∨ read c.2.1 ≠ c.2.2
      let copies := fun (h : Nat) (F : Finset (C h)) (x : W) =>
        ((Finset.univ : Finset (Fin h → Bool)).filter (fun a => sat h F x a)).card
      (∀ U : Finset W, U ⊆ V →
        ((∀ (h : Nat) (F : Finset (C h)),
          (∀ x : W, 0 < copies h F x ↔ x ∈ V) →
          (∀ x ∈ U, copies h F x = 1) → price ≤ F.card) ↔ joints ⊆ U)) ∧
      ∀ p ∈ joints, ∃ F : Finset (C 1),
        (∀ x : W, copies 1 F x = if x = p then 2 else if x ∈ V then 1 else 0) ∧
        F.card < price ∧
        F.card + t^2 * (d p / 2) * (d p - d p / 2) ≤ price + t * d p := by
  intro b t hb ht I W flip V hv he d joints price C sat copies
  let de : DecidableEq I := fun _ _ => Classical.propDecidable _
  have fn (x : W) (i : I) : flip x i = @L_lib_2250_aux.flip I de x i := by
    by_cases H : i∈x <;> simp only [flip,L_lib_2250_aux.flip,H,if_pos,if_neg]
  have ed (i : I) : @L_lib_2250_aux.edges I de V i =
      (@Finset.filter _ (fun x => i∉x ∧ @insert I W (@Finset.instInsert _ de) i x ∈ V)
        (fun _ => Classical.propDecidable _) V) := by
    ext x
    simp only [L_lib_2250_aux.mem_edges,Finset.mem_filter]
  have deg (x : W) : d x = (@L_lib_2250_aux.directions I de inferInstance V x).card/t := by
    dsimp only [d]
    congr 1
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,L_lib_2250_aux.mem_dir,fn]
  have PRICE : price=@L_lib_2250_aux.cost I de inferInstance V t := by
    simp only [price,deg,L_lib_2250_aux.cost]
    rfl
  have bit_eq (x : W) (i : I) : @decide (i∈x) (Classical.propDecidable _) =
      @L_lib_2250_aux.bit I de x i := by
    by_cases H : i∈x <;> simp [L_lib_2250_aux.bit,H]
  have SAT (h : Nat) (F : Finset (C h)) (x : W) (a : Fin h→Bool) :
      sat h F x a ↔ @L_lib_2250_aux.Sat I (Fin h) de F x a := by
    have reads : (fun i : I => @decide (i∈x) (Classical.propDecidable _)) =
        @L_lib_2250_aux.bit I de x := funext (bit_eq x)
    dsimp only [sat,L_lib_2250_aux.Sat]
    rw [reads]
  have COPY (h : Nat) (F : Finset (C h)) (x : W) :
      copies h F x=@L_lib_2250_aux.witnessCount I (Fin h) de inferInstance F x := by
    unfold copies L_lib_2250_aux.witnessCount
    apply congrArg Finset.card
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,L_lib_2250_aux.mem_wits]
    exact SAT h F x a
  have JOINT (x : W) : x∈joints ↔ x∈V ∧ 2≤d x := by
    exact @Finset.mem_filter W (fun p => 2≤d p) (fun _ => Classical.propDecidable _) V x
  have upper (p : W) (hp : p∈joints) :
      letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      ∃ F : Finset (C 1),
        (∀ x : W, copies 1 F x = if x = p then 2 else if x ∈ V then 1 else 0) ∧
        F.card < price ∧
        F.card + t^2 * (d p / 2) * (d p - d p / 2) ≤ price + t * d p := by
    obtain ⟨F,hCopy,hLt,hLe⟩ := @L_lib_2250_aux.rooted_upper I de inferInstance b t hb ht
      (Fintype.card_fin _) V hv (fun i => by simpa only [ed] using he i)
      p (JOINT p |>.mp hp).1 ((deg p) ▸ (JOINT p |>.mp hp).2)
    refine ⟨F,?_,by simpa only [PRICE] using hLt,?_⟩
    · intro x
      rw [COPY]
      by_cases h : x=p <;> by_cases hx : x∈V <;> simpa [h,hx] using hCopy x
    · simpa only [PRICE,deg] using hLe
  refine ⟨?_,upper⟩
  intro U hU
  constructor
  · intro h p hp
    by_contra hn
    obtain ⟨F,hCopy,hLt,_⟩ := upper p hp
    have hP := (JOINT p |>.mp hp).1
    have hProj (x : W) : 0<copies 1 F x ↔ x∈V := by
      rw [hCopy]
      by_cases hx : x=p
      · subst x; simp [hP]
      · by_cases hvx : x∈V <;> simp [hx,hvx]
    have hUnique (x : W) (hx : x∈U) : copies 1 F x=1 := by
      have hne : x≠p := fun H => hn (H ▸ hx)
      rw [hCopy,if_neg hne,if_pos (hU hx)]
    exact (not_lt_of_ge (h 1 F hProj hUnique)) hLt
  · intro h hN F hp hu
    have pq (x : W) : (∃ a,@L_lib_2250_aux.Sat I (Fin hN) de F x a) ↔ x∈V :=
      L_lib_2250_aux.wits_pos.symm.trans ((COPY hN F x) ▸ hp x)
    have uq (x : W) (hx : x∈V)
        (hd : 2≤(@L_lib_2250_aux.directions I de inferInstance V x).card/t) :
        ∃! a,@L_lib_2250_aux.Sat I (Fin hN) de F x a := by
      apply L_lib_2250_aux.wits_one.mp
      rw [←COPY hN F x]
      exact hu x (h ((JOINT x).mpr ⟨hx,(deg x).symm ▸ hd⟩))
    have hh := (@L_lib_2250_aux.solve_bank I (Fin hN) de inferInstance
      (fun _ _ => Classical.propDecidable _) inferInstance b t hb (by omega) (Fintype.card_fin _)
      V hv (fun i => by simpa only [ed] using he i) F pq uq).2
    simpa only [PRICE] using hh
