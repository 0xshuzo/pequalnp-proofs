import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2257_aux

open Finset

private def Bounded {J : Type} (l u : J → ℤ) (x : J → ℚ) :=
  ∀ j, (l j:ℚ) ≤ x j ∧ x j ≤ (u j:ℚ)

private def Equations {I J : Type} [Fintype J] (A : I → J → ℤ) (b : I → ℤ) (x : J → ℚ) :=
  ∀ i, (∑ j, (A i j:ℚ)*x j) = (b i:ℚ)

private noncomputable def fractional {J : Type} [Fintype J] (x : J → ℚ) : Finset J :=
  univ.filter (fun j => Int.fract (x j) ≠ 0)

private theorem frac_mem {J : Type} [Fintype J] {x : J → ℚ} {j : J} :
    j∈fractional x ↔ Int.fract (x j) ≠ 0 := by simp [fractional]

private theorem frac_int (z : ℤ) : Int.fract (z:ℚ)=0 := by
  simp [Int.fract,Int.floor_intCast]

private theorem frac_pos {x : ℚ} (h : Int.fract x ≠ 0) : 0 < Int.fract x :=
  lt_of_le_of_ne (Int.fract_nonneg _) h.symm

private theorem integral_iff (x : ℚ) : Int.fract x=0 ↔ ∃ z : ℤ, (z:ℚ)=x := by
  constructor
  · intro h
    exact ⟨⌊x⌋,by simpa [h] using (Int.floor_add_fract x)⟩
  · rintro ⟨z,rfl⟩
    exact frac_int z

private theorem next_interval {x : ℚ} {a b : ℤ} (h : (a:ℚ) ≤ x ∧ x ≤ (b:ℚ))
    (hn : Int.fract x ≠ 0) :
    (a:ℚ) ≤ (⌊x⌋ : ℤ) ∧ ((⌊x⌋+1 : ℤ):ℚ) ≤ (b:ℚ) := by
  have ha : a ≤ ⌊x⌋ := Int.le_floor.mpr h.1
  have hb : ⌊x⌋ ≤ b := (Int.floor_mono h.2).trans_eq (Int.floor_intCast b)
  have he : ⌊x⌋ ≠ b := by
    intro e
    have hh := Int.floor_add_fract x
    rw [e] at hh
    linarith [frac_pos hn]
  exact ⟨by exact_mod_cast ha,by exact_mod_cast (show ⌊x⌋+1 ≤ b by omega)⟩

private theorem minimal_solution {I J : Type} [Fintype J] (A : I → J → ℤ) (b : I → ℤ)
    (l u : J → ℤ) (h : ∃ x, Bounded l u x ∧ Equations A b x) :
    ∃ x, Bounded l u x ∧ Equations A b x ∧
      ∀ d : J → ℚ, (∀ j, j∉fractional x → d j=0) →
        (∀ i, ∑ j, (A i j:ℚ)*d j = 0) → d=0 := by
  classical
  let achievable (n : ℕ) := ∃ x, Bounded l u x ∧ Equations A b x ∧ (fractional x).card=n
  have he : ∃ n, achievable n := by
    obtain ⟨x,hx,hy⟩ := h
    exact ⟨_,x,hx,hy,rfl⟩
  obtain ⟨x,hL,hB,hmin⟩ := Nat.find_spec he
  refine ⟨x,hL,hB,fun d hs hk => ?_⟩
  by_contra nd
  let R := (univ : Finset J).filter (fun j => d j ≠ 0)
  have hR : R.Nonempty := by
    by_contra no
    apply nd
    funext j
    by_contra nh
    exact no ⟨j,mem_filter.mpr ⟨mem_univ _,nh⟩⟩
  let f (j : J) := Int.fract (x j)
  let cost (j : J) := if 0 < d j then (1-f j)/d j else f j/(-d j)
  have supp (j : J) (hj : j∈R) : j∈fractional x := by
    by_contra no
    exact (mem_filter.mp hj).2 (hs j no)
  have positive (j : J) (hj : j∈R) : 0 < cost j := by
    have hN := (mem_filter.mp hj).2
    have hf := frac_pos (frac_mem.mp (supp j hj))
    have hn := Int.fract_lt_one (x j)
    unfold cost
    split
    · apply div_pos (by dsimp only [f]; linarith)
      assumption
    · apply div_pos hf
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt ‹¬0 < d j›) hN)
  obtain ⟨j,hj,hj'⟩ := exists_min_image R cost hR
  let scale := cost j
  let y (a : J) := x a+scale*d a
  have hb : Bounded l u y := by
    intro a
    by_cases hd : d a=0
    · simpa [y,hd] using hL a
    · have ha : a∈R := mem_filter.mpr ⟨mem_univ _,hd⟩
      obtain ⟨hlo,hhi⟩ := next_interval (hL a) (frac_mem.mp (supp a ha))
      have lb := Int.floor_le (x a)
      have ub := Int.lt_floor_add_one (x a)
      have eq := Int.floor_add_fract (x a)
      have h0 : 0 < scale := positive j hj
      have hm : scale ≤ cost a := hj' a ha
      by_cases hD : 0 < d a
      · have lim : scale*d a ≤ 1-f a := by
          apply (le_div_iff₀ hD).mp
          simpa [cost,hD] using hm
        have hpos : 0 ≤ scale*d a := mul_nonneg h0.le hD.le
        dsimp only [f] at lim
        unfold y
        push_cast at hhi
        constructor <;> linarith
      · have he : 0 < -d a := by linarith [lt_of_le_of_ne (le_of_not_gt hD) hd]
        have lim : scale*(-d a) ≤ f a := by
          apply (le_div_iff₀ he).mp
          simpa [cost,hD] using hm
        have hneg : scale*d a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0.le (le_of_not_gt hD)
        dsimp only [f] at lim
        rw [mul_neg] at lim
        unfold y
        push_cast at hhi
        constructor <;> linarith
  have hy : Equations A b y := by
    intro i
    have e : (∑ a, (A i a:ℚ)*y a) =
        (∑ a, (A i a:ℚ)*x a) + scale*(∑ a, (A i a:ℚ)*d a) := by
      simp only [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro a _
      dsimp [y]
      ring
    rw [e,hB i,hk i,mul_zero,add_zero]
  have small : fractional y ⊆ fractional x := by
    intro a ha
    by_contra no
    have e : y a = x a := by simp [y,hs a no]
    exact frac_mem.mp ha (e ▸ not_not.mp (fun h => no (frac_mem.mpr h)))
  have elim : j∉fractional y := by
    intro h
    apply frac_mem.mp h
    apply (integral_iff _).mpr
    have hN := (mem_filter.mp hj).2
    have hx := Int.floor_add_fract (x j)
    by_cases hD : 0 < d j
    · use ⌊x j⌋+1
      unfold y
      have e : scale*d j=1-Int.fract (x j) := by
        dsimp only [scale,cost,f]
        rw [if_pos hD,div_mul_cancel₀ _ hD.ne']
      rw [e]
      push_cast
      linarith
    · have hD' : 0 < -d j := by linarith [lt_of_le_of_ne (le_of_not_gt hD) hN]
      use ⌊x j⌋
      unfold y
      have e : scale*(-d j)=Int.fract (x j) := by
        dsimp only [scale,cost,f]
        rw [if_neg hD,div_mul_cancel₀ _ hD'.ne']
      rw [mul_neg] at e
      linarith
  have proper : fractional y ⊂ fractional x := Finset.ssubset_iff_subset_ne.mpr
    ⟨small,fun e => elim (e.symm ▸ supp j hj)⟩
  have hlt := card_lt_card proper
  have ge := Nat.find_min' he (show achievable (fractional y).card from ⟨y,hb,hy,rfl⟩)
  omega

private noncomputable def cols {I J : Type} [Fintype J] (A : I → J → ℤ) (R : Finset J) (i : I) :=
  R.filter (fun j => A i j ≠ 0)

private noncomputable def rows {I J : Type} [Fintype I] [Fintype J] (A : I → J → ℤ) (R : Finset J) :=
  univ.filter (fun i => (cols A R i).Nonempty)

private theorem col_mem {I J : Type} [Fintype J] {A : I → J → ℤ} {R : Finset J} {i : I} {j : J} :
    j∈cols A R i ↔ j∈R ∧ A i j≠0 := by simp [cols]

private theorem row_mem {I J : Type} [Fintype I] [Fintype J] {A : I → J → ℤ} {R : Finset J} {i : I} :
    i∈rows A R ↔ (cols A R i).Nonempty := by simp [rows]

private theorem sum_frac {I J : Type} [Fintype J] {A : I → J → ℤ} {b : I → ℤ} {x : J → ℚ}
    (hx : Equations A b x) (i : I) :
    ∑ j∈cols A (fractional x) i, (A i j:ℚ)*Int.fract (x j) =
      ((b i-∑ j, A i j*⌊x j⌋ : ℤ):ℚ) := by
  classical
  have e (j : J) : (A i j:ℚ)*x j = (A i j:ℚ)*(⌊x j⌋:ℤ)+(A i j:ℚ)*Int.fract (x j) := by
    rw [←mul_add,Int.floor_add_fract]
  have h := hx i
  simp only [e,sum_add_distrib] at h
  have eq : ∑ j∈cols A (fractional x) i, (A i j:ℚ)*Int.fract (x j) =
      ∑ j, (A i j:ℚ)*Int.fract (x j) := by
    apply sum_subset (subset_univ _)
    intro j _ hj
    by_cases ha : A i j=0
    · simp [ha]
    · have hf : Int.fract (x j)=0 := by
        by_contra hn
        exact hj (col_mem.mpr ⟨frac_mem.mpr hn,ha⟩)
      simp [hf]
  rw [eq]
  push_cast
  linarith

private theorem two_needed {I J : Type} [Fintype I] [Fintype J] {A : I → J → ℤ} {b : I → ℤ}
    {x : J → ℚ} (hx : Equations A b x) (hA : ∀ i j, A i j=0 ∨ A i j=1 ∨ A i j = -1)
    {i : I} (hi : i ∈ rows A (fractional x)) : 2 ≤ (cols A (fractional x) i).card := by
  classical
  have non := row_mem.mp hi
  have positive := card_pos.mpr non
  by_contra! no
  have hc : (cols A (fractional x) i).card=1 := by omega
  obtain ⟨j,hj⟩ := card_eq_one.mp hc
  have hJ := col_mem.mp (show j∈cols A (fractional x) i by rw [hj]; simp)
  have sum := sum_frac hx i
  rw [hj,sum_singleton] at sum
  have hp := frac_pos (frac_mem.mp hJ.1)
  have hl := Int.fract_lt_one (x j)
  let z := b i-∑ k, A i k*⌊x k⌋
  change (A i j:ℚ)*Int.fract (x j)=(z:ℚ) at sum
  have none (z' : ℤ) (he : (z':ℚ)=Int.fract (x j)) : False := by
    have h₁' : (0:ℚ) < z' := he.symm ▸ hp
    have h₂' : (z':ℚ) < 1 := he.symm ▸ hl
    have h₁ : (0:ℤ) < z' := by exact_mod_cast h₁'
    have h₂ : z' < (1:ℤ) := by exact_mod_cast h₂'
    omega
  rcases (hA i j).resolve_left hJ.2 with h|h <;> rw [h] at sum <;> push_cast at sum
  · exact none z (by linarith)
  · exact none (-z) (by push_cast; linarith)

private def segment (a g x : ℤ) := min x (g+a-x)

private theorem segment_start {a g : ℤ} (h : |g|≤a) : segment a g 0=0 := by
  have hl := (abs_le.mp h).1
  unfold segment
  rw [sub_zero,min_eq_left (by omega)]

private theorem segment_end {a g : ℤ} (h : |g|≤a) : segment a g a=g := by
  have hl := (abs_le.mp h).2
  unfold segment
  rw [add_sub_cancel_right,min_eq_right hl]

private theorem segment_step (a g x : ℤ) (par : g%2=a%2) :
    |segment a g (x+1)-segment a g x|=1 := by
  unfold segment
  by_cases h : x+1≤g+a-(x+1)
  · rw [min_eq_left h,min_eq_left (by omega : x≤g+a-x),show x+1-x=1 by ring,abs_one]
  · have h' : g+a-x ≤ x := by omega
    rw [min_eq_right (by omega : g+a-(x+1)≤x+1),min_eq_right h']
    rw [show g+a-(x+1)-(g+a-x) = -1 by ring,abs_neg,abs_one]

private def capSurface (a h v z x y : ℤ) :=
  min (min (x+y) (h+a-x+y)) (min (v+x+a-y) (z+a-x+a-y))

private theorem surface_horizontal (a h v z x y : ℤ)
    (par : h%2=a%2 ∧ v%2=a%2 ∧ z%2=0) :
    |capSurface a h v z (x+1) y-capSurface a h v z x y|=1 := by
  unfold capSurface
  simp only [min_def]
  rw [abs_eq (by norm_num : (0:ℤ) ≤ 1)]
  split_ifs <;> omega

private theorem surface_vertical (a h v z x y : ℤ)
    (par : h%2=a%2 ∧ v%2=a%2 ∧ z%2=0) :
    |capSurface a h v z x (y+1)-capSurface a h v z x y|=1 := by
  have swap (x y : ℤ) : capSurface a h v z x y=capSurface a v h z y x := by
    unfold capSurface
    simp only [min_def]
    split_ifs <;> omega
  rw [swap x (y+1),swap x y]
  exact surface_horizontal _ _ _ _ _ _ ⟨par.2.1,par.1,par.2.2⟩

set_option maxHeartbeats 800000 in
private theorem surface_boundary (a h v z : ℤ)
    (hs : |h|≤a ∧ |v|≤a ∧ |z-h|≤a ∧ |z-v|≤a) (q : ℤ) :
    capSurface a h v z q 0=segment a h q ∧
    capSurface a h v z 0 q=segment a v q ∧
    capSurface a h v z q a=v+segment a (z-v) q ∧
    capSurface a h v z a q=h+segment a (z-h) q := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hs.1
  obtain ⟨h₃,h₄⟩ := abs_le.mp hs.2.1
  obtain ⟨h₅,h₆⟩ := abs_le.mp hs.2.2.1
  obtain ⟨h₇,h₈⟩ := abs_le.mp hs.2.2.2
  refine ⟨?_,?_,?_,?_⟩ <;> unfold capSurface segment <;> simp only [min_def] <;> split_ifs <;> omega

private def digit (x : ℤ) : Fin 3 := ⟨(x%3).toNat,by omega⟩

private theorem digit_shift (a b : ℤ) (hb : 3 ∣ b) : digit (a+b)=digit a := by
  obtain ⟨q,rfl⟩ := hb
  apply Fin.ext
  change ((a+3*q)%3).toNat=(a%3).toNat
  omega

private theorem digit_step (a b : ℤ) (h : |b-a|=1) :
    digit a≠digit b ∧ (if ((digit a).val+1)%3=(digit b).val then (1:ℤ) else -1)=b-a := by
  rw [abs_eq (show (0:ℤ)≤1 by omega)] at h
  constructor
  · intro he
    have h' := congrArg Fin.val he
    change (a%3).toNat=(b%3).toNat at h'
    omega
  · change (if ((a%3).toNat+1)%3=(b%3).toNat then (1:ℤ) else -1)=b-a
    split <;> omega

private theorem support_rank {I J : Type} [Fintype I] [Fintype J]
    (A : I → J → ℤ) (R : Finset J) (T : Finset I)
    (inj : ∀ v : J → ℚ, (∀ j, j∉R → v j=0) → (∀ i∈T, ∑ j, (A i j:ℚ)*v j=0) → v=0) :
    R.card ≤ T.card := by
  classical
  let extend (v : ↥R → ℚ) (j : J) := if h : j∈R then v ⟨j,h⟩ else 0
  let L : (↥R → ℚ) →ₗ[ℚ] (↥T → ℚ) :=
    { toFun := fun v i => ∑ j, (A i.val j:ℚ)*extend v j
      map_add' := fun a b => by
        funext i
        have e (j : J) : extend (a+b) j = extend a j+extend b j := by
          by_cases h : j∈R <;> simp [extend,h]
        simp only [Pi.add_apply,e,mul_add,sum_add_distrib]
      map_smul' := fun c v => by
        funext i
        have e (j : J) : extend (c • v) j = c*extend v j := by
          by_cases h : j∈R <;> simp [extend,h]
        simp only [Pi.smul_apply,smul_eq_mul,e,RingHom.id_apply,mul_sum]
        apply sum_congr rfl
        intro j _
        ring }
  have hL : Function.Injective L := by
    intro v w he
    have z : L (v-w)=0 := by rw [map_sub,he,sub_self]
    have ex : extend (v-w)=0 := inj _ (fun j hj => by simp [extend,hj])
      (fun i hi => congrFun z ⟨i,hi⟩)
    apply sub_eq_zero.mp
    funext j
    have hz := congrFun ex j.val
    simpa [extend,j.property] using hz
  have rank := LinearMap.finrank_le_finrank_of_injective hL
  simpa only [Module.finrank_pi,Module.finrank_self,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,mul_one] using rank

private noncomputable def incident {I J : Type} [Fintype I] (A : I → J → ℤ) (j : J) :=
  univ.filter (fun i => A i j≠0)

private theorem inc_mem {I J : Type} [Fintype I] {A : I → J → ℤ} {i : I} {j : J} :
    i ∈ incident A j ↔ A i j ≠ 0 := by simp [incident]

private theorem pair_count {I J : Type} [Fintype I] [Fintype J] (A : I → J → ℤ) (R : Finset J) :
    ∑ i∈rows A R,(cols A R i).card = ∑ j∈R,(incident A j).card := by
  classical
  have e : ∑ i∈rows A R,(cols A R i).card = ∑ i : I,(cols A R i).card := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (fun he => hi (row_mem.mpr he)))
  rw [e]
  have left (i : I) : (cols A R i).card = ∑ j∈R, if A i j≠0 then 1 else 0 := by
    exact (Finset.sum_boole (fun j => A i j≠0) R).symm
  have right (j : J) : (incident A j).card = ∑ i : I, if A i j≠0 then 1 else 0 := by
    exact (Finset.sum_boole (fun i => A i j≠0) univ).symm
  simp only [left,right]
  exact sum_comm

private theorem sign_balance (a b c : ℤ) (x y : ℚ) (ha : a=1 ∨ a = -1) (hb : b=1 ∨ b = -1)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (he : (a:ℚ)*x+(b:ℚ)*y=(c:ℚ)) :
    (a:ℚ)*(x-1/2)+(b:ℚ)*(y-1/2)=0 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num at he ⊢
  · have h₁ : (0:ℤ)<c := by exact_mod_cast (show (0:ℚ)<c by linarith [hx.1,hy.1])
    have h₂ : c<(2:ℤ) := by exact_mod_cast (show (c:ℚ)<2 by linarith [hx.2,hy.2])
    have h : c=1 := by omega
    subst c
    norm_num at he
    linarith
  · have h₁ : (-1:ℤ)<c := by exact_mod_cast (show (-1:ℚ)<c by linarith [hx.1,hy.2])
    have h₂ : c<(1:ℤ) := by exact_mod_cast (show (c:ℚ)<1 by linarith [hx.2,hy.1])
    have h : c=0 := by omega
    subst c
    norm_num at he
    linarith
  · have h₁ : (-1:ℤ)<c := by exact_mod_cast (show (-1:ℚ)<c by linarith [hx.2,hy.1])
    have h₂ : c<(1:ℤ) := by exact_mod_cast (show (c:ℚ)<1 by linarith [hx.1,hy.2])
    have h : c=0 := by omega
    subst c
    norm_num at he
    linarith
  · have h₁ : (-2:ℤ)<c := by exact_mod_cast (show (-2:ℚ)<c by linarith [hx.2,hy.2])
    have h₂ : c<(0:ℤ) := by exact_mod_cast (show (c:ℚ)<0 by linarith [hx.1,hy.1])
    have h : c = -1 := by omega
    subst c
    norm_num at he
    linarith

private theorem sparse_rounding {I J : Type} [Fintype I] [Fintype J]
    (A : I → J → ℤ) (b : I → ℤ) (l u : J → ℤ)
    (signed : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1)
    (sparse : ∀ j, (incident A j).card ≤ 2)
    (h : ∃ x, Bounded l u x ∧ Equations A b x) :
    ∃ x, Bounded l u x ∧ Equations A b x ∧
      (∀ j, ∃ v : ℤ, (v:ℚ)=2*x j) ∧
      ((∀ j, ∀ i k, i ≠ k → A i j≠0 → A k j≠0 → A i j + A k j=0) →
        ∀ j, ∃ v : ℤ, (v:ℚ)=x j) := by
  classical
  obtain ⟨x,lx,ex,hker⟩ := minimal_solution A b l u h
  let R := fractional x
  let T := rows A R
  have restr (v : J → ℚ) (hv : ∀ j, j∉R → v j=0) (i : I) :
      (∑ j, (A i j:ℚ)*v j) = ∑ j∈cols A R i,(A i j:ℚ)*v j := by
    symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    by_cases h : A i j=0
    · simp [h]
    · rw [hv j (fun r => hj (col_mem.mpr ⟨r,h⟩)),mul_zero]
  have passive (v : J → ℚ) (hv : ∀ j, j∉R → v j=0) (i : I) (hi : i∉T) :
      (∑ j, (A i j:ℚ)*v j)=0 := by
    have h : cols A R i=∅ := not_nonempty_iff_eq_empty.mp (fun hh => hi (row_mem.mpr hh))
    simp [restr v hv i,h]
  have rank : R.card ≤ T.card := support_rank A R T (fun v hv hz =>
    hker v hv (fun i => if hi : i∈T then hz i hi else passive v hv i hi))
  have colLB (i : I) (hi : i∈T) : 2 ≤ (cols A R i).card := two_needed ex signed hi
  have cnt : ∑ i∈T,(cols A R i).card = ∑ j∈R,(incident A j).card := pair_count A R
  have lb : 2*T.card ≤ ∑ i∈T,(cols A R i).card := by
    simpa [Nat.mul_comm] using sum_le_sum (fun i hi => colLB i hi)
  have ub : ∑ j∈R,(incident A j).card ≤ 2*R.card := by
    simpa [Nat.mul_comm] using sum_le_sum (fun j (_ : j∈R) => sparse j)
  have hCard : R.card=T.card := by omega
  have both : (∀ i∈T, (cols A R i).card=2) ∧ ∀ j∈R, (incident A j).card=2 := by
    constructor
    · intro i hi
      have eq : (∑ _i∈T, (2:ℕ)) = ∑ i∈T,(cols A R i).card := by
        simp only [sum_const,smul_eq_mul]
        omega
      exact ((sum_eq_sum_iff_of_le (fun i hi => colLB i hi)).mp eq i hi).symm
    · apply (sum_eq_sum_iff_of_le (fun j (_ : j∈R) => sparse j)).mp
      simp only [sum_const,smul_eq_mul]
      omega
  let D (j : J) : ℚ := if j∈R then Int.fract (x j)-1/2 else 0
  have hD (j : J) (hj : j∉R) : D j=0 := if_neg hj
  have kD (i : I) : ∑ j, (A i j:ℚ)*D j=0 := by
    by_cases hi : i∈T
    · rw [restr D hD]
      obtain ⟨j,k,hjk,hjk'⟩ := card_eq_two.mp (both.1 i hi)
      have j₀ := col_mem.mp (show j∈cols A R i by rw [hjk']; simp)
      have k₀ := col_mem.mp (show k∈cols A R i by rw [hjk']; simp)
      have e := sum_frac ex i
      change ∑ j∈cols A R i, (A i j:ℚ)*Int.fract (x j) = _ at e
      rw [hjk',sum_insert (by simpa using hjk : j∉({k}:Finset J)),sum_singleton] at e ⊢
      rw [show D j = Int.fract (x j)-1/2 from if_pos j₀.1,
        show D k = Int.fract (x k)-1/2 from if_pos k₀.1]
      exact sign_balance (A i j) (A i k) _ _ _ ((signed i j).resolve_left j₀.2) ((signed i k).resolve_left k₀.2)
        ⟨frac_pos (frac_mem.mp j₀.1),Int.fract_lt_one _⟩
        ⟨frac_pos (frac_mem.mp k₀.1),Int.fract_lt_one _⟩ e
    · exact passive D hD i hi
  have zero := hker D hD kD
  refine ⟨x,lx,ex,fun j => ?_,fun oriented j => ?_⟩
  · by_cases hj : j∈R
    · have hz := congrFun zero j
      change D j=0 at hz
      rw [show D j = Int.fract (x j)-1/2 from if_pos hj] at hz
      refine ⟨2*⌊x j⌋+1,?_⟩
      push_cast
      linarith [Int.floor_add_fract (x j)]
    · have hf : Int.fract (x j)=0 := by 
        by_contra hh
        exact hj (frac_mem.mpr hh)
      obtain ⟨v,hv⟩ := (integral_iff _).mp hf
      exact ⟨2*v,by push_cast; rw [hv]⟩
  · apply (integral_iff _).mp
    by_contra hfrac
    have non : R.Nonempty := ⟨j,frac_mem.mpr hfrac⟩
    have hPos : 0<T.card := by rw [←hCard]; exact card_pos.mpr non
    have active : T.Nonempty := card_pos.mp hPos
    obtain ⟨i,hi⟩ := active
    have no_row : R.card ≤ (T.erase i).card := by
      apply support_rank A R (T.erase i)
      intro v hv hz
      apply hker v hv
      let F (i : I) : ℚ := ∑ j, (A i j:ℚ)*v j
      have total : ∑ k∈T, F k=0 := by
        have restrict : ∀ k : I, F k = ∑ j∈R,(A k j:ℚ)*v j := by
          intro k
          symm
          apply sum_subset (subset_univ _)
          intro a _ ha
          rw [hv a ha,mul_zero]
        simp only [restrict]
        rw [sum_comm]
        apply sum_eq_zero
        intro a ha
        have hA : incident A a ⊆ T := fun q hq => row_mem.mpr ⟨a,col_mem.mpr ⟨ha,inc_mem.mp hq⟩⟩
        rw [←sum_subset hA (fun k _ h => by
          have h' : A k a=0 := by by_contra hn; exact h (inc_mem.mpr hn)
          simp [h'])]
        obtain ⟨k,j,hne,he⟩ := card_eq_two.mp (both.2 a ha)
        have hk := inc_mem.mp (show k∈incident A a by rw [he]; simp)
        have hj := inc_mem.mp (show j∈incident A a by rw [he]; simp)
        rw [he,sum_insert (by simpa using hne : k∉({j}:Finset I)),sum_singleton,←add_mul]
        have h := oriented a k j hne hk hj
        exact (by exact_mod_cast h : (A k a:ℚ)+(A j a:ℚ)=0) ▸ zero_mul (v a)
      intro k
      by_cases hk : k∈T
      · by_cases he : k=i
        · subst k
          have hT := sum_erase_add T F hi
          rw [total,sum_eq_zero (fun t ht => hz t ht),zero_add] at hT
          exact hT
        · exact hz k (mem_erase.mpr ⟨he,hk⟩)
      · exact passive v hv k hk
    rw [card_erase_of_mem hi] at no_row
    omega

private abbrev Color := Fin 3
private abbrev ColorGrid := ℕ → ℕ → Color
private abbrev FieldGrid := ℕ → ℕ → ℤ

private def jump (a b : Color) : ℤ := if (a.val+1)%3=b.val then 1 else -1

private def horizontal (f : ColorGrid) : FieldGrid := fun x y => jump (f x y) (f (x+1) y)
private def vertical (f : ColorGrid) : FieldGrid := fun x y => jump (f x y) (f x (y+1))

private def runSum (f : ℕ → ℤ) (a n : ℕ) := ∑ i∈range n, f (a+i)

private theorem run_add (f : ℕ → ℤ) (x a b : ℕ) :
    runSum f x (a+b)=runSum f x a+runSum f (x+a) b := by
  unfold runSum
  rw [sum_range_add]
  simp only [Nat.add_assoc]

private theorem run_chunk (f : ℕ → ℤ) (x n k : ℕ) :
    runSum f (k*x) (k*n) = ∑ i∈range n, runSum f (k*(x+i)) k := by
  induction n with
  | zero => simp [runSum]
  | succ n ih =>
    rw [Nat.mul_succ,run_add,ih,sum_range_succ,Nat.mul_add]

private theorem run_bound (f : ℕ → ℤ) (a n : ℕ) (h : ∀ i<n, |f (a+i)|≤1) :
    |runSum f a n|≤n := by
  have h₁ : ∑ i∈range n, f (a+i) ≤ ∑ _i∈range n,(1:ℤ) :=
    sum_le_sum (fun i hi => (abs_le.mp (h i (mem_range.mp hi))).2)
  have h₂ : ∑ _i∈range n,(-1:ℤ) ≤ ∑ i∈range n,f (a+i) :=
    sum_le_sum (fun i hi => (abs_le.mp (h i (mem_range.mp hi))).1)
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,mul_neg] at h₁ h₂
  exact abs_le.mpr ⟨h₂,h₁⟩

private def boxFlux (h v : FieldGrid) (x y a b : ℕ) :=
  (runSum (fun u => h u y) x a - runSum (fun u => h u (y+b)) x a) +
    (runSum (fun w => v (x+a) w) y b - runSum (v x) y b)

private theorem flux_divide_x (h v : FieldGrid) (x y a a' b : ℕ) :
    boxFlux h v x y (a+a') b=boxFlux h v x y a b+boxFlux h v (x+a) y a' b := by
  unfold boxFlux
  rw [run_add,run_add,Nat.add_assoc]
  ring

private theorem flux_divide_y (h v : FieldGrid) (x y a b b' : ℕ) :
    boxFlux h v x y a (b+b')=boxFlux h v x y a b+boxFlux h v x (y+b) a b' := by
  unfold boxFlux
  rw [run_add,run_add,Nat.add_assoc]
  ring

private def curl (h v : FieldGrid) (x y : ℕ) := h x y+v (x+1) y-h x (y+1)-v x y

private theorem flux_cell (h v : FieldGrid) (x y : ℕ) : boxFlux h v x y 1 1 = curl h v x y := by
  unfold boxFlux runSum curl
  simp
  ring

private theorem flux_sum (h v : FieldGrid) (x y a b : ℕ) :
    boxFlux h v x y a b = ∑ i∈range a, ∑ j∈range b,curl h v (x+i) (y+j) := by
  have col (u : ℕ) (b : ℕ) : boxFlux h v u y 1 b = ∑ j∈range b,curl h v u (y+j) := by
    induction b with
    | zero => simp [boxFlux,runSum]
    | succ b ih => rw [flux_divide_y,ih,flux_cell,sum_range_succ]
  induction a with
  | zero => simp [boxFlux,runSum]
  | succ a ih => rw [flux_divide_x,ih,col,sum_range_succ]

private theorem cell_proper_flux : ∀ a b c d : Color, a≠b → b≠d → c≠d → a≠c →
    jump a b+jump b d-jump c d-jump a c=0 := by decide +kernel

private def band (b l k x : ℕ) := x%(k*(b+l))≤k*b
private def meshAt (b l k x y : ℕ) := band b l k x ∨ band b l k y
private def squareCell (b l x y : ℕ) := x%(b+l)<b ∨ y%(b+l)<b

private theorem band_inside {b l k i t : ℕ} (hl : 0<l) (hk : 0<k)
    (h : i%(b+l)<b) (ht : t≤k) : band b l k (k*i+t) := by
  have e : (k*i+t)%(k*(b+l)) = (k*(i%(b+l))+t)%(k*(b+l)) := by
    rw [←Nat.mod_add_mod (k*i) (k*(b+l)) t,Nat.mul_mod_mul_left]
  have h₁ := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at h₁
  have h₂ := Nat.mul_lt_mul_of_pos_left (show b<b+l by omega) hk
  unfold band
  rw [e,Nat.mod_eq_of_lt (by omega)]
  omega

private theorem band_macro {b l k i : ℕ} (hk : 0<k) :
    band b l k (k*i) ↔ i%(b+l)≤b := by
  unfold band
  rw [Nat.mul_mod_mul_left]
  exact Nat.mul_le_mul_left_iff hk

private theorem some_band_point {b l k i : ℕ} (hl : 2≤l) (hk : 0<k)
    (h : b ≤ i % (b+l)) {u : ℕ} (hu : u<k) :
    ¬band b l k (k*i+u) ∨ ¬band b l k (k*i+(u+1)) := by
  let q := b+l
  let r := i%q
  have hr : r<q := Nat.mod_lt _ (by dsimp [q]; omega)
  have e (v : ℕ) : (k*i+v)%(k*q) = (k*r+v)%(k*q) := by
    dsimp only [r]
    rw [←Nat.mod_add_mod (k*i) (k*q) v,Nat.mul_mod_mul_left]
  by_cases eq : r=b
  · have h₁ : k*b+k < k*q := by
      rw [←Nat.mul_succ]
      exact Nat.mul_lt_mul_of_pos_left (by dsimp [q]; omega) hk
    right
    unfold band
    change ¬(k*i+(u+1))%(k*q)≤k*b
    rw [e,eq,Nat.mod_eq_of_lt (by omega)]
    omega
  · have hr' : b+1≤ r := by dsimp [r,q] at eq; dsimp [r,q]; omega
    have h₁ := Nat.mul_le_mul_left k hr'
    have h₂ := Nat.mul_le_mul_left k (show r+1≤q by omega)
    rw [Nat.mul_succ] at h₁ h₂
    left
    unfold band
    change ¬(k*i+u)%(k*q)≤k*b
    rw [e,Nat.mod_eq_of_lt (by omega)]
    omega

private theorem covers_grid {d k x : ℕ} (hd : 0<d) (hk : 0<k) (h : x≤k*d) :
    ∃ i<d, ∃ t≤k, x=k*i+t := by
  by_cases hx : x=k*d
  · exact ⟨d-1,by omega,k,le_rfl,by rw [hx,←Nat.mul_succ]; exact congrArg (k*·) (by omega)⟩
  · have h' : x<k*d := lt_of_le_of_ne h hx
    refine ⟨x/k,(Nat.div_lt_iff_lt_mul hk).mpr (by simpa [Nat.mul_comm] using h'),x%k,(Nat.mod_lt _ hk).le,?_⟩
    have hD := Nat.mod_add_div x k
    omega

private theorem covers_band {s b l k x : ℕ} (hb : 0<b) (hl : 0<l) (hk : 0<k)
    (h : x≤k*(s*(b+l)+b)) (hx : band b l k x) :
    ∃ i < s*(b+l)+b, ∃ t ≤ k, x=k*i+t ∧ i%(b+l)<b := by
  let p := b+l
  let d := s*p+b
  have hp : 0<p := by dsimp [p]; omega
  have hpb : b<p := by dsimp [p]; omega
  have hd : 0<d := by dsimp [d]; omega
  obtain ⟨i,hi,u,hu,he⟩ := covers_grid hd hk (show x≤k*d from h)
  have e (j v : ℕ) : (k*j+v)%(k*p) = (k*(j%p)+v)%(k*p) := by
    rw [←Nat.mod_add_mod (k*j) (k*p) v,Nat.mul_mod_mul_left]
  by_cases hi' : i%p<b
  · exact ⟨i,hi,u,hu,he,hi'⟩
  · by_cases hu' : u<k
    · have sum : k*(i%p)+u < k*p := by
        have h := Nat.mul_le_mul_left k (show i%p+1≤p from Nat.mod_lt _ hp)
        rw [Nat.mul_succ] at h
        omega
      show ∃ i<d,∃ t≤k,x=k*i+t ∧ i%p<b
      change x%(k*p)≤k*b at hx
      rw [he,e,Nat.mod_eq_of_lt sum] at hx
      have hi0 : i%p=b := by
        by_contra! hh
        have h := Nat.mul_le_mul_left k (show b+1 ≤ i % p by omega)
        rw [Nat.mul_succ] at h
        omega
      have hU : u=0 := by rw [hi0] at hx; omega
      have ip : 0 < i := by
        by_contra no
        have e : i=0 := by omega
        simp [e] at hi0
        omega
      have adj : (i-1)%p=b-1 := by
        have h := Nat.mod_add_div i p
        rw [hi0] at h
        have H : i-1=p*(i/p)+(b-1) := by omega
        rw [H,Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨i-1,by omega,k,le_rfl,?_,by rw [adj]; omega⟩
      rw [he,hU,Nat.add_zero,←Nat.mul_succ]
      exact congrArg (k*·) (by omega)
    · have hU : u=k := by omega
      have he' : x=k*(i+1) := by rw [he,hU,Nat.mul_succ]
      rw [he',band_macro hk] at hx
      change (i+1)%p ≤ b at hx
      by_cases R : (i+1)%p<b
      · have id : i+1<d := by
          by_contra h
          have eq : i+1=d := by omega
          have e : d%p=b := by
            dsimp only [d]
            rw [Nat.mul_add_mod',Nat.mod_eq_of_lt hpb]
          rw [eq,e] at R
          omega
        exact ⟨i+1,id,0,by omega,by simp [he'],R⟩
      · have hr : (i+1)%p=b := by omega
        have hi2 : i%p=b-1 := by
          have hh := Nat.mod_add_div (i+1) p
          rw [hr] at hh
          have hh' : i=p*((i+1)/p)+(b-1) := by omega
          rw [hh',Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
        exact (hi' (by rw [hi2]; omega)).elim

private def legalGrid (d b l k : ℕ) (f : ColorGrid) :=
  ∀ x ≤ k*d, ∀ y ≤ k*d, meshAt b l k x y →
    (x<k*d → meshAt b l k (x+1) y → f x y≠f (x+1) y) ∧
    (y<k*d → meshAt b l k x (y+1) → f x y≠f x (y+1))

private def coarseH (k : ℕ) (f : ColorGrid) : FieldGrid :=
  fun i j => runSum (fun x => horizontal f x (k*j)) (k*i) k

private def coarseV (k : ℕ) (f : ColorGrid) : FieldGrid :=
  fun i j => runSum (vertical f (k*i)) (k*j) k

private theorem coarse_flux (h v : FieldGrid) (k x y a b : ℕ) :
    boxFlux (fun i j => runSum (fun x => h x (k*j)) (k*i) k)
      (fun i j => runSum (v (k*i)) (k*j) k) x y a b = boxFlux h v (k*x) (k*y) (k*a) (k*b) := by
  unfold boxFlux
  simp only [runSum]
  have hh (x n y : ℕ) : (∑ i∈range n,∑ j∈range k,h (k*(x+i)+j) y) =
      (∑ i∈range (k*n),h (k*x+i) y) := (run_chunk (fun u => h u y) x n k).symm
  have hv (x y n : ℕ) : (∑ i∈range n,∑ j∈range k,v x (k*(y+i)+j)) =
      (∑ i∈range (k*n),v x (k*y+i)) := (run_chunk (v x) y n k).symm
  rw [hh,hh,hv,hv,Nat.mul_add k x a,Nat.mul_add k y b]

private theorem coarse_cell_zero {d b l k i j : ℕ} (hl : 0<l) (hk : 0<k) (hi : i<d) (hj : j<d)
    (hs : squareCell b l i j) {f : ColorGrid} (h : legalGrid d b l k f) :
    curl (coarseH k f) (coarseV k f) i j=0 := by
  rw [←flux_cell]
  have eq := coarse_flux (horizontal f) (vertical f) k i j 1 1
  change boxFlux (coarseH k f) (coarseV k f) i j 1 1 = _ at eq
  rw [eq]
  simp only [Nat.mul_one,flux_sum]
  apply sum_eq_zero
  intro u hu
  apply sum_eq_zero
  intro v hv
  have hU := mem_range.mp hu
  have hV := mem_range.mp hv
  have hx : k*i+u<k*d := (Nat.lt_of_lt_of_le (by omega : k*i+u < k*i+k))
    (by rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi)
  have hy : k*j+v<k*d := (Nat.lt_of_lt_of_le (by omega : k*j+v < k*j+k))
    (by rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj)
  have hm (u' v' : ℕ) (hu' : u'≤k) (hv' : v'≤k) : meshAt b l k (k*i+u') (k*j+v') :=
    hs.imp (fun h => band_inside hl hk h hu') (fun h => band_inside hl hk h hv')
  have m₀ := hm u v hU.le hV.le
  have m₁ := hm (u+1) v hU hV.le
  have m₂ := hm u (v+1) hU.le hV
  have m₃ := hm (u+1) (v+1) hU hV
  simp only [←Nat.add_assoc] at m₁ m₂ m₃
  have h₀ := h _ hx.le _ hy.le m₀
  have h₁ := h _ hx _ hy.le m₁
  have h₂ := h _ hx.le _ hy m₂
  exact cell_proper_flux _ _ _ _ (h₀.1 hx m₁) (h₁.2 hy m₃) (h₂.1 hx m₃) (h₀.2 hy m₂)

private def WireBound (k : ℕ) (f : FieldGrid) :=
  ∀ i j, |f i j|≤(k:ℤ) ∧ (f i j)%2=(k:ℤ)%2 ∧ 3 ∣ f i j

private def patchGrid (k : ℕ) (h v : FieldGrid) (x y : ℕ) : Color :=
  let i := x/k
  let j := y/k
  let a := ((x%k:ℕ):ℤ)
  let b := ((y%k:ℕ):ℤ)
  if a=0 then if b=0 then digit 0 else digit (segment k (v i j) b)
  else if b=0 then digit (segment k (h i j) a)
  else digit (capSurface k (h i j) (v i j) (h i j+v (i+1) j) a b)

private theorem division {k i r : ℕ} (hk : 0<k) (hr : r<k) :
    (k*i+r)/k=i ∧ (k*i+r)%k=r := by
  rw [Nat.mul_add_div hk,Nat.mul_add_mod,Nat.div_eq_of_lt hr,Nat.mod_eq_of_lt hr,Nat.add_zero]
  exact ⟨rfl,rfl⟩

private theorem patch_h (k : ℕ) (h v : FieldGrid) (hk : 0<k) (hb : WireBound k h)
    (i j u : ℕ) (hu : u≤k) :
    patchGrid k h v (k*i+u) (k*j) = digit (segment k (h i j) u) := by
  by_cases hU : u=k
  · subst u
    rw [←Nat.mul_succ,segment_end (hb i j).1]
    have q : digit (h i j)=digit 0 := by simpa using digit_shift 0 (h i j) (hb i j).2.2
    simp [patchGrid,q]
  · have h := division (i:=i) hk (lt_of_le_of_ne hu hU)
    by_cases e : u=0
    · subst u
      simp [patchGrid,segment_start (hb i j).1]
    · have he : (u:ℤ)≠0 := by exact_mod_cast e
      simp [patchGrid,h.1,h.2,e,he,Nat.mul_div_cancel_left _ hk]

private theorem patch_v (k : ℕ) (h v : FieldGrid) (hk : 0<k) (hb : WireBound k v)
    (i j u : ℕ) (hu : u≤k) :
    patchGrid k h v (k*i) (k*j+u) = digit (segment k (v i j) u) := by
  by_cases hU : u=k
  · subst u
    rw [←Nat.mul_succ,segment_end (hb i j).1]
    have q : digit (v i j)=digit 0 := by simpa using digit_shift 0 (v i j) (hb i j).2.2
    simp [patchGrid,q]
  · have h := division (i:=j) hk (lt_of_le_of_ne hu hU)
    by_cases e : u=0
    · subst u
      simp [patchGrid,segment_start (hb i j).1]
    · have he : (u:ℤ)≠0 := by exact_mod_cast e
      simp [patchGrid,h.1,h.2,e,he,Nat.mul_div_cancel_left _ hk]

private theorem patch_square (k : ℕ) (h v : FieldGrid) (hk : 0<k) (hb : WireBound k h) (vb : WireBound k v)
    (i j u w : ℕ) (hu : u≤k) (hw : w≤k) (hr : curl h v i j=0) :
    patchGrid k h v (k*i+u) (k*j+w) =
      digit (capSurface k (h i j) (v i j) (h i j+v (i+1) j) u w) := by
  have a : h i j+v (i+1) j-v i j=h i (j+1) := by unfold curl at hr; omega
  have b : h i j+v (i+1) j-h i j=v (i+1) j := by ring
  have bounded : |h i j|≤(k:ℤ) ∧ |v i j|≤(k:ℤ) ∧
      |h i j+v (i+1) j-h i j|≤(k:ℤ) ∧ |h i j+v (i+1) j-v i j|≤(k:ℤ) := by
    rw [a,b]
    exact ⟨(hb i j).1,(vb i j).1,(vb (i+1) j).1,(hb i (j+1)).1⟩
  have H := surface_boundary k (h i j) (v i j) (h i j+v (i+1) j) bounded
  by_cases U : u=0
  · subst u
    rw [Nat.add_zero,Nat.cast_zero,(H w).2.1]
    exact patch_v k h v hk vb i j w hw
  · by_cases U' : u=k
    · subst u
      rw [←Nat.mul_succ,(H w).2.2.2,b,patch_v k h v hk vb (i+1) j w hw,add_comm (h i j),digit_shift _ _ (hb i j).2.2]
    · by_cases W : w=0
      · subst w
        rw [Nat.add_zero,Nat.cast_zero,(H u).1]
        exact patch_h k h v hk hb i j u hu
      · by_cases W' : w=k
        · subst w
          rw [←Nat.mul_succ,(H u).2.2.1,a,patch_h k h v hk hb i (j+1) u hu,add_comm (v i j),digit_shift _ _ (vb i j).2.2]
        · have hu' := division (i:=i) hk (lt_of_le_of_ne hu U')
          have hw' := division (i:=j) hk (lt_of_le_of_ne hw W')
          have u' : (u:ℤ)≠0 := by exact_mod_cast U
          have w' : (w:ℤ)≠0 := by exact_mod_cast W
          simp [patchGrid,hu'.1,hu'.2,hw'.1,hw'.2,U,W,u',w']

private theorem patch_grid_legal {s b l k : ℕ} (hb : 0<b) (hl : 2≤l) (hk : 0<k)
    (h v : FieldGrid) (hh : WireBound k h) (hv : WireBound k v)
    (cl : ∀ i<s*(b+l)+b,∀ j<s*(b+l)+b, squareCell b l i j → curl h v i j=0) :
    legalGrid (s*(b+l)+b) b l k (patchGrid k h v) := by
  let d := s*(b+l)+b
  have hd : 0<d := by dsimp [d]; omega
  have geom (x y : ℕ) (xH : x<k*d) (yH : y≤k*d) (m₀ : meshAt b l k x y)
      (m₁ : meshAt b l k (x+1) y) :
      ∃ i<d,∃ j<d,∃ u<k,∃ w≤k,x=k*i+u ∧ y=k*j+w ∧ squareCell b l i j := by
    let i := x/k
    let u := x%k
    have hu : u<k := Nat.mod_lt _ hk
    have hx : x=k*i+u := by have ho := Nat.mod_add_div x k; exact (Nat.add_comm _ _).trans ho |>.symm
    have hi : i<d := (Nat.div_lt_iff_lt_mul hk).mpr (by simpa [Nat.mul_comm] using xH)
    by_cases ib : i%(b+l)<b
    · obtain ⟨j,hj,w,hw,hy⟩ := covers_grid hd hk yH
      exact ⟨i,hi,j,hj,u,hu,w,hw,hx,hy,Or.inl ib⟩
    · have hy : band b l k y := by
        rw [hx] at m₀ m₁
        rw [Nat.add_assoc] at m₁
        exact (some_band_point hl hk (le_of_not_gt ib) hu).elim
          (fun h => m₀.resolve_left h) (fun h => m₁.resolve_left h)
      obtain ⟨j,hj,w,hw,hy,hj'⟩ := covers_band hb (by omega : 0<l) hk yH hy
      exact ⟨i,hi,j,hj,u,hu,w,hw,hx,hy,Or.inr hj'⟩
  have par (i j : ℕ) : (h i j)%2=(k:ℤ)%2 ∧ (v i j)%2=(k:ℤ)%2 ∧
      (h i j+v (i+1) j)%2=0 := by
    have q := (hh i j).2.1
    have r := (hv (i+1) j).2.1
    exact ⟨q,(hv i j).2.1,by omega⟩
  intro x hX y hY hM
  constructor
  · intro hX' hN
    obtain ⟨i,hi,j,hj,u,hu,w,hw,hx,hy,hc⟩ := geom x y hX' hY hM hN
    have he : x+1=k*i+(u+1) := by simp [hx,Nat.add_assoc]
    rw [hx,hy,show k*i+u+1=k*i+(u+1) by omega,patch_square k h v hk hh hv i j u w hu.le hw (cl i hi j hj hc),
      patch_square k h v hk hh hv i j (u+1) w hu hw (cl i hi j hj hc)]
    exact (digit_step _ _ (by push_cast; exact surface_horizontal _ _ _ _ _ _ (par i j))).1
  · intro hY' hN
    obtain ⟨j,hj,i,hi,w,hw,u,hu,hy,hx,hc⟩ := geom y x hY' hX (Or.comm.mp hM) (Or.comm.mp hN)
    rw [hx,hy,show k*j+w+1=k*j+(w+1) by omega,patch_square k h v hk hh hv i j u w hu hw.le (cl i hi j hj (Or.comm.mp hc)),
      patch_square k h v hk hh hv i j u (w+1) hu hw (cl i hi j hj (Or.comm.mp hc))]
    exact (digit_step _ _ (by push_cast; exact surface_vertical _ _ _ _ _ _ (par i j))).1

private theorem sum_telescope (f : ℕ → ℤ) (n : ℕ) : (∑ i∈range n,(f (i+1)-f i))=f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

private theorem patch_gain (k : ℕ) (h v : FieldGrid) (hk : 0<k) (hh : WireBound k h) (hv : WireBound k v) :
    coarseH k (patchGrid k h v)=h ∧ coarseV k (patchGrid k h v)=v := by
  constructor
  · funext i j
    unfold coarseH runSum horizontal
    have e (u : ℕ) (hu : u<k) :
      jump (patchGrid k h v (k*i+u) (k*j)) (patchGrid k h v (k*i+u+1) (k*j)) =
        segment k (h i j) (u+1:ℕ)-segment k (h i j) u := by
      rw [show k*i+u+1=k*i+(u+1) by omega,patch_h k h v hk hh i j u hu.le,patch_h k h v hk hh i j (u+1) hu]
      exact (digit_step _ _ (by push_cast; exact segment_step _ _ _ (hh i j).2.1)).2
    rw [show (∑ u∈range k,jump (patchGrid k h v (k*i+u) (k*j))
        (patchGrid k h v (k*i+u+1) (k*j))) = ∑ u∈range k,
        (segment k (h i j) (u+1:ℕ)-segment k (h i j) u) from sum_congr rfl (fun u hu => e u (mem_range.mp hu))]
    rw [sum_telescope (fun u => segment k (h i j) (u:ℤ)) k,segment_end (hh i j).1,
      Nat.cast_zero,segment_start (hh i j).1,sub_zero]
  · funext i j
    unfold coarseV runSum vertical
    have e (u : ℕ) (hu : u<k) :
      jump (patchGrid k h v (k*i) (k*j+u)) (patchGrid k h v (k*i) (k*j+u+1)) =
        segment k (v i j) (u+1:ℕ)-segment k (v i j) u := by
      rw [show k*j+u+1=k*j+(u+1) by omega,patch_v k h v hk hv i j u hu.le,patch_v k h v hk hv i j (u+1) hu]
      exact (digit_step _ _ (by push_cast; exact segment_step _ _ _ (hv i j).2.1)).2
    rw [show (∑ u∈range k,jump (patchGrid k h v (k*i) (k*j+u))
        (patchGrid k h v (k*i) (k*j+u+1))) = ∑ u∈range k,
        (segment k (v i j) (u+1:ℕ)-segment k (v i j) u) from sum_congr rfl (fun u hu => e u (mem_range.mp hu))]
    rw [sum_telescope (fun u => segment k (v i j) (u:ℤ)) k,segment_end (hv i j).1,
      Nat.cast_zero,segment_start (hv i j).1,sub_zero]

private def sign (b : Bool) : ℤ := if b then 1 else -1

private theorem sign_cases (b : Bool) : sign b=1 ∨ sign b = -1 := by
  cases b <;> simp [sign]

private theorem jump_rev : ∀ a b : Color, a≠b → jump a b = -jump b a := by decide +kernel

private theorem jump_unit (a b : Color) : |jump a b|=1 := by
  unfold jump
  split <;> norm_num

private def wordstep (w : ℕ → Bool) (i : ℕ) := sign (w i)

private def RimFine (d k : ℕ) (w : ℕ → Bool) (f : ColorGrid) :=
  ∀ i < k*d,
    jump (f i 0) (f (i+1) 0) = wordstep w (i/k) ∧
    jump (f (k*d) i) (f (k*d) (i+1)) = wordstep w (d+i/k) ∧
    jump (f (k*d-i) (k*d)) (f (k*d-(i+1)) (k*d)) = wordstep w (2*d+i/k) ∧
    jump (f 0 (k*d-i)) (f 0 (k*d-(i+1))) = wordstep w (3*d+i/k)

private def baseH (d : ℕ) (w : ℕ → Bool) (i j : ℕ) : Option ℤ :=
  if i<d then if j=0 then some (wordstep w i) else
    if j=d then some (-wordstep w (2*d+(d-1-i))) else none else none

private def baseV (d : ℕ) (w : ℕ → Bool) (i j : ℕ) : Option ℤ :=
  if j<d then if i=0 then some (-wordstep w (3*d+(d-1-j))) else
    if i=d then some (wordstep w (d+j)) else none else none

private theorem ground_sign {d : ℕ} {w : ℕ → Bool} {i j : ℕ} {u : ℤ}
    (h : baseH d w i j=some u ∨ baseV d w i j=some u) : u=1 ∨ u = -1 := by
  rcases h with h|h
  · unfold baseH at h
    split_ifs at h <;> simp_all
    all_goals have H := sign_cases (w i); have T := sign_cases (w (2*d+(d-1-i)))
              unfold wordstep at *; omega
  · unfold baseV at h
    split_ifs at h <;> simp_all
    all_goals have H := sign_cases (w (3*d+(d-1-j))); have T := sign_cases (w (d+j))
              unfold wordstep at *; omega

private theorem mark_reverse {d k i u : ℕ} (hk : 0<k) (hi : i<d) (hu : u<k) :
    let n := k*d-(k*i+u+1)
    n<k*d ∧ k*d-n=k*i+u+1 ∧ k*d-(n+1)=k*i+u ∧ n/k=d-1-i := by
  let z := d-1-i
  let a := k-1-u
  have e : k*d=k*i+k*z+k := by
    have h : d=i+z+1 := by dsimp [z]; omega
    conv_lhs => rw [h,Nat.mul_add,Nat.mul_add,Nat.mul_one]
  have b : (k*d-(k*i+u+1))=k*z+a := by dsimp [a]; omega
  dsimp only
  have ha : a<k := by dsimp [a]; omega
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [b,(division hk ha).1]

private theorem source_rim {s b l k : ℕ} (hb : 0<b) (hl : 0<l) (hk : 0<k)
    (f : ColorGrid) (w : ℕ → Bool) (h : legalGrid (s*(b+l)+b) b l k f) (hr : RimFine (s*(b+l)+b) k w f) :
    let d := s*(b+l)+b
    (∀ i j u, baseH d w i j=some u → coarseH k f i j=(k:ℤ)*u) ∧
    (∀ i j u, baseV d w i j=some u → coarseV k f i j=(k:ℤ)*u) := by
  let d := s*(b+l)+b
  have hd : 0<d := by dsimp [d]; omega
  have at0 : band b l k 0 := by simp [band]
  have atD : band b l k (k*d) := by
    rw [band_macro hk]
    dsimp only [d]
    rw [Nat.mul_add_mod',Nat.mod_eq_of_lt (show b<b+l by omega)]
  have valid (i a : ℕ) (hi : i<d) (ha : a<k) : k*i+a<k*d := by
    have H := Nat.mul_le_mul_left k hi
    change k*(i+1) ≤ k*d at H
    rw [Nat.mul_succ] at H
    omega
  constructor
  · intro i j u he
    change baseH d w i j=some u at he
    by_cases hi : i<d
    · by_cases j0 : j=0
      · subst j
        have e : u=wordstep w i := by simpa [baseH,hi] using he.symm
        subst u
        unfold coarseH runSum
        simp only [Nat.mul_zero]
        rw [show (∑ a∈range k,horizontal f (k*i+a) 0) = ∑ _a∈range k,wordstep w i from
          sum_congr rfl (fun a ha => by
            have h := (hr (k*i+a) (valid i a hi (mem_range.mp ha))).1
            rw [(division hk (mem_range.mp ha)).1] at h
            exact h)]
        simp [nsmul_eq_mul]
      · by_cases jd : j=d
        · subst j
          have e : u= -wordstep w (2*d+(d-1-i)) := by simpa [baseH,hi,j0] using he.symm
          subst u
          unfold coarseH runSum
          rw [show (∑ a∈range k,horizontal f (k*i+a) (k*d)) = ∑ _a∈range k,-wordstep w (2*d+(d-1-i)) from
            sum_congr rfl (fun a ha => by
              obtain ⟨hlt,h₁,h₂,h₃⟩ := mark_reverse hk hi (mem_range.mp ha)
              have hR := (hr _ hlt).2.2.1
              rw [h₁,h₂,h₃] at hR
              have hJ := ((h (k*i+a) (valid i a hi (mem_range.mp ha)).le (k*d) le_rfl
                (Or.inr atD)).1 (valid i a hi (mem_range.mp ha)) (Or.inr atD))
              exact (jump_rev _ _ hJ).trans (congrArg Neg.neg hR))]
          simp [nsmul_eq_mul]
        · simp [baseH,hi,j0,jd] at he
    · simp [baseH,hi] at he
  · intro i j u he
    change baseV d w i j=some u at he
    by_cases hj : j<d
    · by_cases i0 : i=0
      · subst i
        have e : u= -wordstep w (3*d+(d-1-j)) := by simpa [baseV,hj] using he.symm
        subst u
        unfold coarseV runSum
        simp only [Nat.mul_zero]
        rw [show (∑ a∈range k,vertical f 0 (k*j+a)) = ∑ _a∈range k,-wordstep w (3*d+(d-1-j)) from
          sum_congr rfl (fun a ha => by
            obtain ⟨hlt,h₁,h₂,h₃⟩ := mark_reverse hk hj (mem_range.mp ha)
            have hR := (hr _ hlt).2.2.2
            rw [h₁,h₂,h₃] at hR
            have hJ := ((h 0 (by omega) (k*j+a) (valid j a hj (mem_range.mp ha)).le
              (Or.inl at0)).2 (valid j a hj (mem_range.mp ha)) (Or.inl at0))
            exact (jump_rev _ _ hJ).trans (congrArg Neg.neg hR))]
        simp [nsmul_eq_mul]
      · by_cases id : i=d
        · subst i
          have e : u=wordstep w (d+j) := by simpa [baseV,hj,i0] using he.symm
          subst u
          unfold coarseV runSum
          rw [show (∑ a∈range k,vertical f (k*d) (k*j+a)) = ∑ _a∈range k,wordstep w (d+j) from
            sum_congr rfl (fun a ha => by
              have h := (hr (k*j+a) (valid j a hj (mem_range.mp ha))).2.1
              rw [(division hk (mem_range.mp ha)).1] at h
              exact h)]
          simp [nsmul_eq_mul]
        · simp [baseV,hj,i0,id] at he
    · simp [baseV,hj] at he

private theorem fixed_steps (k : ℕ) (hk : 0<k) (h v : FieldGrid)
    (hb : WireBound k h) (vb : WireBound k v) :
    (∀ i j u, h i j=(k:ℤ)*u → (u=1 ∨ u = -1) → ∀ a<k,
      horizontal (patchGrid k h v) (k*i+a) (k*j)=u) ∧
    (∀ i j u, v i j=(k:ℤ)*u → (u=1 ∨ u = -1) → ∀ a<k,
      vertical (patchGrid k h v) (k*i) (k*j+a)=u) := by
  have line (u : ℤ) (hu : u=1 ∨ u = -1) (a : ℤ) (h₀ : 0≤a) (h₁ : a≤k) :
      segment k ((k:ℤ)*u) a=(u:ℤ)*a := by
    unfold segment
    rcases hu with rfl|rfl
    · rw [mul_one,one_mul,min_eq_left (by omega)]
    · rw [mul_neg_one,neg_one_mul,min_eq_right (by omega)]
      omega
  constructor
  · intro i j u he hu a ha
    unfold horizontal
    rw [show k*i+a+1=k*i+(a+1) by omega,patch_h k h v hk hb i j a ha.le,patch_h k h v hk hb i j (a+1) ha,he]
    rw [line u hu _ (by positivity) (by exact_mod_cast ha.le),
      line u hu _ (by positivity) (by exact_mod_cast Nat.succ_le_of_lt ha)]
    have eq : u*((a+1:ℕ):ℤ)-u*(a:ℤ)=u := by push_cast; ring
    exact (digit_step _ _ (by rw [eq]; rcases hu with rfl|rfl <;> norm_num)).2.trans eq
  · intro i j u he hu a ha
    unfold vertical
    rw [show k*j+a+1=k*j+(a+1) by omega,patch_v k h v hk vb i j a ha.le,patch_v k h v hk vb i j (a+1) ha,he]
    rw [line u hu _ (by positivity) (by exact_mod_cast ha.le),
      line u hu _ (by positivity) (by exact_mod_cast Nat.succ_le_of_lt ha)]
    have eq : u*((a+1:ℕ):ℤ)-u*(a:ℤ)=u := by push_cast; ring
    exact (digit_step _ _ (by rw [eq]; rcases hu with rfl|rfl <;> norm_num)).2.trans eq

private theorem restore_rim {d b l k : ℕ} (hk : 0<k) (h v : FieldGrid)
    (hh : WireBound k h) (hv : WireBound k v) (w : ℕ → Bool)
    (baseh : ∀ i j u, baseH d w i j=some u → h i j=(k:ℤ)*u)
    (basev : ∀ i j u, baseV d w i j=some u → v i j=(k:ℤ)*u)
    (atD : band b l k (k*d)) (hG : legalGrid d b l k (patchGrid k h v)) :
    RimFine d k w (patchGrid k h v) := by
  let f := patchGrid k h v
  have at0 : band b l k 0 := by simp [band]
  obtain ⟨hf,hg⟩ := fixed_steps k hk h v hh hv
  have elm (i : ℕ) (hi : i<k*d) :
      let j := i/k
      let r := i%k
      j<d ∧ r<k ∧ i=k*j+r := by
    dsimp only
    exact ⟨(Nat.div_lt_iff_lt_mul hk).mpr (by simpa [Nat.mul_comm] using hi),
      Nat.mod_lt _ hk,by have h := Nat.mod_add_div i k; omega⟩
  intro n hn
  have hd : d≠0 := by intro hd; subst d; simp at hn
  obtain ⟨jlt,rlt,eq⟩ := elm n hn
  have R : k*d-(n+1)<k*d := by omega
  let j := (k*d-(n+1))/k
  let r := (k*d-(n+1))%k
  obtain ⟨jlt',rlt',eq'⟩ := elm (k*d-(n+1)) R
  change j<d at jlt'
  change r<k at rlt'
  change k*d-(n+1)=k*j+r at eq'
  have E : n=k*d-(k*j+r+1) := by omega
  have e₀ : k*d-n=k*j+r+1 := by omega
  have e₁ : n/k = d-1-j := by
    change n/k=_
    nth_rw 1 [E]
    exact (mark_reverse hk jlt' rlt').2.2.2
  refine ⟨?_,?_,?_,?_⟩
  · have he : baseH d w (n/k) 0=some (wordstep w (n/k)) := by simp [baseH,jlt]
    have h₁ := hf _ _ _ (baseh _ _ _ he) (sign_cases _) _ rlt
    rw [Nat.mul_zero,←eq] at h₁
    exact h₁
  · have he : baseV d w d (n/k)=some (wordstep w (d+n/k)) := by simp [baseV,jlt,hd]
    have h₁ := hg _ _ _ (basev _ _ _ he) (sign_cases _) _ rlt
    rw [←eq] at h₁
    exact h₁
  · have he : baseH d w j d=some (-wordstep w (2*d+(d-1-j))) := by simp [baseH,jlt',hd]
    have hS : -wordstep w (2*d+(d-1-j))=1 ∨ -wordstep w (2*d+(d-1-j)) = -1 := by
      rcases sign_cases (w (2*d+(d-1-j))) with h|h <;> simp [wordstep,h]
    have step := hf _ _ _ (baseh _ _ _ he) hS _ rlt'
    have hz : k*j+r<k*d := by omega
    have ne := ((hG _ hz.le _ le_rfl (Or.inr atD)).1 hz (Or.inr atD))
    rw [e₀,eq',e₁]
    exact (jump_rev _ _ ne.symm).trans (by unfold horizontal at step; rw [step,neg_neg])
  · have he : baseV d w 0 j=some (-wordstep w (3*d+(d-1-j))) := by simp [baseV,jlt']
    have hS : -wordstep w (3*d+(d-1-j))=1 ∨ -wordstep w (3*d+(d-1-j)) = -1 := by
      rcases sign_cases (w (3*d+(d-1-j))) with h|h <;> simp [wordstep,h]
    have step := hg _ _ _ (basev _ _ _ he) hS _ rlt'
    rw [Nat.mul_zero] at step
    have hz : k*j+r<k*d := by omega
    have ne := ((hG 0 (by omega) _ hz.le (Or.inl at0)).2 hz (Or.inl at0))
    rw [e₀,eq',e₁]
    exact (jump_rev _ _ ne.symm).trans (by unfold vertical at step; rw [step,neg_neg])

private abbrev Grid {R : Type} := ℕ → ℕ → R

private def total {R : Type} [AddCommMonoid R] (n : ℕ) (F : @Grid R) :=
  ∑ i∈range n,∑ j∈range n,F i j

private theorem total_swap {R : Type} [AddCommMonoid R] (n : ℕ) (F : @Grid R) :
    total n (fun i j => F j i) = total n F := by unfold total; exact sum_comm

private theorem total_restrict {R : Type} [AddCommMonoid R] (n : ℕ) (F : @Grid R)
    (f₁ : ∀ i, F n i=0) (f₂ : ∀ i, F i n=0) :
    total (n+1) F=total n F := by
  unfold total
  rw [sum_range_succ]
  simp only [f₁,sum_const_zero,add_zero,sum_range_succ,f₂]

private theorem shift_sum {R : Type} [Semiring R] (n : ℕ) (F G : ℕ → R) :
    (∑ i∈range (n+1), (if i=0 then 0 else F (i-1))*G i) =
      ∑ i∈range n,F i*G (i+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,sum_range_succ]; simp

private theorem total_shift_y {R : Type} [Semiring R] (n : ℕ)
    (F G : @Grid R) (h : ∀ i, F n i=0) :
    total (n+1) (fun x y => (if y=0 then 0 else F x (y-1))*G x y) =
      total n (fun x y => F x y*G x (y+1)) := by
  unfold total
  rw [sum_range_succ]
  simp only [h,ite_self,zero_mul,sum_const_zero,add_zero,shift_sum]

private theorem total_shift_x {R : Type} [Semiring R] (n : ℕ)
    (F G : @Grid R) (h : ∀ i, F i n=0) :
    total (n+1) (fun x y => (if x=0 then 0 else F (x-1) y)*G x y) =
      total n (fun x y => F x y*G (x+1) y) := by
  have e := total_shift_y n (fun x y => F y x) (fun x y => G y x) h
  exact ((total_swap (n+1) (fun x y => (if y=0 then 0 else F (y-1) x)*G y x)).trans e).trans
    (total_swap n (fun x y => F x y*G (x+1) y))

private theorem dual_amount {R : Type} [CommRing R] (n : ℕ) (P H V : @Grid R)
    (px : ∀ j, P n j=0) (py : ∀ i, P i n=0) :
    total (n+1) (fun x y => (P x y-(if y=0 then 0 else P x (y-1)))*H x y) +
    total (n+1) (fun x y => ((if x=0 then 0 else P (x-1) y)-P x y)*V x y) =
    total n (fun x y => P x y*(H x y+V (x+1) y-H x (y+1)-V x y)) := by
  have add (F G : @Grid R) (n : ℕ) :
      total n (fun x y => F x y+G x y)=total n F+total n G := by
    simp [total,sum_add_distrib]
  have sub (F G : @Grid R) (n : ℕ) :
      total n (fun x y => F x y-G x y)=total n F-total n G := by
    simp [total,sum_sub_distrib]
  simp only [sub_mul,sub,total_shift_y _ _ _ px,total_shift_x _ _ _ py,mul_sub,mul_add,add]
  rw [total_restrict n (fun x y => P x y*H x y) (by simp [px]) (by simp [py]),
    total_restrict n (fun x y => P x y*V x y) (by simp [px]) (by simp [py])]
  ring

private abbrev Holes (s : ℕ) := Fin s × Fin s
private def dim (s b l : ℕ) := s*(b+l)+b
private abbrev Patch (d : ℕ) := Fin d × Fin d
private abbrev Face (s b l : ℕ) := Patch (dim s b l) ⊕ Holes s
private abbrev Edge (d : ℕ) := Bool × (Fin (d+1) × Fin (d+1))
private def startOf (b l i : ℕ) := i*(b+l)+b

private theorem hole_index {s b l x : ℕ} (hx : x < dim s b l) (h : b ≤ x%(b+l)) :
    x/(b+l)<s := by
  by_contra! hn
  have h₁ := Nat.mul_le_mul_left (b+l) hn
  have h₂ := Nat.mod_add_div x (b+l)
  unfold dim at hx
  rw [show (b+l)*s=s*(b+l) by ring] at h₁
  omega

private noncomputable def faceAt (s b l : ℕ) (x y : ℕ) : Option (Face s b l) := by
  classical
  exact if hi : x<dim s b l ∧ y<dim s b l then
    if hg : squareCell b l x y then some (.inl (⟨x,hi.1⟩,⟨y,hi.2⟩))
    else some (.inr (⟨x/(b+l),hole_index hi.1 (Nat.le_of_not_gt (fun h => hg (Or.inl h)))⟩,
      ⟨y/(b+l),hole_index hi.2 (Nat.le_of_not_gt (fun h => hg (Or.inr h)))⟩))
  else none

private theorem face_missing (s b l x y : ℕ) (h : dim s b l≤x ∨ dim s b l≤y) :
    faceAt s b l x y=none := by
  unfold faceAt
  rw [dite_eq_right (by omega)]

private theorem square_named {s b l x y : ℕ} (u : Patch (dim s b l)) :
    faceAt s b l x y=some (.inl u) ↔ x=u.1.val ∧ y=u.2.val ∧ squareCell b l x y := by
  classical
  unfold faceAt
  split
  · split
    · simp only [Option.some.injEq,Sum.inl.injEq,Prod.mk.injEq,Fin.ext_iff,true_and,and_true]
      rename_i hg
      constructor
      · intro e
        exact ⟨congrArg (fun v : Patch _ => v.1.val) e,congrArg (fun v : Patch _ => v.2.val) e,hg⟩
      · rintro ⟨e,f,_⟩
        exact Prod.ext (Fin.ext e) (Fin.ext f)
    · simp_all
  · simp only [reduceCtorEq,false_iff]
    rintro ⟨rfl,rfl,_⟩
    exact ‹¬(u.1.val < dim s b l ∧ u.2.val < dim s b l)› ⟨u.1.isLt,u.2.isLt⟩

private theorem hole_to_index {s b l x : ℕ} (hl : 0<l) (hx : x<dim s b l) (hf : b≤x%(b+l))
    (j : Fin s) (hj : x/(b+l)=j.val) :
    startOf b l j.val ≤ x ∧ x < startOf b l j.val+l := by
  unfold startOf
  have he := Nat.mod_add_div x (b+l)
  rw [hj,Nat.mul_comm] at he
  have ho := Nat.mod_lt x (show 0<b+l by omega)
  omega

private theorem hole_from_index {s b l x : ℕ} (hl : 0<l) (j : Fin s)
    (h : startOf b l j.val≤x ∧ x<startOf b l j.val+l) :
    x<dim s b l ∧ x/(b+l)=j.val ∧ b≤x%(b+l) := by
  let p := b+l
  have hp : 0<p := by dsimp [p]; omega
  have he : j.val*p+b ≤ x ∧ x < j.val*p+b+l := h
  have ht := Nat.mul_le_mul_right p (Nat.succ_le_of_lt j.isLt)
  rw [Nat.succ_mul] at ht
  let r := x-j.val*p
  have hx : x=p*j.val+r := by
    rw [Nat.mul_comm]
    dsimp only [r]
    omega
  have hr : r<p := by
    dsimp only [r]
    have he' : x<j.val*p+p := by dsimp only [p] at *; omega
    omega
  have hR := division (i:=j.val) hp hr
  change x < s*p+b ∧ x/p=j.val ∧ b ≤ x % p
  refine ⟨by dsimp only [p] at *; omega,?_⟩
  rw [hx,hR.1,hR.2]
  dsimp only [r]
  omega

private theorem hole_named {s b l x y : ℕ} (hl : 0<l) (q : Holes s) :
    faceAt s b l x y=some (.inr q) ↔
      (startOf b l q.1.val≤x ∧ x<startOf b l q.1.val+l) ∧
      (startOf b l q.2.val≤y ∧ y<startOf b l q.2.val+l) := by
  classical
  constructor
  · intro h
    unfold faceAt at h
    split at h
    · rename_i hi
      split at h
      · simp at h
      · rename_i hc
        have he : (⟨x/(b+l),_⟩,⟨y/(b+l),_⟩)=q := Sum.inr.inj (Option.some.inj h)
        have e : x/(b+l)=q.1.val ∧ y/(b+l)=q.2.val :=
          ⟨congrArg (fun q : Holes s => q.1.val) he,congrArg (fun q : Holes s => q.2.val) he⟩
        exact ⟨hole_to_index hl hi.1 (Nat.le_of_not_gt (fun h => hc (Or.inl h))) _ e.1,
          hole_to_index hl hi.2 (Nat.le_of_not_gt (fun h => hc (Or.inr h))) _ e.2⟩
    · simp at h
  · rintro ⟨hX,hY⟩
    obtain ⟨hi,hdivX,hbX⟩ := hole_from_index hl q.1 hX
    obtain ⟨hj,hdivY,hbY⟩ := hole_from_index hl q.2 hY
    have h : ¬squareCell b l x y := fun H => H.elim (Nat.not_lt_of_ge hbX) (Nat.not_lt_of_ge hbY)
    unfold faceAt
    rw [dite_eq_left (show x<dim s b l ∧ y<dim s b l from ⟨hi,hj⟩),dite_eq_right h]
    congr 1
    apply congrArg Sum.inr
    exact Prod.ext (Fin.ext hdivX) (Fin.ext hdivY)

private noncomputable def edgePlus {s b l : ℕ} (e : Edge (dim s b l)) : Option (Face s b l) :=
  if e.1 then if e.2.1.val=0 then none else faceAt s b l (e.2.1.val-1) e.2.2.val
  else faceAt s b l e.2.1.val e.2.2.val

private noncomputable def edgeMinus {s b l : ℕ} (e : Edge (dim s b l)) : Option (Face s b l) :=
  if e.1 then faceAt s b l e.2.1.val e.2.2.val
  else if e.2.2.val=0 then none else faceAt s b l e.2.1.val (e.2.2.val-1)

private noncomputable def locate {ι : Type} (P : Option ι) (i : ι) : ℤ := by
  classical
  exact if P=some i then 1 else 0

private noncomputable def joinValue {ι : Type} (P N : Option ι) (i : ι) : ℤ := locate P i-locate N i

private theorem join_sign {ι : Type} (P N : Option ι) (i : ι) :
    joinValue P N i=0 ∨ joinValue P N i=1 ∨ joinValue P N i = -1 := by
  classical
  unfold joinValue locate
  split_ifs <;> norm_num

private theorem join_end {ι : Type} {P N : Option ι} {i : ι} (hi : joinValue P N i≠0) :
    P=some i ∨ N=some i := by
  by_contra! no
  exact hi (by simp [joinValue,locate,no.1,no.2])

private theorem join_opposite {ι : Type} {P N : Option ι} {i j : ι}
    (he : i≠j) (hi : joinValue P N i≠0) (hj : joinValue P N j≠0) :
    joinValue P N i+joinValue P N j=0 := by
  classical
  rcases join_end hi with ip|in' <;> rcases join_end hj with jp|jn
  · exact (he (Option.some.inj (ip.symm.trans jp))).elim
  · simp [joinValue,locate,ip,jn,he,Ne.symm he]
  · simp [joinValue,locate,in',jp,he,Ne.symm he]
  · exact (he (Option.some.inj (in'.symm.trans jn))).elim

private def readEdge {d : ℕ} (H V : FieldGrid) (e : Edge d) : ℤ :=
  if e.1 then V e.2.1.val e.2.2.val else H e.2.1.val e.2.2.val

private theorem total_fin {R : Type} [AddCommMonoid R] (d : ℕ) (f : @Grid R) :
    (∑ x : Fin d,∑ y : Fin d,f x.val y.val)=total d f := by
  unfold total
  calc
    _ = ∑ x : Fin d,∑ y∈range d,f x.val y := sum_congr rfl (fun x _ => Fin.sum_univ_eq_sum_range (f x.val) d)
    _ = _ := Fin.sum_univ_eq_sum_range (fun x => ∑ y∈range d,f x y) d

private theorem face_total {s b l : ℕ} (F : Face s b l) (H V : FieldGrid) :
    (∑ e : Edge (dim s b l),joinValue (edgePlus (s:=s) (b:=b) (l:=l) e)
      (edgeMinus (s:=s) (b:=b) (l:=l) e) F * readEdge H V e) =
      total (dim s b l) (fun x y => locate (faceAt s b l x y) F * curl H V x y) := by
  classical
  let d := dim s b l
  let P (x y : ℕ) := locate (faceAt s b l x y) F
  have hP₁ (y : ℕ) : P d y=0 := by simp [P,locate,face_missing s b l d y (Or.inl le_rfl)]
  have hP₂ (x : ℕ) : P x d=0 := by simp [P,locate,face_missing s b l x d (Or.inr le_rfl)]
  have pos0 (x y : Fin (d+1)) :
      joinValue (edgePlus (s:=s) (b:=b) (l:=l) (false,(x,y)))
        (edgeMinus (s:=s) (b:=b) (l:=l) (false,(x,y))) F * readEdge H V (false,(x,y)) =
        (P x.val y.val-(if y.val=0 then 0 else P x.val (y.val-1)))*H x.val y.val := by
    simp only [edgePlus,edgeMinus,joinValue,readEdge,Prod.fst,Prod.snd,Bool.false_eq_true,if_false]
    by_cases ho : y.val=0
    · simp only [P,if_pos ho,locate,reduceCtorEq,if_false]
    · simp only [if_neg ho,P]
  have pos1 (x y : Fin (d+1)) :
      joinValue (edgePlus (s:=s) (b:=b) (l:=l) (true,(x,y)))
        (edgeMinus (s:=s) (b:=b) (l:=l) (true,(x,y))) F * readEdge H V (true,(x,y)) =
        ((if x.val=0 then 0 else P (x.val-1) y.val)-P x.val y.val)*V x.val y.val := by
    simp only [edgePlus,edgeMinus,joinValue,readEdge,Prod.fst,Prod.snd,if_pos rfl,if_true]
    by_cases ho : x.val=0
    · simp only [P,if_pos ho,locate,reduceCtorEq,if_false]
    · simp only [if_neg ho,P]
  have bools (f : Bool → ℤ) : (∑ b,f b)=f false+f true := by
    rw [show (univ : Finset Bool)={false,true} by decide +kernel,sum_insert (by decide),sum_singleton]
  rw [Fintype.sum_prod_type,bools]
  simp only [Fintype.sum_prod_type,pos0,pos1]
  rw [total_fin (d+1) (fun x y => (P x y-(if y=0 then 0 else P x (y-1)))*H x y),
    total_fin (d+1) (fun x y => ((if x=0 then 0 else P (x-1) y)-P x y)*V x y)]
  exact dual_amount d P H V hP₁ hP₂

private theorem face_square_amt {s b l : ℕ} (F : Patch (dim s b l)) (H V : FieldGrid)
    (h : squareCell b l F.1.val F.2.val) :
    total (dim s b l) (fun x y => locate (faceAt s b l x y) (.inl F) * curl H V x y) =
      curl H V F.1.val F.2.val := by
  classical
  unfold total
  apply (sum_eq_single F.1.val ?_ ?_).trans
  · have off (y : ℕ) (_ : y∈range (dim s b l)) (hn : y≠F.2.val) :
        locate (faceAt s b l F.1.val y) (.inl F) * curl H V F.1.val y = 0 := by
      have he : faceAt s b l F.1.val y ≠ some (.inl F) := fun t => hn ((square_named F).mp t).2.1
      simp [locate,he]
    rw [sum_eq_single F.2.val off (fun no => (no (mem_range.mpr F.2.isLt)).elim)]
    have he : faceAt s b l F.1.val F.2.val=some (.inl F) := (square_named F).mpr ⟨rfl,rfl,h⟩
    simp [locate,he]
  · intro x hx hn
    apply sum_eq_zero
    intro y hy
    have he : faceAt s b l x y ≠ some (.inl F) := fun t => hn ((square_named F).mp t).1
    simp [locate,he]
  · intro h
    exact (h (mem_range.mpr F.1.isLt)).elim

private theorem face_unused {s b l : ℕ} (F : Patch (dim s b l)) (H V : FieldGrid)
    (h : ¬squareCell b l F.1.val F.2.val) :
    total (dim s b l) (fun x y => locate (faceAt s b l x y) (.inl F) * curl H V x y) = 0 := by
  unfold total
  apply sum_eq_zero
  intro x hx
  apply sum_eq_zero
  intro y hy
  have he : faceAt s b l x y≠some (.inl F) := fun h' => by
    obtain ⟨hx,hy,h''⟩ := (square_named F).mp h'
    exact h (by simpa [hx,hy] using h'')
  simp [locate,he]

private theorem sum_window (F : ℕ → ℤ) (d start l : ℕ) (bound : start+l≤d) :
    (∑ i∈range d, (if start ≤ i ∧ i < start+l then F i else 0)) =
    ∑ i∈range l,F (start+i) := by
  classical
  have hS :
      (range d).filter (fun i => start ≤ i ∧ i < start+l) = (range l).image (fun i => start+i) := by
    ext x
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨_,hs,hl⟩
      exact ⟨x-start,by omega,by omega⟩
    · rintro ⟨i,hi,rfl⟩
      omega
  rw [←sum_filter,hS,sum_image (fun x hx y hy e => Nat.add_left_cancel e)]

private theorem face_hole_amt {s b l : ℕ} (hl : 0<l) (q : Holes s) (H V : FieldGrid) :
    total (dim s b l) (fun x y => locate (faceAt s b l x y) (.inr q) * curl H V x y) =
      boxFlux H V (startOf b l q.1.val) (startOf b l q.2.val) l l := by
  classical
  let x₀ := startOf b l q.1.val
  let y₀ := startOf b l q.2.val
  let d := dim s b l
  have idx (j : Fin s) : startOf b l j.val+l≤d := by
    have h := Nat.mul_le_mul_right (b+l) (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at h
    unfold d dim startOf
    omega
  let dx (x : ℕ) := x₀≤x ∧ x<x₀+l
  let dy (y : ℕ) := y₀≤y ∧ y<y₀+l
  have move (x y : ℕ) :
      locate (faceAt s b l x y) (.inr q) * curl H V x y =
        (if dx x then if dy y then curl H V x y else 0 else 0) := by
    have eq : faceAt s b l x y=some (.inr q) ↔ dx x ∧ dy y := hole_named hl q
    by_cases hx : dx x <;> by_cases hy : dy y <;> simp [locate,eq,hx,hy]
  rw [flux_sum]
  unfold total
  simp only [move]
  have inn (x : ℕ) :
      (∑ y∈range d, if dx x then (if dy y then curl H V x y else 0) else 0) =
        if dx x then ∑ j∈range l,curl H V x (y₀+j) else 0 := by
    by_cases hx : dx x
    · simp only [if_pos hx]
      exact sum_window _ d y₀ l (idx q.2)
    · simp [hx]
  rw [show (∑ x∈range d,∑ y∈range d,if dx x then (if dy y then curl H V x y else 0) else 0) =
      ∑ x∈range d,if dx x then ∑ j∈range l,curl H V x (y₀+j) else 0 from sum_congr rfl (fun x _ => inn x)]
  exact sum_window (fun x => ∑ j∈range l,curl H V x (y₀+j)) d x₀ l (idx q.1)

section Family

variable {m n : ℕ} (S B L : Fin m → ℕ)

private abbrev FaceTag := (t : Fin m) × Face (S t) (B t) (L t)
private abbrev EdgeTag := (t : Fin m) × Edge (dim (S t) (B t) (L t))
private abbrev Port := (t : Fin m) × Holes (S t)

private def holeTag (p : Port S) : FaceTag S B L := ⟨p.1,.inr p.2⟩

private theorem holeTag_inj : Function.Injective (holeTag S B L) := by
  rintro ⟨t,p⟩ ⟨u,q⟩ e
  have h : t=u := congrArg Sigma.fst e
  subst u
  have hh : (Sum.inr p : Face (S t) (B t) (L t))=Sum.inr q :=
    Sigma.mk.inj_iff.mp e |>.2 |> eq_of_heq
  rw [Sum.inr.inj hh]

private noncomputable def facePlus (e : EdgeTag S B L) : Option (FaceTag S B L) :=
  (edgePlus (s:=S e.1) (b:=B e.1) (l:=L e.1) e.2).map (Sigma.mk e.1)

private noncomputable def faceMinus (e : EdgeTag S B L) : Option (FaceTag S B L) :=
  (edgeMinus (s:=S e.1) (b:=B e.1) (l:=L e.1) e.2).map (Sigma.mk e.1)

private def labelOf (label : Port S → Option (Fin n)) (F : FaceTag S B L) : Option (Fin n) :=
  F.2.elim (fun _ => none) (fun q => label ⟨F.1,q⟩)

private def signOf (pos : Port S → Bool) (F : FaceTag S B L) : ℤ :=
  F.2.elim (fun _ => 1) (fun q => sign (pos ⟨F.1,q⟩))

private theorem label_tag (label : Port S → Option (Fin n)) (j : Fin n) (F : FaceTag S B L)
    (h : labelOf S B L label F=some j) :
    ∃ p : Port S, label p=some j ∧ holeTag S B L p=F := by
  obtain ⟨t,p⟩ := F
  rcases p with p|p
  · simp [labelOf] at h
  · exact ⟨⟨t,p⟩,h,rfl⟩

private noncomputable def assembly (label : Port S → Option (Fin n)) (pos : Port S → Bool)
    (flip : Fin m → Bool) (F : FaceTag S B L) (v : EdgeTag S B L ⊕ Fin n) : ℤ :=
  sign (flip F.1) * v.elim
    (fun e => joinValue (facePlus S B L e) (faceMinus S B L e) F)
    (fun j => if labelOf S B L label F=some j then -signOf S B L pos F else 0)

private theorem assembly_sign (label : Port S → Option (Fin n)) (pos : Port S → Bool)
    (flip : Fin m → Bool) (F : FaceTag S B L) (v : EdgeTag S B L ⊕ Fin n) :
    assembly S B L label pos flip F v=0 ∨ assembly S B L label pos flip F v=1 ∨
    assembly S B L label pos flip F v = -1 := by
  classical
  rcases v with v|j
  · rcases join_sign (facePlus S B L v) (faceMinus S B L v) F with h|h|h <;>
      rcases sign_cases (flip F.1) with e|e <;> simp [assembly,h,e]
  · by_cases h : labelOf S B L label F=some j
    · obtain ⟨p,hp,rfl⟩ := label_tag S B L label j F h
      rcases sign_cases (pos p) with he|he <;> rcases sign_cases (flip p.1) with e|e <;>
        simp [assembly,signOf,labelOf,holeTag,hp,e,he]
    · simp [assembly,h]

private theorem assembly_sparse (label : Port S → Option (Fin n)) (pos : Port S → Bool) (flip : Fin m → Bool)
    (h : ∀ j, ((Finset.univ : Finset (Port S)).filter (fun a => label a=some j)).card ≤ 2) :
    ∀ j, (incident (assembly S B L label pos flip) j).card ≤ 2 := by
  classical
  rintro (e|j)
  · let P := facePlus S B L e
    let N := faceMinus S B L e
    let X := incident (assembly S B L label pos flip) (.inl e)
    have sub : X.image Option.some ⊆ {P,N} := by
      intro y hy
      obtain ⟨F,hF,rfl⟩ := mem_image.mp hy
      have hF := inc_mem.mp hF
      have hn : joinValue P N F≠0 := by
        intro h'
        exact hF (by simp [assembly,show joinValue (facePlus S B L e) (faceMinus S B L e) F = 0 from h'])
      exact (mem_insert.mpr ((join_end hn).imp Eq.symm (fun e => mem_singleton.mpr e.symm)))
    have hb := card_le_card sub
    rw [card_image_of_injective _ (Option.some_injective _)] at hb
    exact hb.trans (card_insert_le _ _ |>.trans (by simp))
  · let T := (Finset.univ : Finset (Port S)).filter (fun a => label a=some j)
    have sub : incident (assembly S B L label pos flip) (.inr j) ⊆ T.image (holeTag S B L) := by
      intro F hF
      have hF := inc_mem.mp hF
      have H : labelOf S B L label F=some j := by
        by_contra hn
        exact hF (by simp [assembly,hn])
      obtain ⟨p,hp,he⟩ := label_tag S B L label j F H
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩,he⟩
    exact (card_le_card sub).trans (card_image_le.trans (h j))

private theorem tag_located {t : Fin m} {z : Option (Face (S t) (B t) (L t))} {F : FaceTag S B L}
    (h : z.map (Sigma.mk t)=some F) : F.1=t := by
  cases z with
  | none => cases h
  | some p => exact (congrArg Sigma.fst (Option.some.inj h)).symm

private theorem sign_adjust (p f : Bool) : sign f * (-sign p) = if p=f then -1 else 1 := by
  cases p <;> cases f <;> simp [sign]

private theorem assembly_oriented (label : Port S → Option (Fin n)) (pos : Port S → Bool) (flip : Fin m → Bool)
    (h : ∀ a b : Port S, a≠b → ∀ j, label a=some j → label b=some j →
      ((pos a=flip a.1) ↔ pos b≠flip b.1)) :
    ∀ j, ∀ i k : FaceTag S B L, i≠k →
      assembly S B L label pos flip i j≠0 → assembly S B L label pos flip k j≠0 →
      assembly S B L label pos flip i j+assembly S B L label pos flip k j=0 := by
  classical
  rintro (e|j) i k hne hi hk
  · let P := facePlus S B L e
    let N := faceMinus S B L e
    have non {i : FaceTag S B L} (hi : assembly S B L label pos flip i (.inl e)≠0) :
        joinValue P N i≠0 := fun h => hi (by simpa [assembly,P,N] using congrArg (sign (flip i.1) * ·) h)
    have loc {i : FaceTag S B L} (h : joinValue P N i≠0) : i.1=e.1 :=
      (join_end h).elim (tag_located S B L) (tag_located S B L)
    have he : i.1=k.1 := (loc (non hi)).trans (loc (non hk)).symm
    simp only [assembly,Sum.elim_inl,he,←mul_add]
    rw [join_opposite hne (non hi) (non hk),mul_zero]
  · have known {F : FaceTag S B L} (hf : assembly S B L label pos flip F (.inr j)≠0) :
        labelOf S B L label F=some j := by
      by_contra hn
      exact hf (by simp [assembly,hn])
    obtain ⟨p,hp,rfl⟩ := label_tag S B L label j i (known hi)
    obtain ⟨q,hq,rfl⟩ := label_tag S B L label j k (known hk)
    have he := h p q (fun e => hne (congrArg (holeTag S B L) e)) j hp hq
    simp only [assembly,Sum.elim_inr,labelOf,holeTag,signOf,hp,hq,if_true,sign_adjust]
    by_cases he' : pos p=flip p.1
    · simp [he',he.mp he']
    · have he'' : pos q=flip q.1 := by by_contra h; exact he' (he.mpr h)
      simp [he',he'']

private theorem place_same {t : Fin m} (F : Face (S t) (B t) (L t)) (P : Option (Face (S t) (B t) (L t))) :
    locate (P.map (Sigma.mk t)) (⟨t,F⟩ : FaceTag S B L) = locate P F := by
  classical
  cases P with
  | none => simp [locate]
  | some p =>
    have h : (⟨t,p⟩ : FaceTag S B L)=⟨t,F⟩ ↔ p=F := by simp
    simp [locate,h]

private theorem place_other {t u : Fin m} (h : t≠u) (F : Face (S t) (B t) (L t))
    (P : Option (Face (S u) (B u) (L u))) :
    locate (P.map (Sigma.mk u)) (⟨t,F⟩ : FaceTag S B L)=0 := by
  classical
  cases P with
  | none => simp [locate]
  | some p =>
    have e : (⟨u,p⟩ : FaceTag S B L)≠⟨t,F⟩ := fun e => h (congrArg Sigma.fst e).symm
    simp [locate,e]

private noncomputable def localCoef {t : Fin m} (F : Face (S t) (B t) (L t))
    (e : Edge (dim (S t) (B t) (L t))) : ℤ :=
  joinValue (edgePlus (s:=S t) (b:=B t) (l:=L t) e) (edgeMinus (s:=S t) (b:=B t) (l:=L t) e) F

private theorem row_assembly (label : Port S → Option (Fin n)) (pos : Port S → Bool)
    (flip : Fin m → Bool) (x : EdgeTag S B L ⊕ Fin n → ℚ)
    (t : Fin m) (F : Face (S t) (B t) (L t)) :
    (∑ j, (assembly S B L label pos flip ⟨t,F⟩ j:ℚ)*x j)=
      (sign (flip t):ℚ)*((∑ e, (localCoef S B L F e:ℚ)*x (.inl ⟨t,e⟩)) -
        ((signOf S B L pos ⟨t,F⟩:ℚ)*(labelOf S B L label ⟨t,F⟩).elim 0 (fun j => x (.inr j)))) := by
  classical
  have edge :
      (∑ e : EdgeTag S B L,(joinValue (facePlus S B L e) (faceMinus S B L e) ⟨t,F⟩:ℚ)*x (.inl e))=
      ∑ e,(localCoef S B L F e:ℚ)*x (.inl ⟨t,e⟩) := by
    rw [Fintype.sum_sigma]
    have e := sum_eq_single t (s:=univ) (f:=fun u : Fin m =>
      ∑ e : Edge (dim (S u) (B u) (L u)),
        (joinValue (facePlus S B L ⟨u,e⟩) (faceMinus S B L ⟨u,e⟩) ⟨t,F⟩:ℚ)*x (.inl ⟨u,e⟩))
      (fun u _ hu => by
        apply sum_eq_zero
        intro e he
        simp [facePlus,faceMinus,joinValue,place_other S B L hu.symm])
      (fun h => (h (mem_univ _)).elim)
    rw [e]
    apply sum_congr rfl
    intro e _
    simp [facePlus,faceMinus,localCoef,joinValue,place_same S B L]
  have word :
      (∑ j : Fin n, ((if labelOf S B L label ⟨t,F⟩=some j then -signOf S B L pos ⟨t,F⟩ else 0 : ℤ):ℚ)*x (.inr j)) =
      -(signOf S B L pos ⟨t,F⟩:ℚ)*(labelOf S B L label ⟨t,F⟩).elim 0 (fun j => x (.inr j)) := by
    cases e : labelOf S B L label ⟨t,F⟩ with
    | none => simp
    | some i => simp
  rw [Fintype.sum_sum_type]
  simp only [assembly,Sum.elim_inl,Sum.elim_inr,Int.cast_mul,mul_assoc,←mul_sum,edge,word]
  ring

private noncomputable def faceExpr {t : Fin m} (F : Face (S t) (B t) (L t)) (H V : FieldGrid) : ℤ := by
  classical
  exact F.elim (fun q => if squareCell (B t) (L t) q.1.val q.2.val then curl H V q.1.val q.2.val else 0)
    (fun q => boxFlux H V (startOf (B t) (L t) q.1.val) (startOf (B t) (L t) q.2.val) (L t) (L t))

private theorem face_amount {t : Fin m} (hL : 0<L t) (F : Face (S t) (B t) (L t)) (H V : FieldGrid) :
    (∑ e,localCoef S B L F e*readEdge H V e) = faceExpr S B L F H V := by
  classical
  unfold localCoef
  rw [face_total]
  rcases F with q|q
  · by_cases h : squareCell (B t) (L t) q.1.val q.2.val
    · simpa [faceExpr,h] using face_square_amt q H V h
    · simpa [faceExpr,h] using face_unused q H V h
  · exact face_hole_amt hL q H V

private theorem all_zero {t : Fin m} (hL : 0<L t) (F : Face (S t) (B t) (L t)) :
    (∑ e,localCoef S B L F e)=0 := by
  have h := face_amount S B L hL F (fun _ _ => 1) (fun _ _ => 1)
  rcases F with q|q <;>
    simp [readEdge,faceExpr,curl,boxFlux,runSum] at h <;> exact h

private theorem row_ne_zero (f : Bool) : (sign f:ℚ)≠0 := by
  cases f <;> simp [sign]

private theorem system_row (label : Port S → Option (Fin n)) (pos : Port S → Bool)
    (flip : Fin m → Bool) (x : EdgeTag S B L ⊕ Fin n → ℚ) :
    Equations (assembly S B L label pos flip) (fun _ => 0) x ↔
      ∀ t (F : Face (S t) (B t) (L t)),
      (∑ e, (localCoef S B L F e:ℚ)*x (.inl ⟨t,e⟩)) =
        (signOf S B L pos ⟨t,F⟩:ℚ)*(labelOf S B L label ⟨t,F⟩).elim 0 (fun j => x (.inr j)) := by
  have eq (t : Fin m) (F : Face (S t) (B t) (L t)) :
      (∑ j,(assembly S B L label pos flip ⟨t,F⟩ j:ℚ)*x j) = 0 ↔
      (∑ e, (localCoef S B L F e:ℚ)*x (.inl ⟨t,e⟩)) =
        (signOf S B L pos ⟨t,F⟩:ℚ)*(labelOf S B L label ⟨t,F⟩).elim 0 (fun j => x (.inr j)) := by
    rw [row_assembly,mul_eq_zero,or_iff_right (row_ne_zero _),sub_eq_zero]
  exact ⟨fun h t F => (eq t F).mp (h ⟨t,F⟩),fun h ⟨t,F⟩ => (eq t F).mpr (h t F)⟩

private abbrev Word := ℕ → Bool
private def edgeBase {t : Fin m} (w : Word) (e : Edge (dim (S t) (B t) (L t))) : Option ℤ :=
  if e.1 then baseV (dim (S t) (B t) (L t)) w e.2.1.val e.2.2.val
  else baseH (dim (S t) (B t) (L t)) w e.2.1.val e.2.2.val

private def codeOne (u : ℤ) : ℤ := if 0<u then 1 else 0

private theorem code_eq (u : ℤ) (h : u=1 ∨ u = -1) : 2*codeOne u-1=u := by
  rcases h with rfl|rfl <;> norm_num [codeOne]

private def EdgeBounds (w : Fin m → Word) (x : EdgeTag S B L ⊕ Fin n → ℚ) :=
  ∀ (e : EdgeTag S B L),
    (0:ℚ)≤x (.inl e) ∧ x (.inl e)≤1 ∧
      ∀ u, edgeBase S B L (w e.1) e.2=some u → x (.inl e)=codeOne u

private theorem base_edge_sign {t : Fin m} (w : Word)
    (e : Edge (dim (S t) (B t) (L t))) {u : ℤ} (h : edgeBase S B L w e=some u) :
    u=1 ∨ u = -1 := by
  obtain ⟨d,e⟩ := e
  cases d
  · exact ground_sign (Or.inl h)
  · exact ground_sign (Or.inr h)

private theorem bound_system (w : Fin m → Word) (x : EdgeTag S B L ⊕ Fin n → ℚ) (h : EdgeBounds S B L w x) :
    ∃ l u : EdgeTag S B L ⊕ Fin n → ℤ, Bounded l u x ∧
      ∀ y, Bounded l u y → EdgeBounds S B L w y := by
  let lo (j : EdgeTag S B L ⊕ Fin n) := match j with
    | .inl e => (edgeBase S B L (w e.1) e.2).elim 0 codeOne
    | .inr j => ⌊x (.inr j)⌋
  let up (j : EdgeTag S B L ⊕ Fin n) := match j with
    | .inl e => (edgeBase S B L (w e.1) e.2).elim 1 codeOne
    | .inr j => ⌊x (.inr j)⌋+1
  refine ⟨lo,up,?_,?_⟩
  · rintro (e|j)
    · have he := h e
      cases h' : edgeBase S B L (w e.1) e.2 with
      | none => simpa [lo,up,h'] using ⟨he.1,he.2.1⟩
      | some u => simp [lo,up,h',he.2.2 _ h']
    · exact ⟨Int.floor_le _,by simp only [up,Int.cast_add,Int.cast_one]; exact (Int.lt_floor_add_one _).le⟩
  · intro y hy e
    have h' := hy (.inl e)
    cases eq : edgeBase S B L (w e.1) e.2 with
    | none =>
      have hb : (0:ℚ)≤y (.inl e) ∧ y (.inl e)≤1 := by simpa [lo,up,eq] using h'
      exact ⟨hb.1,hb.2,by simp [eq]⟩
    | some u =>
      have e' : y (.inl e)=(codeOne u:ℚ) := by
        apply le_antisymm
        · simpa [up,eq] using h'.2
        · simpa [lo,eq] using h'.1
      have hu : u=1 ∨ u = -1 := base_edge_sign S B L _ _ eq
      have hc : (0:ℚ)≤(codeOne u:ℚ) ∧ (codeOne u:ℚ)≤1 := by
        rcases hu with rfl|rfl <;> norm_num [codeOne]
      exact ⟨e'.symm ▸ hc.1,e'.symm ▸ hc.2,fun u' h => by cases h; exact e'⟩

private def endLabel (label : Port S → Option (Fin n)) (pos : Port S → Bool)
    (x : Fin n → ℤ) (p : Port S) : ℤ :=
  (label p).elim 0 (fun j => if pos p then x j else -(x j))

private theorem end_sign (label : Port S → Option (Fin n)) (pos : Port S → Bool)
    (x : Fin n → ℤ) (p : Port S) :
    endLabel S label pos x p=sign (pos p)*(label p).elim 0 x := by
  cases h : label p <;> cases h' : pos p <;> simp [endLabel,sign,h,h']

private def Model (s b l k : ℕ) (w : Word) (g : Holes s → ℤ) (f : ColorGrid) :=
  (f 0 0).val=0 ∧ legalGrid (dim s b l) b l k f ∧ RimFine (dim s b l) k w f ∧
    ∀ q, boxFlux (horizontal f) (vertical f) (k*startOf b l q.1.val) (k*startOf b l q.2.val)
      (k*l) (k*l)=6*g q

set_option maxHeartbeats 900000 in
private theorem get_system (w : Fin m → Word) (label : Port S → Option (Fin n)) (pos : Port S → Bool)
    (flip : Fin m → Bool) (hB : ∀ t, 0<B t) (hL : ∀ t, 2≤L t) {k : ℕ} (hk : 0<k)
    (x : Fin n → ℤ) (f : Fin m → ColorGrid)
    (hf : ∀ t, Model (S t) (B t) (L t) k (w t) (fun q => endLabel S label pos x ⟨t,q⟩) (f t)) :
    ∃ y, EdgeBounds S B L w y ∧ Equations (assembly S B L label pos flip) (fun _ => 0) y := by
  classical
  let H t := coarseH k (f t)
  let V t := coarseV k (f t)
  let y : EdgeTag S B L ⊕ Fin n → ℚ := Sum.elim
    (fun e => ((readEdge (H e.1) (V e.1) e.2:ℚ)+k)/(2*k))
    (fun j => 3*(x j:ℚ)/k)
  have kp : (0:ℚ)<k := by exact_mod_cast hk
  have hBounds (e : EdgeTag S B L) : |readEdge (H e.1) (V e.1) e.2|≤(k:ℤ) := by
    obtain ⟨t,dir,i,j⟩ := e
    cases dir
    · change |runSum (fun x => horizontal (f t) x (k*j.val)) (k*i.val) k| ≤ (k:ℤ)
      exact run_bound _ _ _ (fun _ _ => (jump_unit _ _).le)
    · change |runSum (vertical (f t) (k*i.val)) (k*j.val) k| ≤ (k:ℤ)
      exact run_bound _ _ _ (fun _ _ => (jump_unit _ _).le)
  have base (e : EdgeTag S B L) (u : ℤ) (he : edgeBase S B L (w e.1) e.2=some u) :
      readEdge (H e.1) (V e.1) e.2=(k:ℤ)*u := by
    obtain ⟨t,dir,ij⟩ := e
    have hr := source_rim (hB t) (by have := hL t; omega) hk (f t) (w t) (hf t).2.1 (hf t).2.2.1
    cases dir
    · exact hr.1 _ _ _ he
    · exact hr.2 _ _ _ he
  refine ⟨y,fun e => ?_,(system_row S B L label pos flip y).mpr ?_⟩
  · obtain ⟨hl,hr⟩ := abs_le.mp (hBounds e)
    have hL : -(k:ℚ)≤(readEdge (H e.1) (V e.1) e.2:ℚ) := by exact_mod_cast hl
    have hR : (readEdge (H e.1) (V e.1) e.2:ℚ)≤(k:ℚ) := by exact_mod_cast hr
    have hK : (0:ℚ)<2*k := by positivity
    refine ⟨div_nonneg (by linarith) hK.le,(div_le_iff₀ hK).mpr (by linarith),fun u he => ?_⟩
    change ((readEdge (H e.1) (V e.1) e.2:ℚ)+k)/(2*k)=_
    rw [base e u he]
    push_cast
    rcases base_edge_sign S B L _ _ he with rfl|rfl <;> norm_num [codeOne] <;> field_simp <;> norm_num
  · intro t F
    have hl : 0<L t := by have := hL t; omega
    have hNull : (∑ e,(localCoef S B L F e:ℚ))=0 := by exact_mod_cast all_zero S B L hl F
    have hSum :
        (∑ e,(localCoef S B L F e:ℚ)*y (.inl ⟨t,e⟩)) =
        (faceExpr S B L F (H t) (V t):ℚ)/(2*k) := by
      dsimp only [y,Sum.elim_inl]
      simp only [←mul_div_assoc,←sum_div,mul_add,sum_add_distrib,←sum_mul,hNull,zero_mul,add_zero]
      exact congrArg (·/(2*(k:ℚ))) (by exact_mod_cast face_amount S B L hl F (H t) (V t))
    rw [hSum]
    rcases F with q|q
    · have eq : faceExpr S B L (.inl q) (H t) (V t) = 0 := by
        by_cases hq : squareCell (B t) (L t) q.1.val q.2.val
        · simpa [faceExpr,hq] using coarse_cell_zero hl hk q.1.isLt q.2.isLt hq (hf t).2.1
        · simp [faceExpr,hq]
      simp [eq,labelOf]
    · have eq : faceExpr S B L (.inr q) (H t) (V t) = 6*endLabel S label pos x ⟨t,q⟩ := by
        have flux := coarse_flux (horizontal (f t)) (vertical (f t)) k
          (startOf (B t) (L t) q.1.val) (startOf (B t) (L t) q.2.val) (L t) (L t)
        exact flux.trans ((hf t).2.2.2 q)
      rw [eq,end_sign]
      cases h : label ⟨t,q⟩ with
      | none => simp [labelOf,h]
      | some j => simp [labelOf,signOf,h,y]; field_simp <;> ring

private theorem lift_system (w : Fin m → Word) (label : Port S → Option (Fin n)) (pos : Port S → Bool)
    (flip : Fin m → Bool) (hB : ∀ t, 0<B t) (hL : ∀ t, 2≤L t)
    (c : ℕ) (hc : c=1 ∨ c=2)
    (x : EdgeTag S B L ⊕ Fin n → ℚ) (hX : EdgeBounds S B L w x)
    (sys : Equations (assembly S B L label pos flip) (fun _ => 0) x)
    (integ : ∀ j, ∃ z : ℤ, (z:ℚ)=(c:ℚ)*x j) :
    ∃ (val : Fin n → ℤ) (f : Fin m → ColorGrid),
      ∀ t, Model (S t) (B t) (L t) (3*c) (w t) (fun q => endLabel S label pos val ⟨t,q⟩) (f t) := by
  classical
  let k:=3*c
  have hc₀ : 0<c := by omega
  have hk : 0<k := by dsimp [k]; omega
  let z (j : EdgeTag S B L ⊕ Fin n) : ℤ := (integ j).choose
  have zq (j : EdgeTag S B L ⊕ Fin n) : (z j:ℚ)=(c:ℚ)*x j := (integ j).choose_spec
  let val (j : Fin n) := z (.inr j)
  let field (tag : Fin m) (dir : Bool) (i j : ℕ) : ℤ :=
    if hi : i < dim (S tag) (B tag) (L tag)+1 ∧ j < dim (S tag) (B tag) (L tag)+1
    then 6*z (.inl ⟨tag,(dir,(⟨i,hi.1⟩,⟨j,hi.2⟩))⟩)-(k:ℤ)
    else -(k:ℤ)
  let H (t : Fin m) := field t false
  let V (t : Fin m) := field t true
  have number (t : Fin m) (a : Edge (dim (S t) (B t) (L t))) :
      readEdge (H t) (V t) a=6*z (.inl ⟨t,a⟩)-(k:ℤ) := by
    obtain ⟨d,i,j⟩ := a
    have hi : i.val < dim (S t) (B t) (L t)+1 ∧ j.val < dim (S t) (B t) (L t)+1 :=
      ⟨i.isLt,j.isLt⟩
    have he (d : Bool) : field t d i.val j.val=6*z (.inl ⟨t,(d,(i,j))⟩)-(k:ℤ) := by
      dsimp only [field]
      rw [dite_eq_left hi]
    cases d
    · exact he false
    · exact he true
  have coords (t : Fin m) (dir : Bool) : WireBound k (field t dir) := by
    intro i j
    unfold field
    split
    · rename_i hf
      let a : EdgeTag S B L := ⟨t,(dir,(⟨i,hf.1⟩,⟨j,hf.2⟩))⟩
      have h₀ : 0 ≤ z (.inl a) := by
        have h : (0:ℚ)≤(z (.inl a):ℚ) := by rw [zq]; exact mul_nonneg (by positivity) (hX a).1
        exact_mod_cast h
      have h₁ : z (.inl a) ≤ (c:ℤ) := by
        have h : (z (.inl a):ℚ)≤(c:ℚ) := by
          rw [zq]
          exact (mul_le_mul_of_nonneg_left (hX a).2.1 (Nat.cast_nonneg c)).trans_eq (mul_one _)
        exact_mod_cast h
      change |6*z (.inl a)-(k:ℤ)|≤k ∧ (6*z (.inl a)-(k:ℤ))%2=(k:ℤ)%2 ∧ 3 ∣ 6*z (.inl a)-(k:ℤ)
      have hK : (k:ℤ)=3*(c:ℤ) := by simp [k]
      rw [hK]
      refine ⟨abs_le.mpr ⟨by omega,by omega⟩,by omega,⟨2*z (.inl a)-(c:ℤ),by ring⟩⟩
    · have hK : (k:ℤ)=3*(c:ℤ) := by simp [k]
      rw [hK]
      refine ⟨by rw [abs_neg,abs_of_nonneg (by positivity)],by omega,⟨-(c:ℤ),by ring⟩⟩
  have faceEq (t : Fin m) (F : Face (S t) (B t) (L t)) :
      faceExpr S B L F (H t) (V t) =
        6* (signOf S B L pos ⟨t,F⟩*((labelOf S B L label ⟨t,F⟩).elim 0 val)) := by
    have hl : 0<L t := by have := hL t; omega
    have row := (system_row S B L label pos flip x).mp sys t F
    have small : (∑ e,localCoef S B L F e)=0 := all_zero S B L hl F
    have gain := face_amount S B L hl F (H t) (V t)
    simp only [number,mul_sub,sum_sub_distrib,←sum_mul,small,zero_mul,sub_zero] at gain
    have rat : (faceExpr S B L F (H t) (V t):ℚ)=
        6*((signOf S B L pos ⟨t,F⟩:ℚ)*((c:ℚ)*(labelOf S B L label ⟨t,F⟩).elim 0 (fun j => x (.inr j)))) := by
      rw [←gain]
      push_cast
      simp only [zq]
      have e :
          (∑ e, (localCoef S B L F e:ℚ)*(6*((c:ℚ)*x (.inl ⟨t,e⟩)))) =
            6*(c:ℚ)*(∑ e,(localCoef S B L F e:ℚ)*x (.inl ⟨t,e⟩)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro e _
        ring
      rw [e,row]
      ring
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [rat]
    have eq : (((labelOf S B L label ⟨t,F⟩).elim 0 val : ℤ):ℚ)=
        (c:ℚ)*(labelOf S B L label ⟨t,F⟩).elim 0 (fun j => x (.inr j)) := by
      cases e : labelOf S B L label ⟨t,F⟩ <;> simp [val,zq,e]
    rw [eq]
  let f (t : Fin m) : ColorGrid := patchGrid k (H t) (V t)
  refine ⟨val,f,fun t => ?_⟩
  have hl : 0<L t := by have := hL t; omega
  let d := dim (S t) (B t) (L t)
  have cl (i : ℕ) (hi : i<d) (j : ℕ) (hj : j<d) (h : squareCell (B t) (L t) i j) :
      curl (H t) (V t) i j=0 := by
    have he := faceEq t (.inl (⟨i,hi⟩,⟨j,hj⟩))
    simpa [faceExpr,labelOf,h] using he
  have hp : legalGrid d (B t) (L t) k (f t) :=
    patch_grid_legal (hB t) (hL t) hk (H t) (V t) (coords t false) (coords t true) cl
  have fine (e : Edge (dim (S t) (B t) (L t))) (u : ℤ) (h : edgeBase S B L (w t) e=some u) :
      readEdge (H t) (V t) e=(k:ℤ)*u := by
    have hz : z (.inl ⟨t,e⟩) = (c:ℤ)*codeOne u := by
      apply Int.cast_injective (α:=ℚ)
      rw [zq,(hX ⟨t,e⟩).2.2 u h]
      push_cast
      rfl
    rw [number,hz]
    calc
      _ = (k:ℤ)*(2*codeOne u-1) := by simp [k]; ring
      _ = _ := by rw [code_eq u (base_edge_sign S B L _ _ h)]
  have hj (i j : ℕ) (u : ℤ) (he : baseH d (w t) i j=some u) :
      H t i j=(k:ℤ)*u := by
    have data : i<d ∧ (j=0 ∨ j=d) := by
      unfold baseH at he
      split_ifs at he <;> simp_all
    let a : Edge d := (false,(⟨i,by omega⟩,⟨j,by rcases data.2 with h|h <;> omega⟩))
    exact fine a u he
  have hi (i j : ℕ) (u : ℤ) (he : baseV d (w t) i j=some u) :
      V t i j=(k:ℤ)*u := by
    have data : j<d ∧ (i=0 ∨ i=d) := by
      unfold baseV at he
      split_ifs at he <;> simp_all
    let a : Edge d := (true,(⟨i,by rcases data.2 with h|h <;> omega⟩,⟨j,by omega⟩))
    exact fine a u he
  have bd : band (B t) (L t) k (k*d) := by
    rw [band_macro hk]
    dsimp only [d,dim]
    rw [Nat.mul_add_mod',Nat.mod_eq_of_lt (by omega : B t < B t+L t)]
  refine ⟨by simp [f,patchGrid,digit],hp,restore_rim hk _ _ (coords t false) (coords t true) _ hj hi bd hp,fun q => ?_⟩
  have he := coarse_flux (horizontal (f t)) (vertical (f t)) k
    (startOf (B t) (L t) q.1.val) (startOf (B t) (L t) q.2.val) (L t) (L t)
  change boxFlux (coarseH k (f t)) (coarseV k (f t)) _ _ _ _ = _ at he
  have hg := patch_gain k (H t) (V t) hk (coords t false) (coords t true)
  rw [he.symm,hg.1,hg.2]
  dsimp only
  rw [end_sign]
  simpa only [faceExpr,Sum.elim_inr,labelOf,signOf] using faceEq t (.inr q)

private def FitsModel (w : Fin m → Word) (label : Port S → Option (Fin n)) (pos : Port S → Bool) (k : ℕ) :=
  ∃ (val : Fin n → ℤ), ∀ t, ∃ f : ColorGrid,
    Model (S t) (B t) (L t) k (w t) (fun q => endLabel S label pos val ⟨t,q⟩) f

private def Oriented (label : Port S → Option (Fin n)) (pos : Port S → Bool) :=
  ∃ flip : Fin m → Bool, ∀ a b : Port S, a≠b → ∀ j,
    label a=some j → label b=some j → ((pos a=flip a.1) ↔ pos b≠flip b.1)

private theorem family_scales (w : Fin m → Word) (label : Port S → Option (Fin n)) (pos : Port S → Bool)
    (hB : ∀ t, 0<B t) (hL : ∀ t, 2≤L t)
    (sparse : ∀ j, ((univ : Finset (Port S)).filter (fun p => label p=some j)).card ≤ 2) :
    ((∃ k, 0<k ∧ FitsModel S B L w label pos k) ↔ FitsModel S B L w label pos 6) ∧
      (Oriented S label pos → ((∃ k, 0<k ∧ FitsModel S B L w label pos k) ↔ FitsModel S B L w label pos 3)) := by
  classical
  have run (flip : Fin m → Bool) (c : ℕ) (hc : c=1 ∨ c=2)
      (derive : ∀ x : EdgeTag S B L ⊕ Fin n → ℚ,
        (∀ j, ∃ z : ℤ, (z:ℚ)=2*x j) ∧
        ((∀ j i k, i≠k → assembly S B L label pos flip i j≠0 →
          assembly S B L label pos flip k j≠0 → assembly S B L label pos flip i j+assembly S B L label pos flip k j=0) →
          ∀ j, ∃ z : ℤ, (z:ℚ)=x j) → ∀ j, ∃ z : ℤ, (z:ℚ)=(c:ℚ)*x j)
      (h : ∃ k, 0<k ∧ FitsModel S B L w label pos k) : FitsModel S B L w label pos (3*c) := by
    obtain ⟨k,hk,v,hf⟩ := h
    obtain ⟨x,xb,sys⟩ := get_system S B L w label pos flip hB hL hk v (fun t => (hf t).choose)
      (fun t => (hf t).choose_spec)
    obtain ⟨lo,hi,xCond,preserve⟩ := bound_system S B L w x xb
    obtain ⟨y,hy,ySys,round⟩ := sparse_rounding (assembly S B L label pos flip) (fun _ => 0) lo hi
      (assembly_sign S B L label pos flip) (assembly_sparse S B L label pos flip sparse) ⟨x,xCond,sys⟩
    obtain ⟨v,f,hv⟩ := lift_system S B L w label pos flip hB hL c hc y (preserve y hy) ySys (derive y round)
    exact ⟨v,fun t => ⟨f t,hv t⟩⟩
  refine ⟨⟨run (fun _ => true) 2 (Or.inr rfl) (fun _ h => h.1),fun h => ⟨6,by decide,h⟩⟩,?_⟩
  rintro ⟨flip,hf⟩
  refine ⟨run flip 1 (Or.inl rfl) ?_,fun h => ⟨3,by decide,h⟩⟩
  intro x h
  simpa using h.2 (assembly_oriented S B L label pos flip hf)

end Family

private def PublicAtt (s b l : ℕ) (word : ℕ → Bool) (k : ℕ) (w : (Fin s × Fin s) → ℤ) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let F := Fin s × Fin s
  let C := Nat → Nat → Fin 3
  let d := s*(b+l)+b
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let sign := fun i => if word i then (1 : Int) else -1
  let B := k*b
  let L := k*l
  let p := B+L
  let D := k*d
  let mesh := fun (x y : Nat) => x % p ≤ B ∨ y % p ≤ B
  ∃ f : C, (f 0 0).val = 0 ∧
    (∀ x ≤ D, ∀ y ≤ D, mesh x y →
      (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < D → mesh x (y+1) → f x y ≠ f x (y+1))) ∧
    (∀ i < D,
      step (f i 0) (f (i+1) 0) = sign (i/k) ∧
      step (f D i) (f D (i+1)) = sign (d+i/k) ∧
      step (f (D-i) D) (f (D-(i+1)) D) = sign (2*d+i/k) ∧
      step (f 0 (D-i)) (f 0 (D-(i+1))) = sign (3*d+i/k)) ∧
    ∀ q : F,
      let x := q.1.val*p+B
      let y := q.2.val*p+B
      (∑ i ∈ Finset.range L,
        (step (f (x+i) y) (f (x+i+1) y) + step (f (x+L) (y+i)) (f (x+L) (y+i+1)) -
        step (f (x+i) (y+L)) (f (x+i+1) (y+L)) - step (f x (y+i)) (f x (y+i+1)))) = 6*w q

private theorem jump_public (a b : Color) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     if (a.val+1)%3=b.val then (1:ℤ) else -1) = jump a b := by
  by_cases h : (a.val+1)%3=b.val <;> simp [jump,h]

private theorem word_public (w : ℕ → Bool) (i : ℕ) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     if w i then (1:ℤ) else -1) = wordstep w i := by
  cases h : w i <;> simp [wordstep,sign,h]

private theorem attainable_model (s b l k : ℕ) (w : ℕ → Bool) (z : Holes s → ℤ) :
    PublicAtt s b l w k z ↔ ∃ f, Model s b l k w z f := by
  unfold PublicAtt Model
  simp only [dim,legalGrid,meshAt,band,RimFine,jump_public,word_public,Nat.mul_add k b l]
  apply exists_congr
  intro f
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro q
  have x : q.1.val*(k*b+k*l)+k*b=k*startOf b l q.1.val := by unfold startOf; ring
  have y : q.2.val*(k*b+k*l)+k*b=k*startOf b l q.2.val := by unfold startOf; ring
  simp only [x,y]
  unfold boxFlux horizontal vertical runSum
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib]
  ring

private theorem end_public {m n : ℕ} (S : Fin m → ℕ)
    (label : Port S → Option (Fin n)) (pos : Port S → Bool) (x : Fin n → ℤ) (p : Port S) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     (label p).elim 0 (fun j => if pos p then x j else -x j)) = endLabel S label pos x p := by
  cases h : label p <;> cases h' : pos p <;> simp [endLabel,h,h']

end PEqualNP.Outside.L_lib_2257_aux

theorem PEqualNP.Outside.L_lib_2257 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let attainable := fun (s b l : Nat) (word : Nat → Bool) (k : Nat) (w : (Fin s × Fin s) → Int) =>
  let F := Fin s × Fin s
  let C := Nat → Nat → Fin 3
  let d := s*(b+l)+b
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let sign := fun i => if word i then (1 : Int) else -1
  let B := k*b
  let L := k*l
  let p := B+L
  let D := k*d
  let mesh := fun (x y : Nat) => x % p ≤ B ∨ y % p ≤ B
  ∃ f : C, (f 0 0).val = 0 ∧
    (∀ x ≤ D, ∀ y ≤ D, mesh x y →
      (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < D → mesh x (y+1) → f x y ≠ f x (y+1))) ∧
    (∀ i < D,
      step (f i 0) (f (i+1) 0) = sign (i/k) ∧
      step (f D i) (f D (i+1)) = sign (d+i/k) ∧
      step (f (D-i) D) (f (D-(i+1)) D) = sign (2*d+i/k) ∧
      step (f 0 (D-i)) (f 0 (D-(i+1))) = sign (3*d+i/k)) ∧
    ∀ q : F,
      let x := q.1.val*p+B
      let y := q.2.val*p+B
      (∑ i ∈ Finset.range L,
        (step (f (x+i) y) (f (x+i+1) y) + step (f (x+L) (y+i)) (f (x+L) (y+i+1)) -
        step (f (x+i) (y+L)) (f (x+i+1) (y+L)) - step (f x (y+i)) (f x (y+i+1)))) = 6*w q
  ∀ m n : Nat, ∀ sides bands holes : Fin m → Nat,
(∀ t, 2 ≤ sides t ∧ 0 < bands t ∧ 2 ≤ holes t) →
let F := fun t : Fin m => Fin (sides t) × Fin (sides t)
  let Port := (t : Fin m) × F t
  ∀ (rim : Fin m → Nat → Bool) (label : Port → Option (Fin n)) (pos : Port → Bool),
(∀ j, ((Finset.univ : Finset Port).filter (fun a => label a = some j)).card ≤ 2) →
let fits := fun k : Nat => ∃ x : Fin n → Int, ∀ t,
  attainable (sides t) (bands t) (holes t) (rim t) k (fun q =>
    (label ⟨t,q⟩).elim 0 (fun j => if pos ⟨t,q⟩ then x j else -x j))
  let oriented := ∃ flip : Fin m → Bool, ∀ a b : Port, a ≠ b → ∀ j,
  label a = some j → label b = some j →
    ((pos a = flip a.1) ↔ (pos b ≠ flip b.1))
  ((∃ k, 0 < k ∧ fits k) ↔ fits 6) ∧
  (oriented → ((∃ k, 0 < k ∧ fits k) ↔ fits 3)) := by
  intro attainable m n sides bands holes data F Port rim label pos sparse fits oriented
  have att (s b l : Nat) (w : Nat → Bool) (k : Nat) (z : (Fin s × Fin s) → Int) :
      attainable s b l w k z ↔ ∃ f, PEqualNP.Outside.L_lib_2257_aux.Model s b l k w z f :=
    PEqualNP.Outside.L_lib_2257_aux.attainable_model s b l k w z
  have fit (k : Nat) : fits k ↔ PEqualNP.Outside.L_lib_2257_aux.FitsModel sides bands holes rim label pos k := by
    simp only [fits,PEqualNP.Outside.L_lib_2257_aux.FitsModel,att,PEqualNP.Outside.L_lib_2257_aux.end_public]
  simp only [fit]
  have h (j : Fin n) :
      ((Finset.univ : Finset Port).filter (fun a => label a = some j)).card ≤ 2 := by
    have eq :
        (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
         (Finset.univ : Finset Port).filter (fun a => label a = some j)) =
        (Finset.univ : Finset Port).filter (fun a => label a = some j) := by
      ext i
      simp only [Finset.mem_filter]
    exact eq ▸ sparse j
  exact PEqualNP.Outside.L_lib_2257_aux.family_scales sides bands holes rim label pos
    (fun t => (data t).2.1) (fun t => (data t).2.2) h
