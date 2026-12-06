import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25794_aux

open Finset

def sg (c : ℕ) : ℤ := if c % 2=0 then 1 else -1
def val (y : ℕ → ℤ) (c : ℕ) := sg c*y (c/2)
def paint (z : ℤ) : Fin 3 := ⟨(z % 3).toNat,by omega⟩

theorem paint_val (z : ℤ) : ((paint z).val : ℤ)=z % 3 := by
  change ((((z % 3).toNat : ℕ)) : ℤ)=z % 3
  omega
theorem different (x y : ℤ) (h : ¬3 ∣ (x-y)) : paint x≠paint y := by
  intro e
  have he := congrArg (fun i : Fin 3 => (i.val : ℤ)) e
  rw [paint_val,paint_val] at he
  exact h (by omega)
theorem signs (y : ℕ → ℤ) {K c : ℕ} (h : ∀ a<K, y a=1 ∨ y a= -1) (hc : c/2<K) :
    val y c=1 ∨ val y c= -1 := by
  rcases h (c/2) hc with he|he <;> by_cases hp : c % 2=0 <;> simp [val,sg,he,hp]
theorem opposite (y : ℕ → ℤ) {a b : ℕ} (h : a/2=b/2) (hn : a % 2≠b % 2) :
    val y a= -(val y b) := by
  unfold val sg
  rw [h]
  by_cases ha : a % 2=0 <;> by_cases hb : b % 2=0
  · exact (hn (ha.trans hb.symm)).elim
  · simp [ha,hb]
  · simp [ha,hb]
  · have e : a % 2=b % 2 := by omega
    exact (hn e).elim

theorem sum_range (N : ℕ) (f : ℕ → ℤ) :
    ((List.range N).map f).sum=∑ t∈range N, f t := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,ih]
    simp
theorem weighted {K N : ℕ} (f : ℕ → ℤ) (a : ℕ → ℕ) (y : ℕ → ℤ)
    (h : ∀ t<N, a t<K) :
    (∑ j ∈ range K, (∑ t∈range N, if a t=j then f t else 0)*y j)
      = ∑ t∈range N, f t*y (a t) := by
  simp_rw [sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro t ht
  rw [sum_eq_single (a t)]
  · simp
  · intro j hj hn
    simp [Ne.symm hn]
  · intro hy
    exact (hy (mem_range.mpr (h _ (mem_range.mp ht)))).elim
theorem weighted_one (K a : ℕ) (b : ℤ) (y : ℕ → ℤ) (h : a<K) :
    (∑ j∈range K, (if a=j then b else 0)*y j)=b*y a := by
  rw [sum_eq_single a]
  · simp
  · intro j _ hn
    simp [Ne.symm hn]
  · intro hy
    exact (hy (mem_range.mpr h)).elim
theorem row_current (K N : ℕ) (y : ℕ → ℤ) (a : ℕ → ℕ) (f : ℕ → ℤ) (w : ℤ)
    (T E B W : ℕ) (hT : T/2<K) (hE : E/2<K) (hB : B/2<K) (hW : W/2<K)
    (ha : ∀ t<N, a t<K)
    (hcoef : ∀ k<K, (if T/2=k then sg T else 0)+(if E/2=k then sg E else 0)-
      (if B/2=k then sg B else 0)-(if W/2=k then sg W else 0)=
      w*((List.range N).map (fun t => if a t=k then f t else 0)).sum)
    (hy : ((List.range N).map (fun t => f t*y (a t))).sum=0) :
    val y T+val y E=val y B+val y W := by
  have h : (∑ j∈range K, ((if T/2=j then sg T else 0)+(if E/2=j then sg E else 0)-
      (if B/2=j then sg B else 0)-(if W/2=j then sg W else 0))*y j)=
      ∑ j∈range K, (w*(∑ t∈range N, if a t=j then f t else 0))*y j := by
    apply sum_congr rfl
    intro j hj
    rw [hcoef j (mem_range.mp hj),sum_range]
  have hsum : (∑ t∈range N, f t*y (a t))=0 := by
    rw [sum_range] at hy
    exact hy
  simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib] at h
  rw [weighted_one _ _ _ _ hT,weighted_one _ _ _ _ hE,weighted_one _ _ _ _ hB,
    weighted_one _ _ _ _ hW] at h
  simp_rw [mul_assoc] at h
  rw [← mul_sum,weighted _ _ _ ha,hsum,mul_zero] at h
  unfold val
  omega

def spine (b : ℕ → ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => spine b i+b i 0
def height (a b : ℕ → ℕ → ℤ) (i : ℕ) : ℕ → ℤ
  | 0 => spine b i
  | j+1 => height a b i j+a i j
theorem horizontal (a b : ℕ → ℕ → ℤ) (i j : ℕ) :
    height a b i (j+1)=height a b i j+a i j := rfl
theorem vertical (R C : ℕ) (a b : ℕ → ℕ → ℤ)
    (h : ∀ i j, i+1<R → j+1<C → a i j+b i (j+1)=a (i+1) j+b i j)
    (i : ℕ) (hi : i+1<R) (j : ℕ) (hj : j<C) :
    height a b (i+1) j=height a b i j+b i j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e := h i j hi hj
    rw [horizontal,horizontal,ih (Nat.lt_of_succ_lt hj)]
    omega

theorem construct (R C : ℕ) (D : ℕ → ℕ → ℕ) (a b : ℕ → ℕ → ℤ)
    (hA : ∀ i j, i<R → j+1<C → a i j=1 ∨ a i j= -1)
    (hB : ∀ i j, i+1<R → j<C → b i j=1 ∨ b i j= -1)
    (h : ∀ i j, i+1<R → j+1<C → a i j+b i (j+1)=a (i+1) j+b i j)
    (h1 : ∀ i j, i+1<R → j+1<C → D i j=1 → a (i+1) j=b i j)
    (h2 : ∀ i j, i+1<R → j+1<C → D i j=2 → a i j= -(b i j)) :
    ∃ col : ℕ → ℕ → Fin 3,
      (∀ i j, i<R → j+1<C → col i j≠col i (j+1)) ∧
      (∀ i j, i+1<R → j<C → col i j≠col (i+1) j) ∧
      ∀ i j, i+1<R → j+1<C →
        (D i j=1 → col i j≠col (i+1) (j+1)) ∧ (D i j=2 → col i (j+1)≠col (i+1) j) := by
  let H := height a b
  have v := vertical R C a b h
  refine ⟨fun i j => paint (H i j),?_,?_,?_⟩
  · intro i j hi hj
    apply different
    dsimp only [H]
    rw [horizontal]
    rcases hA i j hi hj with he|he <;> rw [he] <;> omega
  · intro i j hi hj
    apply different
    dsimp only [H]
    rw [v i hi j hj]
    rcases hB i j hi hj with he|he <;> rw [he] <;> omega
  · intro i j hi hj
    constructor <;> intro hD <;> apply different <;> dsimp only [H]
    · rw [horizontal,v i hi j (by omega),h1 i j hi hj hD]
      rcases hB i j hi (by omega) with he|he <;> rw [he] <;> omega
    · rw [horizontal,v i hi j (by omega),h2 i j hi hj hD]
      rcases hB i j hi (by omega) with he|he <;> rw [he] <;> omega

end PEqualNP.Outside.L_lib_25794_aux

theorem PEqualNP.Outside.L_lib_25794 :
    ∀ (R C : ℕ) (X : List (List ℕ)) (CH CV : List (List ℕ)) (Kc : ℕ) (RW : List (List (List ℕ))) (OC : List ℕ) (y : ℕ → ℤ),
  let D : ℕ → ℕ → ℕ := fun i j => (X.getD i []).getD j 0
  let eh : ℕ → ℕ → ℕ := fun i j => (CH.getD i []).getD j 0
  let ev : ℕ → ℕ → ℕ := fun i j => (CV.getD i []).getD j 0
  let sg : ℕ → ℤ := fun c => if c % 2 = 0 then 1 else -1
  let co : ℕ → ℕ → ℕ → ℤ := fun i j k =>
    (if eh i j / 2 = k then sg (eh i j) else 0) + (if ev i (j + 1) / 2 = k then sg (ev i (j + 1)) else 0) -
    (if eh (i + 1) j / 2 = k then sg (eh (i + 1) j) else 0) - (if ev i j / 2 = k then sg (ev i j) else 0)
  let rw : ℕ → ℕ → ℕ → ℕ := fun i j x => ((RW.getD i []).getD j []).getD x 0
  let rn : ℕ → ℕ → ℕ := fun i j => (((RW.getD i []).getD j []).length - 1) / 2
  let rk : ℕ → ℕ → ℕ → ℕ := fun i j t => rw i j (2 * t + 1)
  let rc : ℕ → ℕ → ℕ → ℤ := fun i j t => (rw i j (2 * t + 2) : ℤ) - 4
  (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → D i j ≤ 2) →
  (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → (j + 1 < C → eh i j / 2 < Kc) ∧ (i + 1 < R → ev i j / 2 < Kc)) →
  (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C →
     (D i j = 1 → eh i j = ev i (j + 1) ∧ ev i (j + 1) = eh (i + 1) j ∧ eh (i + 1) j = ev i j) ∧
     (D i j = 2 → eh i j = eh (i + 1) j ∧ ev i j = ev i (j + 1) ∧ ev i j / 2 = eh i j / 2 ∧ ev i j % 2 ≠ eh i j % 2) ∧
     (D i j = 0 →
        1 ≤ rw i j 0 ∧
        (∀ t : ℕ, t < rn i j → rk i j t < Kc ∧ rk i j t ∈ OC ∧ rc i j t ≠ 0 ∧ (∀ u : ℕ, u < t → rk i j u ≠ rk i j t)) ∧
        (∀ k : ℕ, k < Kc → co i j k = (rw i j 0 : ℤ) * ((List.range (rn i j)).map (fun t => if rk i j t = k then rc i j t else 0)).sum) ∧
        (rn i j = 0 ∨ ∃ t : ℕ, t < rn i j ∧ (rc i j t = 1 ∨ rc i j t = -1)))) →
  (∀ k : ℕ, k < Kc → y k = 1 ∨ y k = -1) →
  (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C → D i j = 0 →
     ((List.range (rn i j)).map (fun t => rc i j t * y (rk i j t))).sum = 0) →
  ∃ col : ℕ → ℕ → Fin 3,
    ((∀ i j : ℕ, i < R → j + 1 < C → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < R → j < C → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < R → j + 1 < C → (D i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (D i j = 2 → col i (j + 1) ≠ col (i + 1) j))) := by
  open PEqualNP.Outside.L_lib_25794_aux in
  intro R C X CH CV K RW OC y D eh ev s0 co rd rn rk rc hd hcode hmark hy hrows
  let A (i j : ℕ) := val y (eh i j)
  let B (i j : ℕ) := val y (ev i j)
  have row (i j : ℕ) (hi : i+1<R) (hj : j+1<C) :=
    hmark i (by omega) j (by omega) hi hj
  apply construct R C D A B
  · exact fun i j hi hj => signs y hy ((hcode i hi j (by omega)).1 hj)
  · exact fun i j hi hj => signs y hy ((hcode i (by omega) j hj).2 hi)
  · intro i j hi hj
    have hD := hd i (by omega) j (by omega)
    have h := row i j hi hj
    rcases (show D i j=0 ∨ D i j=1 ∨ D i j=2 by omega) with h0|h1|h2
    · obtain ⟨_,hk,hcount,_⟩ := h.2.2 h0
      exact row_current K (rn i j) y (rk i j) (rc i j) (rd i j 0) _ _ _ _
        ((hcode i (by omega) j (by omega)).1 hj)
        ((hcode i (by omega) (j+1) hj).2 hi)
        ((hcode (i+1) hi j (by omega)).1 hj)
        ((hcode i (by omega) j (by omega)).2 hi)
        (fun t ht => (hk t ht).1) hcount (hrows i (by omega) j (by omega) hi hj h0)
    · obtain ⟨h₁,h₂,h₃⟩ := h.1 h1
      simp only [A,B,h₁,h₂,h₃]
    · obtain ⟨h₁,h₂,_,_⟩ := h.2.1 h2
      simp only [A,B,h₁,← h₂]
  · intro i j hi hj hD
    exact congrArg (val y) ((row i j hi hj).1 hD).2.2
  · intro i j hi hj hD
    have h := (row i j hi hj).2.1 hD
    exact opposite y h.2.2.1.symm (Ne.symm h.2.2.2)
