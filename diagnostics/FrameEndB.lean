import PEqualNP.Gct.Helpers.Sigma4Space

namespace PEqualNP.Outside.L_gct_230_aux
noncomputable section
open Finset
abbrev V := Fin 4 → ℂ
def P (a b c d : V) : ℂ :=
    a 0*b 1*c 2*d 3 +
    a 0*b 1*c 3*d 2 +
    a 0*b 2*c 1*d 3 +
    a 0*b 2*c 3*d 1 +
    a 0*b 3*c 1*d 2 +
    a 0*b 3*c 2*d 1 +
    a 1*b 0*c 2*d 3 +
    a 1*b 0*c 3*d 2 +
    a 1*b 2*c 0*d 3 +
    a 1*b 2*c 3*d 0 +
    a 1*b 3*c 0*d 2 +
    a 1*b 3*c 2*d 0 +
    a 2*b 0*c 1*d 3 +
    a 2*b 0*c 3*d 1 +
    a 2*b 1*c 0*d 3 +
    a 2*b 1*c 3*d 0 +
    a 2*b 3*c 0*d 1 +
    a 2*b 3*c 1*d 0 +
    a 3*b 0*c 1*d 2 +
    a 3*b 0*c 2*d 1 +
    a 3*b 1*c 0*d 2 +
    a 3*b 1*c 2*d 0 +
    a 3*b 2*c 0*d 1 +
    a 3*b 2*c 1*d 0

theorem eqPerm (a b c d : V) : Matrix.permanent (Matrix.of (![a,b,c,d])) = P a b c d := by
  simp [PEqualNP.Gct.Helpers.Sigma4Space.permanent_four,P]

theorem add0 (a b c d x : V) : P (a+x) b c d = P a b c d + P x b c d := by
  simp [P,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring
theorem smul0 (r : ℂ) (a b c d : V) : P (r • a) b c d = r * P a b c d := by
  simp [P,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring
theorem add1 (a b c d x : V) : P a (b+x) c d = P a b c d + P a x c d := by
  simp [P,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring
theorem smul1 (r : ℂ) (a b c d : V) : P a (r • b) c d = r * P a b c d := by
  simp [P,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring
theorem add2 (a b c d x : V) : P a b (c+x) d = P a b c d + P a b x d := by
  simp [P,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring
theorem smul2 (r : ℂ) (a b c d : V) : P a b (r • c) d = r * P a b c d := by
  simp [P,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring
theorem add3 (a b c d x : V) : P a b c (d+x) = P a b c d + P a b c x := by
  simp [P,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring
theorem smul3 (r : ℂ) (a b c d : V) : P a b c (r • d) = r * P a b c d := by
  simp [P,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring

theorem symCD (a b c d : V) : P a b c d = P a b d c := by unfold P; ring
theorem symAB (a b c d : V) : P a b c d = P b a c d := by unfold P; ring
theorem swapAC (a b c d : V) : P a b c d = P c b a d := by unfold P; ring

-- The two row-pair parameters meet in the first row. The second difference
-- in x and first odd difference in y recover its x²y coefficient.
theorem repeated (a b c d u v s : V) (r t h : ℂ) (hr : r ≠ 0) (ht : t ≠ 0) (hh : h ≠ 0)
    (level : ∀ x y : ℂ, P (a + x • (r • v) + y • s) (b + x • (t • u))
      (c + y • (h • u)) d = 65) : P u u v d = 0 := by
  have z : r*t*h * P v u u d = 0 := by
    have e₁ := level 1 1
    have e₂ := level (-1) 1
    have e₃ := level 0 1
    have e₄ := level 1 (-1)
    have e₅ := level (-1) (-1)
    have e₆ := level 0 (-1)
    simp only [add0,add1,add2,smul0,smul1,smul2] at e₁ e₂ e₃ e₄ e₅ e₆
    linear_combination (e₁+e₂-2*e₃-e₄-e₅+2*e₆)/4
  rw [swapAC] at z
  exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero (mul_ne_zero hr ht) hh)

def right (a b c : V) : V →ₗ[ℂ] ℂ where
  toFun := P a b c
  map_add' := fun x y => add3 a b c x y
  map_smul' := fun r x => smul3 r a b c x

def axis (i : Fin 4) : V := Pi.single i 1

theorem hollow (u : V) (i : Fin 4) : P u u (axis i) (axis i)=0 := by
  fin_cases i <;> norm_num [P,axis,Pi.single_apply]

theorem products (u : V) (z : ∀ i j,P u u (axis i) (axis j)=0) :
    ∀ i j : Fin 4,i≠j → u i*u j=0 := by
  have h01 := z 2 3
  norm_num [P,axis,Pi.single_apply] at h01
  have t01 : u 0*u 1=0 := by linear_combination h01/2
  have h02 := z 1 3
  norm_num [P,axis,Pi.single_apply] at h02
  have t02 : u 0*u 2=0 := by linear_combination h02/2
  have h03 := z 1 2
  norm_num [P,axis,Pi.single_apply] at h03
  have t03 : u 0*u 3=0 := by linear_combination h03/2
  have h12 := z 0 3
  norm_num [P,axis,Pi.single_apply] at h12
  have t12 : u 1*u 2=0 := by linear_combination h12/2
  have h13 := z 0 2
  norm_num [P,axis,Pi.single_apply] at h13
  have t13 : u 1*u 3=0 := by linear_combination h13/2
  have h23 := z 0 1
  norm_num [P,axis,Pi.single_apply] at h23
  have t23 : u 2*u 3=0 := by linear_combination h23/2

  intro i j ij
  fin_cases i <;> fin_cases j <;> first | contradiction | assumption | (rw [mul_comm];assumption)

theorem sparse (w : Fin 4 → V)
    (sp : ∀ z : V, ∃ a : Fin 4 → ℂ,z=∑ j, a j • w j)
    (cub : ∀ i j,i≠j → ∀ d, P (w i) (w i) (w j) d=0) :
    ∀ i k l,k≠l → w i k*w i l=0 := by
  classical
  intro i
  have red (a : Fin 4) : ∃ t : ℂ,∀ d,P (w i) (w i) (axis a) d=t * P (w i) (w i) (w i) d := by
    obtain ⟨c,hc⟩ := sp (axis a)
    refine ⟨c i, fun d => ?_⟩
    rw [symCD (w i) (w i) (axis a) d,hc]
    change right (w i) (w i) d (∑ j, c j • w j) = _
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, right, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · rw [symCD (w i) (w i) d (w i)]
    · intro j _ ji
      rw [symCD (w i) (w i) d (w j),cub i j (Ne.symm ji) d,mul_zero]
    · simp
  apply products
  intro a b
  obtain ⟨x,hx⟩ := red a
  obtain ⟨y,hy⟩ := red b
  have h1 := hx (axis a)
  have h2 := hx (axis b)
  have h3 := hy (w i)
  have h4 := hx (w i)
  have h5 := hy (axis b)
  rw [hollow] at h1 h5
  rw [symCD (w i) (w i) (axis a) (w i)] at h4
  rw [symCD (w i) (w i) (axis b) (w i)] at h3
  rw [h4] at h1
  rw [h3] at h2 h5
  rcases mul_eq_zero.mp h1.symm with xx|qq
  · rw [h2,xx,zero_mul]
  · rcases mul_eq_zero.mp qq with xx|qq
    · rw [h2,xx,zero_mul]
    · rw [h2,qq,mul_zero,mul_zero]


abbrev E := Fin 4 × Fin 4 → ℂ
def row (t : E) (i : Fin 4) : V := fun j => t (i,j)
def base (i : Fin 4) : V := fun j => if i=j then 2 else 1
def value (t : E) := Matrix.permanent (Matrix.of fun i j=>base i j+t (i,j))
def frameEdge (w : Fin 4 → V) (a : Fin 4 → Fin 4 → ℂ) (i j : Fin 4) : E :=
  fun p => if p.1=i then a i j*w j p.2 else if p.1=j then a j i*w i p.2 else 0

def apart (i j k l : Fin 4) : Prop := i≠j ∧ i≠k ∧ i≠l ∧ j≠k ∧ j≠l ∧ k≠l
instance (i j k l : Fin 4) : Decidable (apart i j k l) := by unfold apart; infer_instance

theorem completeOrder : ∀ i j : Fin 4,i≠j → ∃ k l,apart i j k l := by decide

set_option maxHeartbeats 0 in
theorem reorder (m : Fin 4 → V) (i j k l : Fin 4) (h : apart i j k l) :
    Matrix.permanent (Matrix.of m) = P (m i) (m j) (m k) (m l) := by
  obtain ⟨hij,hik,hil,hjk,hjl,hkl⟩ := h
  fin_cases i <;> fin_cases j <;> first | contradiction |
    (fin_cases k <;> first | contradiction |
      (fin_cases l <;> first | contradiction |
        (simp [PEqualNP.Gct.Helpers.Sigma4Space.permanent_four,P] <;> ring)))

theorem framedCubic (L : Submodule ℂ E) (level : ∀ t∈L,value t=65)
    (w : Fin 4 → V) (a : Fin 4 → Fin 4 → ℂ)
    (nz : ∀ i j,i≠j → a i j ≠ 0)
    (edge : ∀ i j,i≠j → frameEdge w a i j ∈ L)
    (i j k l : Fin 4) (h : apart i j k l) (t : E) (ht : t∈L) :
    P (w i) (w i) (w j) (base l+row t l)=0 := by
  obtain ⟨ij,ik,il,jk,jl,kl⟩ := h
  apply repeated (base i+row t i) (base j+row t j) (base k+row t k)
    (base l+row t l) (w i) (w j) (a i k • w k) (a i j) (a j i) (a k i)
    (nz _ _ ij) (nz _ _ ij.symm) (nz _ _ ik.symm)
  intro x y
  let m := t + x • frameEdge w a i j + y • frameEdge w a i k
  have hm : m∈L := L.add_mem (L.add_mem ht (L.smul_mem x (edge _ _ ij))) (L.smul_mem y (edge _ _ ik))
  have hv := level m hm
  unfold value at hv
  rw [reorder (fun v z=>base v z + m (v,z)) i j k l ⟨ij,ik,il,jk,jl,kl⟩] at hv
  apply Eq.trans _ hv
  congr 1 <;> funext z <;>
    simp [m,row,frameEdge,ij,ij.symm,ik,ik.symm,il,il.symm,jk,jk.symm,jl,jl.symm,kl,kl.symm,
      Pi.smul_apply, smul_eq_mul] <;> ring

def rowSpans (L : Submodule ℂ E) := ∀ i (f : V →ₗ[ℂ] ℂ),
    (∀ t∈L,f (base i+row t i)=0) → ∀ v,f v=0

theorem framedSparse (L : Submodule ℂ E) (level : ∀ t∈L,value t=65)
    (w : Fin 4 → V) (a : Fin 4 → Fin 4 → ℂ)
    (nz : ∀ i j,i≠j → a i j ≠ 0)
    (edge : ∀ i j,i≠j → frameEdge w a i j ∈ L) (rows : rowSpans L)
    (sp : ∀ z : V, ∃ c : Fin 4 → ℂ,z=∑ j, c j • w j) :
    ∀ i k l,k≠l → w i k*w i l=0 := by
  apply sparse w sp
  intro i j ij d
  obtain ⟨k,l,h⟩ := completeOrder i j ij
  exact rows l (right (w i) (w i) (w j))
    (fun t ht=>framedCubic L level w a nz edge i j k l h t ht) d


theorem fsum (f : V →ₗ[ℂ] ℂ) (w : Fin 4 → V) (c : Fin 4 → ℂ) :
    f (∑ j,c j • w j)=∑ j,c j*f (w j) := by simp

theorem zeroValue (i : Fin 4) (t : E) (h : ∀ z,base i z+t (i,z)=0) : value t=0 := by
  have split : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases split with h0|h1|h2|h3 <;> subst i <;>
    simp [value,PEqualNP.Gct.Helpers.Sigma4Space.permanent_four,h]

theorem affineRows (L : Submodule ℂ E) (level : ∀ t∈L,value t=65)
    (w : Fin 4 → V) (a : Fin 4 → Fin 4 → ℂ)
    (nz : ∀ i j,i≠j → a i j ≠ 0)
    (edge : ∀ i j,i≠j → frameEdge w a i j ∈ L)
    (sp : ∀ z : V, ∃ c : Fin 4 → ℂ,z=∑ j, c j • w j) : rowSpans L := by
  classical
  intro i f hf
  have zr : row (0:E) i = 0 := rfl
  have fb : f (base i)=0 := by simpa only [zr,add_zero] using hf 0 L.zero_mem
  have fj (j : Fin 4) (ij : i≠j) : f (w j)=0 := by
    have e := hf (frameEdge w a i j) (edge i j ij)
    have er : row (frameEdge w a i j) i = a i j • w j := by ext z; simp [row,frameEdge,smul_eq_mul]
    rw [map_add,fb,zero_add,er,map_smul] at e
    exact (mul_eq_zero.mp e).resolve_left (nz i j ij)
  obtain ⟨c,hc⟩ := sp (base i)
  have ci : c i ≠ 0 := by
    intro hi
    let es (j : Fin 4) : E := if j=i then 0 else (-c j / a i j) • frameEdge w a i j
    let t : E := ∑ j,es j
    have ht : t∈L := by
      apply L.sum_mem
      intro j _
      by_cases ji : j=i
      · simp [es,ji]
      · simp only [es,if_neg ji]
        exact L.smul_mem _ (edge i j (Ne.symm ji))
    have zeroRow (z : Fin 4) : base i z + t (i,z)=0 := by
      have bb := congrFun hc z
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at bb
      have term (j : Fin 4) : es j (i,z) = -(c j*w j z) := by
        by_cases ji : j=i
        · subst j; simp [es,hi]
        · simp [es,ji,frameEdge,smul_eq_mul]
          field_simp [nz i j (Ne.symm ji)] <;> ring
      rw [bb]
      simp only [t,Finset.sum_apply,term,Finset.sum_neg_distrib,add_neg_cancel]
    have no := zeroValue i t zeroRow
    have yes := level t ht
    rw [no] at yes
    norm_num at yes
  have fi : f (w i)=0 := by
    rw [hc,fsum,Finset.sum_eq_single i] at fb
    · exact (mul_eq_zero.mp fb).resolve_left ci
    · intro j _ ji; rw [fj j (Ne.symm ji),mul_zero]
    · simp
  intro v
  obtain ⟨c,hc⟩ := sp v
  rw [hc,fsum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases ji : j=i
  · rw [ji,fi,mul_zero]
  · rw [fj j (Ne.symm ji),mul_zero]

def two (i j : Fin 4) (x y : ℂ) : E :=
 fun p => if p=(i,1) then x else if p=(j,0) then y else 0

set_option maxHeartbeats 0 in
theorem twoSlots (i j : Fin 4) (ij : i≠j) (x y : ℂ)
    (pos : value (two i j x y)=65) (neg : value (-two i j x y)=65) : x*y=0 := by
  fin_cases i <;> fin_cases j <;> first | contradiction |
    (norm_num [value,base,two,PEqualNP.Gct.Helpers.Sigma4Space.permanent_four] at pos neg <;>
      first | linear_combination (pos+neg)/4 | linear_combination (pos+neg)/6 | linear_combination (pos+neg)/10)

theorem noFrame (L : Submodule ℂ E) (level : ∀ t∈L,value t=65)
    (w : Fin 4 → V) (a : Fin 4 → Fin 4 → ℂ)
    (nz : ∀ i j,i≠j → a i j ≠ 0)
    (edge : ∀ i j,i≠j → frameEdge w a i j ∈ L)
    (sp : ∀ z : V, ∃ c : Fin 4 → ℂ,z=∑ j, c j • w j) : False := by
  classical
  have sparseRows := framedSparse L level w a nz edge (affineRows L level w a nz edge sp) sp
  have has (k : Fin 4) : ∃ i,w i k ≠ 0 := by
    by_contra! h
    obtain ⟨c,hc⟩ := sp (axis k)
    have bad := congrFun hc k
    simp [axis,Pi.single_apply,Finset.sum_apply,h] at bad
  obtain ⟨i,hi⟩ := has 0
  obtain ⟨j,hj⟩ := has 1
  have ij : i≠j := by
    rintro rfl
    exact (mul_ne_zero hi hj) (sparseRows i 0 1 (by decide))
  have iz (k : Fin 4) (hk : k≠0) : w i k=0 :=
    (mul_eq_zero.mp (sparseRows i 0 k hk.symm)).resolve_left hi
  have jz (k : Fin 4) (hk : k≠1) : w j k=0 :=
    (mul_eq_zero.mp (sparseRows j 1 k hk.symm)).resolve_left hj
  let x := a i j*w j 1
  let y := a j i*w i 0
  have same : frameEdge w a i j = two i j x y := by
    funext p
    obtain ⟨k,b⟩ := p
    by_cases ki : k=i
    · subst k
      by_cases b1 : b=1
      · subst b; simp [frameEdge,two,x]
      · simp [frameEdge,two,b1,ij,jz b b1]
    · by_cases kj : k=j
      · subst k
        by_cases b0 : b=0
        · subst b; simp [frameEdge,two,ij,ij.symm,y]
        · simp [frameEdge,two,ki,b0,iz b b0]
      · simp [frameEdge,two,ki,kj]
  have mem := edge i j ij
  rw [same] at mem
  exact (mul_ne_zero (mul_ne_zero (nz i j ij) hj) (mul_ne_zero (nz j i ij.symm) hi))
    (twoSlots i j ij x y (level _ mem) (level _ (L.neg_mem mem)))

end
end PEqualNP.Outside.L_gct_230_aux
