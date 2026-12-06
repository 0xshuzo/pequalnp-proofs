import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2523_aux

open Matrix Finset

private abbrev Pol := Polynomial ℚ
private abbrev K := FractionRing Pol
private noncomputable abbrev inc : Pol →+* K := algebraMap Pol K
private noncomputable abbrev uniformizer : K := inc Polynomial.X

private def order (u : K) (v : ℤ) :=
  ∃ p q : Pol, p.eval 0 ≠ 0 ∧ q.eval 0 ≠ 0 ∧ u * inc q = uniformizer^v * inc p

private theorem inc_nonzero {p : Pol} (hp : p≠0) : inc p≠0 := by
  exact (map_ne_zero_iff _ (IsFractionRing.injective Pol K)).mpr hp

private theorem uniformizer_ne : uniformizer≠0 := inc_nonzero Polynomial.X_ne_zero

private theorem order_ne {u : K} {v : ℤ} (h : order u v) : u≠0 := by
  obtain ⟨p,q,hp,hq,he⟩ := h
  intro hz
  have hP : p≠0 := fun hs => hp (by simp [hs])
  rw [hz,zero_mul] at he
  exact (mul_ne_zero (zpow_ne_zero _ uniformizer_ne) (inc_nonzero hP)) he.symm

private theorem regular_factor (p : Pol) (hp : p≠0) :
    ∃ q : Pol, q.eval 0≠0 ∧ p=Polynomial.X^p.natTrailingDegree*q := by
  obtain ⟨q,hq⟩ := (Polynomial.X_pow_dvd_iff).mpr
    (fun i hi => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p:=p) hi)
  refine ⟨q,?_,hq⟩
  have he := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp
  have h₁ := congrArg (fun a : Pol => a.coeff p.natTrailingDegree) hq
  have h₂ : (Polynomial.X^p.natTrailingDegree*q).coeff p.natTrailingDegree=q.coeff 0 := by
    simpa only [zero_add] using Polynomial.coeff_X_pow_mul q p.natTrailingDegree 0
  rw [h₁,h₂,Polynomial.coeff_zero_eq_eval_zero] at he
  exact he

private theorem order_add_mul {u w : K} {i j : ℤ} (hu : order u i) (hw : order w j) :
    order (u*w) (i+j) := by
  obtain ⟨p,q,hp,hq,he⟩ := hu
  obtain ⟨a,b,ha,hb,hf⟩ := hw
  refine ⟨p*a,q*b,by simpa [hp,ha],by simpa [hq,hb],?_⟩
  rw [map_mul,map_mul,zpow_add₀ uniformizer_ne]
  calc
    u*w*(inc q*inc b)=(u*inc q)*(w*inc b) := by ring
    _ = _ := by rw [he,hf]; ring

private theorem order_zpow (v : ℤ) : order (uniformizer^v) v :=
  ⟨1,1,by simp,by simp,by simp⟩

private theorem order_sub {u w : K} {i j : ℤ} (hu : order u i) (hw : order w j) :
    order (u/w) (i-j) := by
  obtain ⟨p,q,hp,hq,he⟩ := hu
  obtain ⟨a,b,ha,hb,hf⟩ := hw
  have hW : w≠0 := order_ne ⟨a,b,ha,hb,hf⟩
  have hQ : inc q≠0 := inc_nonzero (fun hz => hq (by simp [hz]))
  have hB : inc b≠0 := inc_nonzero (fun hz => hb (by simp [hz]))
  have hA : inc a≠0 := inc_nonzero (fun hz => ha (by simp [hz]))
  refine ⟨p*b,q*a,by simpa [hp,hb],by simpa [hq,ha],?_⟩
  rw [map_mul,map_mul,zpow_sub₀ uniformizer_ne]
  rw [(eq_div_iff hQ).mpr he,(eq_div_iff hB).mpr hf]
  field_simp [hQ,hA,hB,zpow_ne_zero j uniformizer_ne]

private theorem order_has {u : K} (hu : u≠0) : ∃ v, order u v := by
  obtain ⟨p,q,hq,hpu⟩ := IsFractionRing.div_surjective (K:=K) Pol u
  have hp : p≠0 := by
    intro he
    exact hu (by simpa [he] using hpu.symm)
  have hq : q≠0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
  obtain ⟨a,ha,hc⟩ := regular_factor p hp
  obtain ⟨b,hb,hd⟩ := regular_factor q hq
  have hb' : inc b≠0 := inc_nonzero (fun he => hb (by simp [he]))
  have q' : inc q = uniformizer^(q.natTrailingDegree:ℤ)*inc b := by
    simpa using congrArg inc hd
  have p' : inc p = uniformizer^(p.natTrailingDegree:ℤ)*inc a := by
    simpa using congrArg inc hc
  refine ⟨(p.natTrailingDegree:ℤ)-q.natTrailingDegree, a,b,ha,hb,?_⟩
  rw [←hpu,p',q',zpow_sub₀ uniformizer_ne]
  field_simp [zpow_ne_zero _ uniformizer_ne,hb']

private theorem eval0_power {a b : Pol} {k : ℤ} (hk : 0<k)
    (he : inc a = uniformizer^k * inc b) : a.eval 0=0 := by
  let n := k.toNat
  have eq : (n:ℤ)=k := Int.toNat_of_nonneg hk.le
  have hn : n≠0 := by omega
  have h : a=Polynomial.X^n*b := (IsFractionRing.injective Pol K) (by simpa [←eq] using he)
  simp [h,hn]

private theorem order_unique {u : K} {i j : ℤ} (hu : order u i) (hv : order u j) : i=j := by
  have oneSide {m n : ℤ} (hm : order u m) (hn : order u n) : n ≤ m := by
    by_contra! hl
    obtain ⟨a,b,ha,hb,he⟩ := hm
    obtain ⟨p,q,hp,hq,hf⟩ := hn
    have h : uniformizer^m*inc (a*q)=uniformizer^n*inc (p*b) := by
      calc
        _ = (u*inc b)*inc q := by rw [map_mul,he]; ring
        _ = (u*inc q)*inc b := by ring
        _ = _ := by rw [hf,map_mul]; ring
    have eq : inc (a*q)=uniformizer^(n-m)*inc (p*b) := by
      apply mul_left_cancel₀ (zpow_ne_zero m uniformizer_ne)
      rw [←mul_assoc,← zpow_add₀ uniformizer_ne,show m+(n-m)=n by omega,h]
    have e := eval0_power (by omega : 0<n-m) eq
    simp [ha,hq] at e
  exact le_antisymm (oneSide hv hu) (oneSide hu hv)

private noncomputable def level (u : K) : WithTop ℤ := by
  classical
  exact if h : u=0 then ⊤ else ↑((order_has h).choose)

private theorem level_zero : level 0=⊤ := by simp [level]

private theorem level_of_order {u : K} {i : ℤ} (h : order u i) : level u=↑i := by
  unfold level
  rw [dite_eq_right (order_ne h)]
  exact congrArg (fun n : ℤ => (n : WithTop ℤ)) (order_unique (order_has (order_ne h)).choose_spec h)

private theorem order_of_level {u : K} {i : ℤ} (h : level u=↑i) : order u i := by
  have hu : u≠0 := by
    intro hu
    simp [hu,level_zero] at h
  obtain ⟨v,hv⟩ := order_has hu
  have e := (level_of_order hv).symm.trans h
  exact (WithTop.coe_inj.mp e) ▸ hv

private theorem level_mul (u v : K) : level (u*v)=level u+level v := by
  by_cases hu : u=0
  · simp [hu,level_zero]
  by_cases hv : v=0
  · simp [hv,level_zero]
  obtain ⟨i,hi⟩ := order_has hu
  obtain ⟨j,hj⟩ := order_has hv
  rw [level_of_order hi,level_of_order hj,level_of_order (order_add_mul hi hj)]
  rfl

private theorem level_ne_top {u : K} : level u≠⊤ ↔ u≠0 := by
  constructor
  · intro h e
    exact h (e.symm ▸ level_zero)
  · intro h
    obtain ⟨i,hi⟩ := order_has h
    rw [level_of_order hi]
    exact WithTop.coe_ne_top

private noncomputable def scalar : ℚ →+* K := inc.comp Polynomial.C

private theorem scalar_order {r : ℚ} (hr : r≠0) : order (scalar r) 0 :=
  ⟨Polynomial.C r,1,by simpa using hr,by simp,by
    simp only [scalar,RingHom.comp_apply,map_one,mul_one,zpow_zero,one_mul]⟩

private theorem affine_first {u v : K} {m n : ℤ} (hm : order u m) (hn : order v n) (hL : m ≤ n) :
    ∃ w : ℚ, ∀ r : ℚ, r≠w → order (u+scalar r*v) m := by
  obtain ⟨a,b,ha,hb,he⟩ := hm
  obtain ⟨p,q,hp,hq,hf⟩ := hn
  let d := (n-m).toNat
  have id : m+(d:ℤ)=n := by omega
  refine ⟨-(a.eval 0*q.eval 0)/(p.eval 0*b.eval 0),fun r hr => ?_⟩
  refine ⟨a*q+Polynomial.C r*(Polynomial.X^d*p)*b,b*q,?_,by simp [hb,hq],?_⟩
  · by_cases hd : d=0
    · simp only [map_add,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,hd,pow_zero,one_mul]
      intro h
      apply hr
      apply (eq_div_iff (mul_ne_zero hp hb)).mpr
      linear_combination h
    · simp [Polynomial.eval_pow,hd,ha,hq]
  simp only [map_mul,map_add,map_pow]
  change _ = uniformizer^m*(inc a*inc q + scalar r*(uniformizer^d*inc p)*inc b)
  have eq : uniformizer^m*uniformizer^d=uniformizer^n := by
    rw [←zpow_natCast,←zpow_add₀ uniformizer_ne,id]
  calc
    _ = u*inc b*inc q + scalar r*(v*inc q)*inc b := by ring
    _ = _ := by rw [he,hf,←eq]; ring

private theorem affine_bad (u v : K) :
    ∃ w : ℚ, ∀ r : ℚ, r≠0 → r≠w → level (u+scalar r*v)=min (level u) (level v) := by
  by_cases hu : u=0
  · refine ⟨0,fun r hr _ => ?_⟩
    rw [hu,zero_add,level_zero,min_eq_right le_top,level_mul,level_of_order (scalar_order hr)]
    simp
  by_cases hv : v=0
  · refine ⟨0,fun r _ _ => ?_⟩
    simp [hv,level_zero]
  obtain ⟨m,hm⟩ := order_has hu
  obtain ⟨n,hn⟩ := order_has hv
  by_cases h : m ≤ n
  · obtain ⟨w,hw⟩ := affine_first hm hn h
    refine ⟨w,fun r _ hr => ?_⟩
    rw [level_of_order (hw r hr),level_of_order hm,level_of_order hn]
    exact (min_eq_left (WithTop.coe_le_coe.mpr h)).symm
  · obtain ⟨w,hw⟩ := affine_first hn hm (by omega)
    refine ⟨w⁻¹,fun r hr he => ?_⟩
    have hR : r⁻¹≠w := fun h => he (by simpa using congrArg Inv.inv h)
    have eq : u+scalar r*v=scalar r*(v+scalar r⁻¹*u) := by
      rw [mul_add,←mul_assoc,←map_mul,mul_inv_cancel₀ hr,map_one,one_mul,add_comm]
    rw [eq,level_mul,level_of_order (hw r⁻¹ hR),level_of_order (scalar_order hr),
      level_of_order hm,level_of_order hn, min_eq_right (WithTop.coe_le_coe.mpr (show n ≤ m by omega))]
    simp

private def skew {α F : Type*} [Neg F] (A : Matrix α α F) := Aᵀ = -A

private theorem det_instances {T F : Type*} [CommRing F] (A : Matrix T T F)
    (da db : DecidableEq T) (fa fb : Fintype T) :
    @Matrix.det T da fa F _ A = @Matrix.det T db fb F _ A := by
  have e : da=db := Subsingleton.elim ..
  subst db
  have e : fa=fb := Subsingleton.elim ..
  subst fb
  rfl

section Pivot

variable {α F : Type*} [Fintype α] [DecidableEq α] [Field F]

private def principal (A : Matrix α α F) (S : α → Prop) [DecidablePred S] : F :=
  (A.submatrix (fun i : Subtype S => i.val) (fun i : Subtype S => i.val)).det

private def chooseRows (A : Matrix α α F) (S : α → Prop) [DecidablePred S] : Matrix α α F :=
  fun i j => if S i then A i j else (1 : Matrix α α F) i j

private theorem det_chooseRows (A : Matrix α α F) (S : α → Prop) [DecidablePred S] :
    (chooseRows A S).det=principal A S := by
  let e := Equiv.sumCompl S
  let p : Matrix (Subtype S) (Subtype S) F := A.submatrix Subtype.val Subtype.val
  let q : Matrix (Subtype S) {i // ¬ S i} F := A.submatrix Subtype.val Subtype.val
  have h : (chooseRows A S).submatrix e e = Matrix.fromBlocks p q 0 1 := by
    ext (i|i) (j|j)
    · simp [chooseRows,e,Equiv.sumCompl,p,i.property]
    · simp [chooseRows,e,Equiv.sumCompl,q,i.property]
    · have ne : i.val≠j.val := fun h => i.property (h.symm ▸ j.property)
      simp [chooseRows,e,Equiv.sumCompl,i.property,Matrix.one_apply,ne]
    · by_cases hh : i=j
      · subst j
        simp [chooseRows,e,i.property]
      · have ne : i.val≠j.val := fun h => hh (Subtype.ext h)
        simp [chooseRows,e,i.property,Matrix.one_apply,hh,ne]
  rw [← Matrix.det_submatrix_equiv_self e (chooseRows A S),h,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]
  rfl

private theorem pivot_minors (A : Matrix α α F) (ha : skew A)
    (S : α → Prop) [DecidablePred S] (hs : principal A S≠0) :
    ∃ Z : Matrix α α F, skew Z ∧ ∀ (D : α → Prop) [DecidablePred D],
      principal Z D * principal A S =
        @principal α F _ _ _ A (fun i => (D i ↔ ¬ S i)) (fun _ => inferInstance) := by
  let X := chooseRows A S
  let Y := chooseRows A (fun i => ¬S i)
  let Z := Y*X⁻¹
  have Xu : IsUnit X.det := isUnit_iff_ne_zero.mpr (by rwa [det_chooseRows])
  have li : X⁻¹*X=1 := Matrix.nonsing_inv_mul X Xu
  have ri : X*X⁻¹=1 := Matrix.mul_nonsing_inv X Xu
  have lit : (X⁻¹)ᵀ*Xᵀ=1 := by rw [← Matrix.transpose_mul,ri,Matrix.transpose_one]
  have ZX : Z*X=Y := by rw [show Z=Y*X⁻¹ from rfl,Matrix.mul_assoc,li,Matrix.mul_one]
  have symm : Xᵀ*Y+Yᵀ*X=0 := by
    calc
      _ = (1 : Matrix α α F)ᵀ*A+Aᵀ*1 := by
        ext i j
        simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,←sum_add_distrib]
        apply sum_congr rfl
        intro k _
        by_cases hk : S k <;> simp [X,Y,chooseRows,hk] <;> ring
      _ = 0 := by rw [Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one,ha]; simp
  refine ⟨Z,?_,?_⟩
  · have et : (Z*X)ᵀ=Xᵀ*Zᵀ := Matrix.transpose_mul Z X
    have h : Xᵀ*(Zᵀ+Z)*X=0 := calc
      _ = (Z*X)ᵀ*X+Xᵀ*(Z*X) := by rw [et]; noncomm_ring
      _ = _ := by simp only [ZX]; exact (add_comm _ _).trans symm
    have hz : Zᵀ+Z=0 := calc
      _ = (X⁻¹)ᵀ*(Xᵀ*(Zᵀ+Z)*X)*X⁻¹ := by
        trans ((X⁻¹)ᵀ*Xᵀ)*(Zᵀ+Z)*(X*X⁻¹)
        · simp [lit,ri]
        · noncomm_ring
      _ = _ := by rw [h,Matrix.mul_zero,Matrix.zero_mul]
    exact eq_neg_of_add_eq_zero_left hz
  · intro D _
    have e : chooseRows Z D*X = chooseRows A (fun i => (D i ↔ ¬S i)) := by
      ext i j
      by_cases hd : D i
      · have l : (chooseRows Z D*X) i j=(Z*X) i j := by simp [Matrix.mul_apply,chooseRows,hd]
        rw [l,ZX]
        by_cases s : S i <;> simp [Y,chooseRows,hd,s]
      · have l : (chooseRows Z D*X) i j=((1 : Matrix α α F)*X) i j := by
          simp [Matrix.mul_apply,chooseRows,hd]
        rw [l,Matrix.one_mul]
        by_cases s : S i <;> simp [X,chooseRows,hd,s]
    rw [← det_chooseRows,← det_chooseRows,← det_chooseRows,← Matrix.det_mul,e]

end Pivot

section Update

variable {α F : Type*} [Fintype α] [DecidableEq α] [Field F] [CharZero F]

private def unitCol (i : α) : α → F := fun r => if r=i then 1 else 0
private def pairIndex (i j : α) (b : Fin 2) := if b=0 then i else j
private def frame (i j : α) : Matrix α (Fin 2) F := fun r b => unitCol (pairIndex i j b) r
private def turn (x : F) : Matrix (Fin 2) (Fin 2) F := !![0,x;-x,0]
private def turnAt (i j : α) (x : F) : Matrix α α F :=
  let P : Matrix α (Fin 2) F := frame i j
  P * turn x * Pᵀ
private def shifted (A : Matrix α α F) (i j : α) (x : F) := A+turnAt i j x

private theorem turn_skew (x : F) : skew (turn x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn]

private theorem turn_add (x y : F) : turn (x+y) = turn x + turn y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn,add_comm]

private theorem shift_skew (A : Matrix α α F) (hA : skew A) (i j : α) (x : F) :
    skew (shifted A i j x) := by
  simp only [shifted,turnAt,skew] at *
  rw [transpose_add,hA,transpose_mul,transpose_mul,transpose_transpose,turn_skew]
  simp only [neg_add,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]

private theorem shift_add (A : Matrix α α F) (i j : α) (x y : F) :
    shifted A i j (x+y)=shifted (shifted A i j x) i j y := by
  simp only [shifted,turnAt,turn_add,Matrix.mul_add,Matrix.add_mul,add_assoc]

private theorem inverse_skew (A : Matrix α α F) (hA : skew A) (hU : IsUnit A.det) :
    skew A⁻¹ := by
  unfold skew at *
  have ri : A*A⁻¹=1 := Matrix.mul_nonsing_inv A hU
  have h : (A⁻¹)ᵀ*A = -1 := by
    have e : (A⁻¹)ᵀ*Aᵀ=1 := by rw [←transpose_mul,ri,transpose_one]
    rw [hA,Matrix.mul_neg] at e
    simpa using congrArg Neg.neg e
  calc
    _ = ((A⁻¹)ᵀ*A)*A⁻¹ := by rw [Matrix.mul_assoc,ri,Matrix.mul_one]
    _ = _ := by rw [h,Matrix.neg_mul,Matrix.one_mul]

private theorem skew_diag (A : Matrix α α F) (hA : skew A) (i : α) : A i i = 0 := by
  have h : A i i = -(A i i) := congrFun (congrFun hA i) i
  linear_combination (1/2 : F)*h

private theorem sampled (A : Matrix α α F) (i j : α) :
    let P : Matrix α (Fin 2) F := frame i j
    Pᵀ*A*P = A.submatrix (pairIndex i j) (pairIndex i j) := by
  dsimp only
  ext u v
  simp only [Matrix.mul_apply,Matrix.transpose_apply,frame,unitCol,ite_mul,mul_ite,one_mul,mul_one,
    mul_zero,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Matrix.submatrix_apply]

private theorem turn_det (B : Matrix (Fin 2) (Fin 2) F) (hB : skew B) (x : F) :
    (1+turn x*B).det=(1-x*B 0 1)^2 := by
  have e : B 1 0 = -B 0 1 := congrFun (congrFun hB 0) 1
  simp only [Matrix.det_fin_two,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two,turn]
  norm_num [Matrix.one_apply,e,skew_diag B hB]
  ring

private theorem shift_inv (A : Matrix α α F) (hA : skew A) (hU : IsUnit A.det)
    (i j : α) (x : F) :
    (shifted A i j x).det=A.det*(1-x*(A⁻¹ i j))^2 := by
  let P : Matrix α (Fin 2) F := frame i j
  have h : skew (A⁻¹.submatrix (pairIndex i j) (pairIndex i j)) := by
    ext u v
    exact congrFun (congrFun (inverse_skew A hA hU) (pairIndex i j u)) (pairIndex i j v)
  calc
    _ = (A+P*(turn x*Pᵀ)).det := by simp [shifted,turnAt,P,Matrix.mul_assoc]
    _ = A.det*(1+turn x*(Pᵀ*A⁻¹*P)).det := by
      rw [Matrix.det_add_mul _ _ hU]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [show Pᵀ*A⁻¹*P=A⁻¹.submatrix (pairIndex i j) (pairIndex i j) from sampled ..,turn_det _ h]
      simp [pairIndex]

private theorem shift_square (A : Matrix α α F) (hA : skew A) (i j : α) :
    ∃ a b c : F, ∀ x, (shifted A i j x).det=a*(b+c*x)^2 := by
  by_cases h : ∃ z, (shifted A i j z).det≠0
  · obtain ⟨z,hz⟩ := h
    let M := shifted A i j z
    refine ⟨M.det,1+z*(M⁻¹ i j),-(M⁻¹ i j),?_⟩
    intro x
    have e : shifted A i j x=shifted M i j (x-z) := by
      rw [show M=shifted A i j z from rfl,←shift_add,show z+(x-z)=x by ring]
    rw [e,shift_inv M (shift_skew A hA i j z) (isUnit_iff_ne_zero.mpr hz)]
    ring
  · refine ⟨0,0,0,fun x => ?_⟩
    exact (by simpa using not_ne_iff.mp (fun he => h ⟨x,he⟩))

private theorem fill_comm (A : Matrix α α F) {i j : α} (h : i≠j) (u v : α → F) :
    Matrix.updateCol (Matrix.updateCol A i u) j v=Matrix.updateCol (Matrix.updateCol A j v) i u := by
  ext r c
  by_cases e : c=i <;> by_cases f : c=j <;> simp_all [Matrix.updateCol_apply]

private theorem fill_keep (A : Matrix α α F) {i j : α} (h : i≠j) (u : α → F) :
    Matrix.updateCol (Matrix.updateCol A i u) j (Aᵀ j)=Matrix.updateCol A i u := by
  ext r c
  by_cases e : c=j
  · subst c
    simp [Matrix.updateCol_apply,h.symm]
  · simp [Matrix.updateCol_apply,e]

private theorem turn_columns (A : Matrix α α F) {i j : α} (h : i≠j) (x : F) :
    shifted A i j x = Matrix.updateCol (Matrix.updateCol A i (Aᵀ i + x • (-unitCol j))) j
      (Aᵀ j + x • unitCol i) := by
  ext r c
  simp only [shifted,turnAt,Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_two,Matrix.transpose_apply,
    turn,frame,pairIndex]
  by_cases hi : c=i <;> by_cases hj : c=j <;> by_cases ei : r=i <;> by_cases ej : r=j <;>
    simp_all [Matrix.updateCol_apply,unitCol,Pi.add_apply,Pi.smul_apply] <;> ring

private theorem fill_det (A : Matrix α α F) {i j : α} (h : i≠j) (u v : α → F) (x : F) :
    (Matrix.updateCol (Matrix.updateCol A i (Aᵀ i+x • u)) j (Aᵀ j+x • v)).det =
      A.det+x*((Matrix.updateCol A i u).det+(Matrix.updateCol A j v).det) +
        x^2*(Matrix.updateCol (Matrix.updateCol A i u) j v).det := by
  have keep (i : α) : A.updateCol i (Aᵀ i)=A := Matrix.updateCol_eq_self A i
  rw [Matrix.det_updateCol_add,Matrix.det_updateCol_smul,fill_keep _ h,
    Matrix.det_updateCol_add,Matrix.det_updateCol_smul,keep,
    fill_comm _ h (Aᵀ i+x • u) v,Matrix.det_updateCol_add,Matrix.det_updateCol_smul,fill_keep _ h.symm,
    fill_comm _ h.symm v u]
  ring

private theorem pair_equiv {i j : α} (hn : i≠j) :
    ∃ (e : Fin 2 ≃ {k : α // k=i ∨ k=j}), ∀ k, (e k).val=pairIndex i j k := by
  let f (k : Fin 2) : {l : α // l=i ∨ l=j} := ⟨pairIndex i j k,by fin_cases k <;> simp [pairIndex]⟩
  have h₁ : Function.Injective f := by
    intro u v h
    have h := congrArg Subtype.val h
    fin_cases u <;> fin_cases v <;> simp_all [f,pairIndex,ne_comm]
  have h₂ : Function.Surjective f := by
    rintro ⟨k,rfl|rfl⟩
    · exact ⟨0,by apply Subtype.ext; simp [f,pairIndex]⟩
    · exact ⟨1,by apply Subtype.ext; simp [f,pairIndex]⟩
  exact ⟨Equiv.ofBijective f ⟨h₁,h₂⟩,fun _ => rfl⟩

private theorem fill_delete (A : Matrix α α F) {i j : α} (h : i≠j) :
    (Matrix.updateCol (Matrix.updateCol A i (-unitCol j)) j (unitCol i)).det =
      principal A (fun k => ¬ (k=i ∨ k=j)) := by
  obtain ⟨e,he⟩ := pair_equiv h
  let P : α → Prop := fun k => k=i ∨ k=j
  let d : Fin 2 ⊕ {k // ¬P k} ≃ α := (Equiv.sumCongr e (Equiv.refl _)).trans (Equiv.sumCompl P)
  let B := Matrix.updateCol (Matrix.updateCol A i (-unitCol j)) j (unitCol i)
  let T := B.submatrix (fun k => d (.inl k)) (fun k => d (.inr k))
  have left (k : Fin 2) : d (.inl k)=pairIndex i j k := he k
  have right (k : {k // ¬P k}) : d (.inr k)=k.val := rfl
  have eq : B.submatrix d d = Matrix.fromBlocks (turn (1:F)) T 0
      (A.submatrix (fun k : {k // ¬P k} => k.val) (fun k : {k // ¬P k} => k.val)) := by
    ext (a|a) (b|b)
    · simp only [Matrix.submatrix_apply,left,Matrix.fromBlocks_apply₁₁]
      fin_cases a <;> fin_cases b <;> simp [B,pairIndex,turn,Matrix.updateCol_apply,h,h.symm,unitCol]
    · rfl
    · have p : a.val≠i ∧ a.val≠j := not_or.mp a.property
      simp only [Matrix.submatrix_apply,right,left,Matrix.fromBlocks_apply₂₁]
      fin_cases b <;> simp [B,pairIndex,Matrix.updateCol_apply,unitCol,h,h.symm,p.1,p.2]
    · have p : b.val≠i ∧ b.val≠j := not_or.mp b.property
      simp [B,Matrix.updateCol_apply,right,p.1,p.2]
  rw [show Matrix.det B=_ from (Matrix.det_submatrix_equiv_self d B).symm,eq,Matrix.det_fromBlocks_zero₂₁]
  norm_num [Matrix.det_fin_two,turn,principal] <;> rfl

private theorem shift_quad (A : Matrix α α F) {i j : α} (h : i≠j) :
    ∃ b : F, ∀ x, (shifted A i j x).det=A.det+b*x+principal A (fun k => ¬ (k=i∨k=j))*x^2 := by
  refine ⟨(Matrix.updateCol A i (-unitCol j)).det+(Matrix.updateCol A j (unitCol i)).det,fun x => ?_⟩
  rw [turn_columns A h,fill_det _ h,fill_delete A h]
  ring

private theorem shift_factors (A : Matrix α α F) (hA : skew A) {i j : α} (h : i≠j) :
    ∃ a b c : F, A.det=a*b^2 ∧ principal A (fun k => ¬(k=i∨k=j))=a*c^2 ∧
      ∀ x, (shifted A i j x).det=a*(b+c*x)^2 := by
  obtain ⟨a,b,c,ha⟩ := shift_square A hA i j
  obtain ⟨k,hk⟩ := shift_quad A h
  have e : ∀ x, A.det+k*x+principal A (fun k => ¬(k=i∨k=j))*x^2=a*(b+c*x)^2 :=
    fun x => (hk x).symm.trans (ha x)
  refine ⟨a,b,c,by simpa using e 0,?_,ha⟩
  linear_combination (e 1 + e (-1) - 2 * e 0) / 2

private theorem turn_entry (i j r c : α) (x : F) :
    turnAt i j x r c = (if r=i ∧ c=j then x else 0)-(if r=j ∧ c=i then x else 0) := by
  simp only [turnAt,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply,frame,pairIndex,turn]
  by_cases e : i=j
  · subst j
    by_cases hr : r=i <;> by_cases hc : c=i <;> simp [unitCol,hr,hc]
  · by_cases hi : r=i <;> by_cases hj : r=j <;> by_cases ei : c=i <;> by_cases ej : c=j <;>
      simp [unitCol,hi,hj,ei,ej,e,Ne.symm e]

private theorem pull_skew {T : Type*} (A : Matrix α α F) (hA : skew A) (u : T → α) :
    skew (A.submatrix u u) := by
  ext i j
  exact congrFun (congrFun hA (u i)) (u j)

private theorem delete_slice (A : Matrix α α F) (S : Finset α) {i j : α} (hi : i∈S) (hj : j∈S) :
    principal (A.submatrix (fun k : {k // k∈S} => k.val) (fun k : {k // k∈S} => k.val))
      (fun k => ¬ (k=(⟨i,hi⟩ : {k // k∈S}) ∨ k=(⟨j,hj⟩ : {k // k∈S}))) =
        principal A (fun k => k∈(S.erase i).erase j) := by
  let U := {k // k∈S}
  let ii : U := ⟨i,hi⟩
  let jj : U := ⟨j,hj⟩
  let V := {k : U // ¬(k=ii ∨ k=jj)}
  let W := {k : α // k∈(S.erase i).erase j}
  have f (k : V) : k.val.val∈(S.erase i).erase j := by
    have hn := not_or.mp k.property
    exact mem_erase.mpr ⟨fun e => hn.2 (Subtype.ext e),mem_erase.mpr ⟨fun e => hn.1 (Subtype.ext e),k.val.property⟩⟩
  have g (k : W) : k.val∈S := (mem_erase.mp (mem_erase.mp k.property).2).2
  have h (k : W) : ¬ (⟨k.val,g k⟩ = ii ∨ ⟨k.val,g k⟩ = jj) := by
    rintro (e|e)
    · exact (mem_erase.mp (mem_erase.mp k.property).2).1 (congrArg Subtype.val e)
    · exact (mem_erase.mp k.property).1 (congrArg Subtype.val e)
  let e : V ≃ W := ⟨fun k => ⟨k.val.val,f k⟩,fun k => ⟨⟨k.val,g k⟩,h k⟩,fun _ => rfl,fun _ => rfl⟩
  let B := A.submatrix (fun k : W => k.val) (fun k : W => k.val)
  unfold principal
  convert Matrix.det_submatrix_equiv_self e B using 1 <;> first | rfl | apply det_instances

private theorem shift_slice (A : Matrix α α F) (S : Finset α) (i j : α) (x : F) :
    let U := {k // k∈S}
    let B := A.submatrix (fun k : U => k.val) (fun k : U => k.val)
    (shifted A i j x).submatrix (fun k : U => k.val) (fun k : U => k.val) =
      if h : i∈S ∧ j∈S then shifted B ⟨i,h.1⟩ ⟨j,h.2⟩ x else B := by
  dsimp only
  by_cases h : i∈S ∧ j∈S
  · rw [dite_eq_left h]
    ext r c
    simp [shifted,turn_entry,Subtype.ext_iff]
  · rw [dite_eq_right h]
    ext r c
    have p : ¬ (r.val=i ∧ c.val=j) := fun e => h ⟨e.1 ▸ r.property,e.2 ▸ c.property⟩
    have q : ¬ (r.val=j ∧ c.val=i) := fun e => h ⟨e.2 ▸ c.property,e.1 ▸ r.property⟩
    simp [shifted,turn_entry,p,q]

end Update

section GlueValuation

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem determinant_min (A : Matrix α α K) (hA : skew A) {i j : α} (h : i≠j) :
    ∃ bad : ℚ, ∀ r : ℚ, r≠0 → r≠bad →
      level ((shifted A i j (scalar r)).det)=
        min (level A.det) (level (principal A (fun k => ¬ (k=i ∨ k=j)))) := by
  obtain ⟨a,b,c,ha,hb,hc⟩ := shift_factors A hA h
  obtain ⟨bad,good⟩ := affine_bad b c
  refine ⟨bad,fun r hr hs => ?_⟩
  rw [hc,ha,hb,mul_comm c (scalar r)]
  simp only [pow_two,level_mul,good r hr hs]
  by_cases e : level b≤level c
  · rw [min_eq_left e,min_eq_left]
    gcongr
  · have ee : level c≤level b := le_of_not_ge e
    rw [min_eq_right ee,min_eq_right]
    gcongr

private noncomputable def costOn (A : Matrix α α K) (S : Finset α) :=
  level (principal A (fun i => i∈S))

private theorem choose_glue (A : Matrix α α K) (hA : skew A) {i j : α} (h : i≠j) :
    ∃ B : Matrix α α K, skew B ∧ ∀ S : Finset α,
      costOn B S =
        if i∈S ∧ j∈S then min (costOn A S) (costOn A ((S.erase i).erase j)) else costOn A S := by
  classical
  have one (S : Finset α) : ∃ bad : ℚ, ∀ r : ℚ, r≠0 → r≠bad →
      costOn (shifted A i j (scalar r)) S =
        if i∈S ∧ j∈S then min (costOn A S) (costOn A ((S.erase i).erase j)) else costOn A S := by
    let B := A.submatrix (fun k : {k // k∈S} => k.val) (fun k : {k // k∈S} => k.val)
    by_cases hi : i∈S ∧ j∈S
    · have ne : (⟨i,hi.1⟩ : {k // k∈S}) ≠ ⟨j,hi.2⟩ := fun e => h (congrArg Subtype.val e)
      obtain ⟨bad,good⟩ := determinant_min B (pull_skew A hA Subtype.val) ne
      refine ⟨bad,fun r hr he => ?_⟩
      have e := shift_slice A S i j (scalar r)
      dsimp only at e
      rw [dite_eq_left hi] at e
      unfold costOn principal
      rw [if_pos hi,e]
      have t := good r hr he
      rw [delete_slice] at t
      unfold principal at t
      convert t using 2 <;> first | rfl | apply det_instances | exact congrArg level (det_instances ..)
    · refine ⟨0,fun r _ _ => ?_⟩
      have e := shift_slice A S i j (scalar r)
      dsimp only at e
      rw [dite_eq_right hi] at e
      simp only [costOn,principal,if_neg hi,e]
  choose bad hb using one
  obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset (insert 0 (Finset.univ.image bad))
  refine ⟨shifted A i j (scalar r),shift_skew A hA i j _,fun S => hb S r ?_ ?_⟩
  · exact fun h => hr (h ▸ mem_insert_self _ _)
  · exact fun h => hr (mem_insert_of_mem (mem_image.mpr ⟨S,mem_univ _,h.symm⟩))

private abbrev Link (α : Type*) := {p : α×α // p.1≠p.2}

private noncomputable def bestOn (A : Matrix α α K) (p : List (Link α)) (S : Finset α) : WithTop ℤ :=
  match p with
  | [] => costOn A S
  | x::p => if x.val.1∈S ∧ x.val.2∈S then
      min (bestOn A p S) (bestOn A p ((S.erase x.val.1).erase x.val.2)) else bestOn A p S

private theorem arbitrary_glue (A : Matrix α α K) (hA : skew A) (p : List (Link α)) :
    ∃ B : Matrix α α K, skew B ∧ ∀ S, costOn B S=bestOn A p S := by
  induction p with
  | nil => exact ⟨A,hA,fun _ => rfl⟩
  | cons e p ih =>
    obtain ⟨B,hB,good⟩ := ih
    obtain ⟨C,hC,eq⟩ := choose_glue B hB e.property
    refine ⟨C,hC,fun S => ?_⟩
    simp [eq,good,bestOn]

private def coveredBy (L : List (Link α)) (S T : Finset α) : Prop :=
  match L with
  | [] => S=T
  | e::L => coveredBy L S T ∨ e.val.1∈S ∧ e.val.2∈S ∧ coveredBy L ((S.erase e.val.1).erase e.val.2) T

private theorem covered_cost (A : Matrix α α K) (L : List (Link α)) {S T : Finset α}
    (h : coveredBy L S T) : bestOn A L S ≤ costOn A T := by
  induction L generalizing S with
  | nil => have e : S=T := h; subst T; exact le_rfl
  | cons e L ih =>
    rcases h with h|⟨h₁,h₂,h⟩
    · by_cases p : e.val.1∈S ∧ e.val.2∈S
      · simp only [bestOn,if_pos p]
        exact (min_le_left _ _).trans (ih h)
      · simpa only [bestOn,if_neg p] using ih h
    · simp only [bestOn,if_pos (show _ ∧ _ from ⟨h₁,h₂⟩)]
      exact (min_le_right _ _).trans (ih h)

private theorem covered_min (A : Matrix α α K) (L : List (Link α)) (S : Finset α) :
    ∃ T, coveredBy L S T ∧ bestOn A L S=costOn A T := by
  induction L generalizing S with
  | nil => exact ⟨S,rfl,rfl⟩
  | cons e L ih =>
    obtain ⟨P,hP,hcost⟩ := ih S
    by_cases p : e.val.1∈S ∧ e.val.2∈S
    · obtain ⟨Q,hQ,hq⟩ := ih ((S.erase e.val.1).erase e.val.2)
      by_cases hi : costOn A P ≤ costOn A Q
      · exact ⟨P,Or.inl hP,by simp [bestOn,p,hcost,hq,hi]⟩
      · exact ⟨Q,Or.inr ⟨p.1,p.2,hQ⟩,by
          simp [bestOn,p,hcost,hq,min_eq_right (le_of_not_ge hi)]⟩
    · exact ⟨P,Or.inl hP,by simp [bestOn,p,hcost]⟩

private theorem covered_refl (L : List (Link α)) (S : Finset α) : coveredBy L S S := by
  induction L with
  | nil => rfl
  | cons e L ih => exact Or.inl ih

private theorem covered_chain (L L' : List (Link α)) {S T U : Finset α}
    (h : coveredBy L S T) (h' : coveredBy L' T U) : coveredBy (L++L') S U := by
  induction L generalizing S with
  | nil => have e : S=T := h; exact e.symm ▸ h'
  | cons e L ih =>
    exact h.elim (fun h => Or.inl (ih h)) (fun ⟨a,b,h⟩ => Or.inr ⟨a,b,ih h⟩)

private theorem covered_one (L : List (Link α)) (S : Finset α) {e : Link α}
    (h : e∈L) (h₁ : e.val.1∈S) (h₂ : e.val.2∈S) :
    coveredBy L S ((S.erase e.val.1).erase e.val.2) := by
  induction L with
  | nil => simp at h
  | cons f L ih =>
    rcases List.mem_cons.mp h with rfl|q
    · exact Or.inr ⟨h₁,h₂,covered_refl L _⟩
    · exact Or.inl (ih q)

private theorem covered_extent (L : List (Link α)) {S T : Finset α} (h : coveredBy L S T) :
    T⊆S ∧ T.card % 2=S.card % 2 := by
  induction L generalizing S with
  | nil => have e : S=T := h; subst T; exact ⟨Subset.rfl,rfl⟩
  | cons f L ih =>
    rcases h with a|⟨a,b,h⟩
    · exact ih a
    · obtain ⟨ss,card⟩ := ih h
      have e₁ := card_erase_add_one a
      have e₂ := card_erase_add_one (mem_erase.mpr ⟨f.property.symm,b⟩)
      exact ⟨ss.trans ((erase_subset ..).trans (erase_subset ..)),by omega⟩

private theorem covered_invariant (L : List (Link α)) {S T : Finset α} (P : Finset α → Prop)
    (inv : ∀ e∈L, ∀ U, P U → e.val.1∈U → e.val.2∈U → P ((U.erase e.val.1).erase e.val.2))
    (steps : coveredBy L S T) (h : P S) : P T := by
  induction L generalizing S with
  | nil => have e : S=T := steps; exact e ▸ h
  | cons f L ih =>
    have inv' (e : Link α) (he : e∈L) := inv e (List.mem_cons_of_mem _ he)
    rcases steps with e|⟨a,b,e⟩
    · exact ih inv' e h
    · exact ih inv' e (inv f (List.mem_cons_self ..) S h a b)

private def layers (L : List (Link α)) : ℕ → List (Link α)
  | 0 => []
  | k+1 => L ++ layers L k

private theorem covered_realize (L : List (Link α)) {S T : Finset α}
    (N : ℕ) (hN : S.card≤N) (P : Finset α → Prop) (hP : P S)
    (ss : T⊆S) (par : S.card % 2=T.card % 2)
    (inv : ∀ e∈L, ∀ U, P U → e.val.1∈U → e.val.2∈U → P ((U.erase e.val.1).erase e.val.2))
    (step : ∀ U : Finset α, P U → T⊆U → U⊆S → U.card % 2=T.card % 2 → U≠T →
      ∃ e∈L, e.val.1∈U\T ∧ e.val.2∈U\T) :
    coveredBy (layers L N) S T := by
  have go (k : ℕ) : ∀ U : Finset α, U.card≤k → P U → T⊆U → U⊆S → U.card % 2=T.card % 2 →
      coveredBy (layers L k) U T := by
    induction k with
    | zero =>
      intro U hk _ hu _ _
      have e : T=U := eq_of_subset_of_card_le hu (by omega)
      exact e.symm
    | succ k ih =>
      intro U hu pu hT hS hP
      by_cases eq : U=T
      · subst U
        exact covered_refl _ _
      obtain ⟨e,hE,h₁,h₂⟩ := step U pu hT hS hP eq
      rw [mem_sdiff] at h₁ h₂
      let U' := (U.erase e.val.1).erase e.val.2
      have h₃ : e.val.2∈U.erase e.val.1 := mem_erase.mpr ⟨e.property.symm,h₂.1⟩
      have hc : U'.card+2=U.card := by
        have h1 := card_erase_add_one h₁.1
        have h2 := card_erase_add_one h₃
        change U'.card+1=(U.erase e.val.1).card at h2
        omega
      have hp : T⊆U' := by
        intro b hb
        exact mem_erase.mpr ⟨fun z => h₂.2 (z ▸ hb),mem_erase.mpr ⟨fun z => h₁.2 (z ▸ hb),hT hb⟩⟩
      have hU : U'⊆U := (erase_subset ..).trans (erase_subset ..)
      exact covered_chain L _ (covered_one L U hE h₁.1 h₂.1)
        (ih U' (by omega) (inv e hE U pu h₁.1 h₂.1) hp (hU.trans hS) (by omega))
  exact go N S hN hP ss Subset.rfl par

private theorem mem_layers (L : List (Link α)) (k : ℕ) (e : Link α) (h : e∈layers L k) : e∈L := by
  induction k with
  | zero => simp [layers] at h
  | succ k ih => exact (List.mem_append.mp h).elim id ih

end GlueValuation

section Data

variable {α β F : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Field F]

private theorem block_principal (A : β → Matrix α α F) (S : Finset (α×β)) :
    principal (Matrix.blockDiagonal A) (fun k => k∈S) =
      ∏ j, principal (A j) (fun i => (i,j)∈S) := by
  have eq : chooseRows (Matrix.blockDiagonal A) (fun k => k∈S) =
      Matrix.blockDiagonal (fun j => chooseRows (A j) (fun i => (i,j)∈S)) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases h : j=l
    · subst l
      simp [chooseRows,Matrix.one_apply]
    · simp [chooseRows,Matrix.blockDiagonal_apply_ne _ _ _ h,Matrix.one_apply,h]
  rw [←det_chooseRows,eq,Matrix.det_blockDiagonal]
  exact prod_congr rfl fun j _ => det_chooseRows _ _

private theorem principal_congr (A : Matrix α α F) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, P i ↔ Q i) : principal A P=principal A Q := by
  let e : Subtype P ≃ Subtype Q :=
    ⟨fun x => ⟨x.val,(h _).mp x.property⟩,fun x => ⟨x.val,(h _).mpr x.property⟩,fun _ => rfl,fun _ => rfl⟩
  exact Matrix.det_submatrix_equiv_self e (A.submatrix (fun i : Subtype Q => i.val) (fun i : Subtype Q => i.val))

private theorem skew_block (A : β → Matrix α α F) (hA : ∀ j, skew (A j)) :
    skew (Matrix.blockDiagonal A) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h : j=l
  · subst l
    simpa [skew] using congrFun (congrFun (hA j) i) k
  · simp [Matrix.blockDiagonal_apply_ne _ _ _ h,Matrix.blockDiagonal_apply_ne _ _ _ (Ne.symm h)]

private theorem skew_even_size [CharZero F] (A : Matrix α α F) (ha : skew A) (h : A.det≠0) :
    Fintype.card α % 2=0 := by
  have e : A.det=(-1:F)^Fintype.card α*A.det := by
    calc
      _ = Aᵀ.det := (Matrix.det_transpose _).symm
      _ = _ := by rw [ha,Matrix.det_neg]
  have w := (mul_right_cancel₀ h) (show (1:F)*A.det=(-1:F)^Fintype.card α*A.det by simpa only [one_mul] using e)
  by_contra! H
  have hd : Fintype.card α % 2=1 := by omega
  have t : Fintype.card α=2*(Fintype.card α/2)+1 := by omega
  rw [t,pow_add,pow_mul] at w
  norm_num at w

private theorem scale_skew (A : Matrix α α F) (ha : skew A) (f : α → F) :
    skew (fun i j => f i*A i j*f j) := by
  ext i j
  have e : A j i= -A i j := congrFun (congrFun ha i) j
  change f j*A j i*f i= -(f i*A i j*f j)
  rw [e]
  ring

end Data

universe u

private theorem skew_square {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∀ (T : Type u) [Fintype T] [DecidableEq T], Fintype.card T=n →
      ∀ A : Matrix T T F, skew A → ∃ r, A.det=r^2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T _ _ hn A ha
    classical
    by_cases hz : A.det=0
    · exact ⟨0,by simp [hz]⟩
    cases isEmpty_or_nonempty T with
    | inl h =>
      letI : IsEmpty T := h
      exact ⟨1,by rw [Matrix.det_isEmpty,one_pow]⟩
    | inr h =>
      letI : Nonempty T := h
      have hu := isUnit_iff_ne_zero.mpr hz
      have hv : ∃ i j, A⁻¹ i j≠0 := by
        by_contra! hh
        have eq : A⁻¹ = 0 := Matrix.ext hh
        have neq := Matrix.mul_nonsing_inv A hu
        rw [eq,Matrix.mul_zero] at neq
        exact zero_ne_one neq
      obtain ⟨i,j,hs⟩ := hv
      have ij : i≠j := by
        intro e
        subst j
        exact hs (skew_diag _ (inverse_skew A ha hu) i)
      let U := {k : T // ¬ (k=i∨k=j)}
      let D : Matrix U U F := A.submatrix Subtype.val Subtype.val
      have Dsmall : Fintype.card U < n := by
        obtain ⟨e,_⟩ := pair_equiv ij
        let d : Fin 2 ⊕ U ≃ T := (Equiv.sumCongr e (Equiv.refl U)).trans (Equiv.sumCompl _)
        have he := Fintype.card_congr d
        simp only [Fintype.card_sum,Fintype.card_fin,hn] at he
        omega
      obtain ⟨r,hr⟩ := ih (Fintype.card U) Dsmall U rfl D (pull_skew A ha Subtype.val)
      obtain ⟨c,hc⟩ := shift_quad A ij
      have Eq (x : F) : A.det+c*x+D.det*x^2=A.det*(1-x*(A⁻¹ i j))^2 :=
        (hc x).symm.trans (shift_inv A ha hu i j x)
      have dd : D.det=A.det*(A⁻¹ i j)^2 := by linear_combination (Eq 1 + Eq (-1))/2
      refine ⟨r/(A⁻¹ i j),?_⟩
      rw [div_pow,←hr,dd,mul_div_cancel_right₀ _ (pow_ne_zero _ hs)]

private theorem skew_order {T : Type u} [Fintype T] [DecidableEq T] (A : Matrix T T K)
    (ha : skew A) (hn : A.det≠0) : ∃ z : ℤ, order A.det (2*z) := by
  obtain ⟨r,hr⟩ := skew_square (Fintype.card T) T rfl A ha
  have rne : r≠0 := by intro e; simp [hr,e] at hn
  obtain ⟨z,hz⟩ := order_has rne
  refine ⟨z,?_⟩
  have eq : z+z=2*z := by omega
  rw [hr,pow_two,←eq]
  exact order_add_mul hz hz

section Network

private abbrev Terms (t n : ℕ) := Fin t ⊕ (Fin n×Bool)
private abbrev Places (t n h : ℕ) := Option (Terms t n)×Option (Fin h)
private abbrev Word (t : ℕ) := Fin t → Bool

variable {t n h : ℕ}

private def pin (own : Terms t n → Fin h) (e : Terms t n) : Places t n h :=
  (some e,some (own e))

private def hole (j : Option (Fin h)) : Places t n h := (none,j)

private def bits (x : Word t) (y : Word n) : Terms t n → Bool := Sum.elim x (fun p => y p.1)

private noncomputable def layout (own : Terms t n → Fin h) (x : Word t) (y : Word n)
    (ext : Option (Fin h) → Prop) : Finset (Places t n h) := by
  classical
  exact univ.filter (fun g => match g with
    | (some e,j) => j=some (own e) ∧ bits x y e=true
    | (none,j) => ext j)

private theorem pin_layout {own : Terms t n → Fin h} {x : Word t} {y : Word n}
    {ext : Option (Fin h) → Prop} (e : Terms t n) :
    pin own e ∈ layout own x y ext ↔ bits x y e = true := by
  simp [layout,pin,mem_filter]

private theorem hole_layout {own : Terms t n → Fin h} {x : Word t} {y : Word n}
    {ext : Option (Fin h) → Prop} (j : Option (Fin h)) :
    hole j ∈ layout own x y ext ↔ ext j := by simp only [layout,hole,mem_filter,mem_univ,true_and]

private noncomputable def rawMask (own : Terms t n → Fin h) (x : Word t) :=
  layout own x (fun _ => true) (fun j => j.isSome=true)

private noncomputable def mask (own : Terms t n → Fin h) (x : Word t) :=
  if (rawMask own x).card % 2=1 then insert (hole none) (rawMask own x) else rawMask own x

private theorem mask_even (own : Terms t n → Fin h) (x : Word t) : (mask own x).card % 2=0 := by
  have he : hole none ∉ rawMask own x := by simp [rawMask,hole_layout]
  unfold mask
  split
  · rw [card_insert_of_notMem he]
    omega
  · omega

private theorem pin_mask {own : Terms t n → Fin h} {x : Word t} (e : Terms t n) :
    pin own e∈mask own x ↔ bits x (fun _ => true) e=true := by
  have ne : pin own e≠hole none := by simp [pin,hole]
  unfold mask
  split <;> simp [rawMask,pin_layout,ne]

private theorem local_mask {own : Terms t n → Fin h} {x : Word t} (j : Fin h) :
    hole (some j)∈mask own x := by
  have he : hole (some j)∈rawMask own x := by simp [rawMask,hole_layout]
  unfold mask
  split
  · exact mem_insert_of_mem he
  · exact he

private theorem dummy_mask {own : Terms t n → Fin h} {x : Word t} :
    hole none∈mask own x ↔ (rawMask own x).card % 2=1 := by
  unfold mask
  have he : hole none ∉ rawMask own x := by simp [rawMask,hole_layout]
  split <;> simp [*,he]

private theorem pin_is_owned {own : Terms t n → Fin h} {x : Word t} {e : Terms t n}
    {j : Option (Fin h)} (he : (some e,j)∈mask own x) : j=some (own e) := by
  unfold mask at he
  split at he <;> simp_all [rawMask,layout,hole,pin,mem_filter]

private def localSites (own : Terms t n → Fin h) (x : Word t) (y : Word n) (j : Fin h) :=
  univ.filter (fun e : Terms t n => own e=j ∧ bits x y e=true)

private noncomputable def localUse (own : Terms t n → Fin h) (x : Word t) (y : Word n) (j : Fin h)
    (p : Option (Terms t n)) : Prop :=
  p.elim ((localSites own x y j).card % 2=1) (fun e => e∈localSites own x y j)

private noncomputable def remaining (own : Terms t n → Fin h) (x : Word t) (y : Word n) : Finset (Places t n h) :=
  layout own x y (fun j => j.elim False (fun q => localUse own x y q none))

private theorem block_remains {own : Terms t n → Fin h} {x : Word t} {y : Word n}
    (j : Fin h) (p : Option (Terms t n)) :
    (p,some j)∈remaining own x y ↔ localUse own x y j p := by
  classical
  cases p with
  | none => exact hole_layout (some j)
  | some p =>
    unfold remaining layout
    rw [mem_filter]
    simp only [mem_univ,true_and,localUse,localSites,Option.elim,mem_filter,Option.some.injEq]
    exact and_congr_left (fun _ => eq_comm)

private theorem dummy_absent {own : Terms t n → Fin h} {x : Word t} {y : Word n}
    (p : Option (Terms t n)) : (p,none)∉remaining own x y := by
  classical
  intro hp
  unfold remaining layout at hp
  have hp := (mem_filter.mp hp).2
  cases p with
  | none => exact hp
  | some p => exact Option.some_ne_none _ hp.1.symm

private def allowed (own : Terms t n → Fin h) (e : Link (Places t n h)) :=
  (∃ i : Fin n, e.val=(pin own (.inr (i,false)),pin own (.inr (i,true)))) ∨
    (e.val.1.1=none ∧ e.val.2.1=none)

private noncomputable def edges (own : Terms t n → Fin h) : List (Link (Places t n h)) := by
  classical
  exact (univ.filter (allowed own)).toList

private noncomputable def networkEdges (own : Terms t n → Fin h) :=
  layers (edges own) (Fintype.card (Places t n h))

private theorem mem_edges {own : Terms t n → Fin h} {e : Link (Places t n h)} :
    e∈edges own ↔ allowed own e := by simp [edges]

private def aligned (own : Terms t n → Fin h) (x : Word t) (S : Finset (Places t n h)) :=
  (∀ i, pin own (.inl i)∈S ↔ x i=true) ∧
  (∀ i : Fin n, pin own (.inr (i,false))∈S ↔ pin own (.inr (i,true))∈S)

private theorem mask_aligned (own : Terms t n → Fin h) (x : Word t) : aligned own x (mask own x) := by
  simp [aligned,pin_mask,bits]

private theorem delete_aligned {own : Terms t n → Fin h} {x : Word t} (S : Finset (Places t n h))
    (H : aligned own x S) (e : Link (Places t n h)) (he : allowed own e) :
    aligned own x ((S.erase e.val.1).erase e.val.2) := by
  rcases he with ⟨k,hk⟩|⟨a,b⟩
  · simp only [aligned,mem_erase,hk,Prod.fst,Prod.snd,pin,Prod.mk.injEq,Option.some.injEq,
      Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,Prod.mk.injEq]
    refine ⟨?_,?_⟩
    · simpa [pin] using H.1
    · intro i
      by_cases e : i=k
      · subst i
        simp
      · simpa [e,pin] using H.2 i
  · have n₁ (t : Terms t n) : pin own t≠e.val.1 := fun E => Option.some_ne_none _ ((congrArg Prod.fst E).trans a)
    have n₂ (t : Terms t n) : pin own t≠e.val.2 := fun E => Option.some_ne_none _ ((congrArg Prod.fst E).trans b)
    simpa [aligned,mem_erase,n₁,n₂] using H

private theorem aligned_covered {own : Terms t n → Fin h} {x : Word t} {S : Finset (Places t n h)}
    (H : coveredBy (networkEdges own) (mask own x) S) : aligned own x S :=
  covered_invariant _ _ (fun e he U h _ _ => delete_aligned U h e (mem_edges.mp (mem_layers _ _ _ he))) H
    (mask_aligned own x)

private theorem describe_covered {own : Terms t n → Fin h} {x : Word t} {S : Finset (Places t n h)}
    (H : coveredBy (networkEdges own) (mask own x) S) :
    ∃ y : Word n, S = layout own x y (fun j => hole j ∈ S) := by
  classical
  let y (i : Fin n) : Bool := decide (pin own (.inr (i,false))∈S)
  refine ⟨y,?_⟩
  have ha := aligned_covered H
  have hs := (covered_extent _ H).1
  ext ⟨e,j⟩
  cases e with
  | none =>
    change hole j∈S ↔ hole j∈layout own x y _
    exact (hole_layout (ext:=fun j => hole j∈S) j).symm
  | some e =>
    by_cases hj : j=some (own e)
    · subst j
      change pin own e∈S ↔ pin own e∈layout own x y _
      rw [pin_layout]
      rcases e with i|⟨i,d⟩
      · exact ha.1 i
      · cases d
        · simp [bits,y]
        · simpa [bits,y] using (ha.2 i).symm
    · have hn : (some e,j)∉S := fun h => hj (pin_is_owned (hs h))
      simp [hn,layout,hj,mem_filter]

private theorem layout_sub_mask (own : Terms t n → Fin h) (x : Word t) (y : Word n)
    (aux : Option (Fin h) → Prop) (ha : ¬aux none) : layout own x y aux ⊆ mask own x := by
  classical
  rintro ⟨e,j⟩ hg
  cases e with
  | some e =>
    have he : j=some (own e) ∧ bits x y e=true := by simpa only [layout,mem_filter,mem_univ,true_and] using hg
    obtain ⟨rfl,he⟩ := he
    apply (pin_mask e).mpr
    cases e <;> simpa [bits] using he
  | none =>
    have hj : aux j := (hole_layout j).mp hg
    cases j with
    | none => exact (ha hj).elim
    | some j => exact local_mask j

private theorem layout_advance (own : Terms t n → Fin h) (x : Word t) (y : Word n)
    (aux : Option (Fin h) → Prop) (ha : ¬aux none)
    (he : (layout own x y aux).card % 2=0) :
    coveredBy (networkEdges own) (mask own x) (layout own x y aux) := by
  classical
  refine covered_realize (edges own) _ (card_le_univ _) (aligned own x) (mask_aligned own x)
    (layout_sub_mask own x y aux ha) (by rw [he,mask_even])
    (fun e he U h _ _ => delete_aligned U h e (mem_edges.mp he)) ?_
  intro U hU hT hS hpar hNew
  let T := layout own x y aux
  by_cases p : ∃ e j, (some e,j)∈U\T
  · obtain ⟨e,j,hp⟩ := p
    rw [mem_sdiff] at hp
    have jOwn := pin_is_owned (hS hp.1)
    subst j
    rcases e with i|⟨i,d⟩
    · have hi := (hU.1 i).mp hp.1
      exact (hp.2 ((pin_layout (.inl i)).mpr hi)).elim
    · let L := pin own (.inr (i,false))
      let R := pin own (.inr (i,true))
      have different : L≠R := by simp [L,R,pin]
      let l : Link (Places t n h) := ⟨(L,R),different⟩
      refine ⟨l,mem_edges.mpr (Or.inl ⟨i,rfl⟩),?_,?_⟩
      all_goals rw [mem_sdiff]
      · cases d
        · exact hp
        · exact ⟨(hU.2 i).mpr hp.1,fun hL => hp.2 ((pin_layout (.inr (i,true))).mpr
            ((pin_layout (.inr (i,false))).mp hL))⟩
      · cases d
        · exact ⟨(hU.2 i).mp hp.1,fun hR => hp.2 ((pin_layout (.inr (i,false))).mpr
            ((pin_layout (.inr (i,true))).mp hR))⟩
        · exact hp
  · have cd : (U\T).card+T.card=U.card := card_sdiff_add_card_eq_card hT
    have neq : 0 < (U\T).card := by
      rw [card_pos]
      by_contra he
      have ep : U⊆T := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp he)
      exact hNew (Subset.antisymm ep hT)
    change U.card % 2=T.card % 2 at hpar
    have two : 1 < (U\T).card := by omega
    obtain ⟨i,hi⟩ := card_pos.mp neq
    have co := card_erase_add_one hi
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((U\T).erase i).card by omega)
    have hn : i≠j := ((mem_erase.mp hj).1).symm
    have hj := (mem_erase.mp hj).2
    have zeroish (k : Places t n h) (hk : k∈U\T) : k.1=none := by
      rcases k with ⟨e,j⟩
      cases e
      · rfl
      · exact (p ⟨_,_,hk⟩).elim
    let e : Link (Places t n h) := ⟨(i,j),hn⟩
    exact ⟨e,mem_edges.mpr (Or.inr ⟨zeroish i hi,zeroish j hj⟩),hi,hj⟩

private theorem card_use_for {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (q : Prop) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (univ.filter (fun p : Option α => p.elim q (fun i => i∈s))).card =
      s.card+(if q then 1 else 0) := by
  classical
  let F : α ↪ Option α := ⟨some,fun _ _ => Option.some.inj⟩
  have s0 : (none : Option α) ∉ s.map F := by simp [F]
  have m (a : α) : some a∈s.map F ↔ a∈s := by
    constructor
    · intro h
      obtain ⟨b,hb,he⟩ := mem_map.mp h
      have e : b=a := Option.some.inj he
      exact e ▸ hb
    · exact fun h => mem_map.mpr ⟨a,h,rfl⟩
  by_cases e : q
  · have eq : (univ.filter (fun p : Option α => p.elim q (fun i => i∈s))) = insert none (s.map F) := by
      ext j
      cases j <;> simp [e,m,s0]
    rw [eq,card_insert_of_notMem s0,card_map,if_pos e]
  · have eq : (univ.filter (fun p : Option α => p.elim q (fun i => i∈s))) = s.map F := by
      ext j
      cases j <;> simp [e,m,s0]
    rw [eq,card_map,if_neg e,add_zero]

private theorem fiber_count {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (S : Finset (α×β)) (b : β) :
    (S.filter (fun p => p.2=b)).card=(univ.filter (fun a => (a,b)∈S)).card := by
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp,hq⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_univ _,by simpa [←hq] using hp⟩
  · intro p hp q hq h
    exact Prod.ext h ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  · intro a ha
    exact ⟨(a,b),mem_filter.mpr ⟨(mem_filter.mp ha).2,rfl⟩,rfl⟩

private theorem remaining_even (own : Terms t n → Fin h) (x : Word t) (y : Word n) :
    (remaining own x y).card % 2=0 := by
  classical
  let S := remaining own x y
  have chain : S.card=∑ j : Option (Fin h),(S.filter (fun p => p.2=j)).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have mult (j : Option (Fin h)) : (S.filter (fun p => p.2=j)).card % 2=0 := by
    rw [fiber_count]
    cases j with
    | none => simp [S,dummy_absent]
    | some j =>
      simp only [S,block_remains,localUse,card_use_for]
      split <;> omega
  have ee : S.card=2*(∑ j : Option (Fin h),(S.filter (fun p => p.2=j)).card/2) := by
    rw [chain,mul_sum]
    exact sum_congr rfl fun j _ => by have p := mult j; omega
  change S.card % 2=0
  omega

private noncomputable def assembleBlocks (Q : Fin h → Matrix (Option (Terms t n)) (Option (Terms t n)) K) :
    Matrix (Places t n h) (Places t n h) K :=
  Matrix.blockDiagonal (fun j => j.elim 0 Q)

private theorem blocks_skew (Q : Fin h → Matrix (Option (Terms t n)) (Option (Terms t n)) K)
    (hQ : ∀ j, skew (Q j)) : skew (assembleBlocks Q) :=
  skew_block _ (fun j => by
    cases j with
    | none => simp [skew]
    | some j => exact hQ j)

private noncomputable def localMinor (A : Matrix (Option (Terms t n)) (Option (Terms t n)) K)
    (own : Terms t n → Fin h) (x : Word t) (y : Word n) (j : Fin h) :=
  @principal _ _ _ _ _ A (localUse own x y j) (fun p => Classical.propDecidable _)

private def tight (Q : Fin h → Matrix (Option (Terms t n)) (Option (Terms t n)) K)
    (own : Terms t n → Fin h) (x : Word t) (y : Word n) (z : Fin h → ℤ) :=
  ∀ j, order (localMinor (Q j) own x y j) (2*z j)

private theorem both_blocks (Q : Fin h → Matrix (Option (Terms t n)) (Option (Terms t n)) K)
    (S : Finset (Places t n h)) :
    principal (assembleBlocks Q) (fun g => g∈S) =
      principal 0 (fun p : Option (Terms t n) => (p,none)∈S) *
      ∏ j : Fin h, principal (Q j) (fun p => (p,some j)∈S) := by
  unfold assembleBlocks
  rw [block_principal,Fintype.prod_option]
  rfl

private theorem canon_blocks (Q : Fin h → Matrix (Option (Terms t n)) (Option (Terms t n)) K)
    (own : Terms t n → Fin h) (x : Word t) (y : Word n) :
    principal (assembleBlocks Q) (fun g => g∈remaining own x y) =
      ∏ j, localMinor (Q j) own x y j := by
  classical
  rw [both_blocks]
  have e₀ : principal (0 : Matrix (Option (Terms t n)) (Option (Terms t n)) K)
      (fun p => (p,none)∈remaining own x y)=1 := by
    unfold principal
    letI : Fintype {p : Option (Terms t n) // (p,none)∈remaining own x y} := Subtype.fintype _
    letI : IsEmpty {p : Option (Terms t n) // (p,none)∈remaining own x y} :=
      ⟨fun p => dummy_absent p.val p.property⟩
    exact Matrix.det_isEmpty
  rw [e₀,one_mul]
  apply prod_congr rfl
  intro j _
  exact principal_congr _ _ _ (block_remains j)

private theorem forced_shape (Q : Fin h → Matrix (Option (Terms t n)) (Option (Terms t n)) K)
    (hQ : ∀ j, skew (Q j)) (own : Terms t n → Fin h) (x : Word t) (S : Finset (Places t n h))
    (reached : coveredBy (networkEdges own) (mask own x) S)
    (hf : principal (assembleBlocks Q) (fun g => g∈S)≠0) :
    ∃ y, S=remaining own x y := by
  classical
  rw [both_blocks] at hf
  have absent (p : Option (Terms t n)) : (p,none)∉S := by
    intro he
    have eq : principal (0 : Matrix (Option (Terms t n)) (Option (Terms t n)) K) (fun p => (p,none)∈S)=0 := by
      unfold principal
      letI : Fintype {p : Option (Terms t n) // (p,none)∈S} := Subtype.fintype _
      exact Matrix.det_eq_zero_of_row_eq_zero ⟨p,he⟩ (fun _ => rfl)
    exact hf (by rw [eq,zero_mul])
  obtain ⟨y,rp⟩ := describe_covered reached
  have ph (j : Fin h) : hole (some j)∈S ↔ (localSites own x y j).card % 2=1 := by
    let P := fun p : Option (Terms t n) => (p,some j)∈S
    have ne : principal (Q j) P≠0 := fun he => hf (by
      rw [Finset.prod_eq_zero (Finset.mem_univ j) he,mul_zero])
    letI : Fintype (Subtype P) := Subtype.fintype P
    let B : Matrix (Subtype P) (Subtype P) K := (Q j).submatrix Subtype.val Subtype.val
    have even := skew_even_size B (pull_skew (Q j) (hQ j) Subtype.val) (show B.det≠0 from ne)
    rw [Fintype.card_subtype] at even
    have pp : ∀ p, P p ↔ p.elim (hole (some j)∈S) (fun e => e∈localSites own x y j) := by
      intro p
      cases p with
      | none => rfl
      | some p =>
        change (some p,some j)∈S ↔ p∈localSites own x y j
        conv_lhs => rw [rp]
        unfold layout localSites
        rw [mem_filter,mem_filter]
        simp only [mem_univ,true_and,Option.some.injEq]
        exact and_congr_left (fun _ => eq_comm)
    have cc : (Finset.univ.filter P) =
        univ.filter (fun p : Option (Terms t n) => p.elim (hole (some j)∈S) (fun e => e∈localSites own x y j)) := by
      ext p
      simp only [mem_filter,mem_univ,true_and,pp]
    rw [cc,card_use_for] at even
    by_cases h : hole (some j)∈S
    · rw [if_pos h] at even
      exact iff_of_true h (by omega)
    · rw [if_neg h] at even
      exact iff_of_false h (by omega)
  refine ⟨y,?_⟩
  conv_lhs => rw [rp]
  unfold remaining layout
  ext ⟨p,j⟩
  rw [mem_filter,mem_filter]
  simp only [mem_univ,true_and]
  cases p with
  | some p => rfl
  | none =>
    cases j with
    | none => exact (iff_false_intro (absent none))
    | some j => exact ph j

private theorem product_orders {ι : Type*} [DecidableEq ι] (f : ι → K) (g : ι → ℤ)
    (S : Finset ι) (h : ∀ i∈S,order (f i) (g i)) :
    order (∏ i∈S,f i) (∑ i∈S,g i) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty]; exact ⟨1,1,by simp,by simp,by simp⟩
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact order_add_mul (h i (mem_insert_self ..)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

private theorem local_packet (Q : Fin h → Matrix (Option (Terms t n)) (Option (Terms t n)) K)
    (own : Terms t n → Fin h) (x : Word t) (y : Word n) (z : Fin h → ℤ)
    (H : tight Q own x y z) :
    order (principal (assembleBlocks Q) (fun g => g∈remaining own x y)) (2*(∑ j,z j)) := by
  rw [canon_blocks,mul_sum]
  exact product_orders _ _ _ (fun j _ => H j)

private theorem network_minimum (Q : Fin h → Matrix (Option (Terms t n)) (Option (Terms t n)) K)
    (hQ : ∀ j, skew (Q j)) (own : Terms t n → Fin h) :
    ∃ B : Matrix (Places t n h) (Places t n h) K, skew B ∧ ∀ x,
      (∀ y z, tight Q own x y z → costOn B (mask own x) ≤ ↑(2*(∑ j,z j))) ∧
      (costOn B (mask own x)≠⊤ → ∃ y z, tight Q own x y z ∧ costOn B (mask own x)=↑(2*(∑ j,z j))) := by
  classical
  obtain ⟨B,hB,eq⟩ := arbitrary_glue (assembleBlocks Q) (blocks_skew Q hQ) (networkEdges own)
  refine ⟨B,hB,fun x => ⟨?_,?_⟩⟩
  · intro y z h
    have hr : coveredBy (networkEdges own) (mask own x) (remaining own x y) :=
      layout_advance own x y _ (by simp) (remaining_even own x y)
    rw [eq,←level_of_order (local_packet Q own x y z h)]
    exact covered_cost _ _ hr
  · intro hx
    obtain ⟨S,hs,cost⟩ := covered_min (assembleBlocks Q) (networkEdges own) (mask own x)
    rw [eq,cost] at hx
    have no : principal (assembleBlocks Q) (fun g => g∈S)≠0 := fun h => hx (by
      change level (principal (assembleBlocks Q) (fun g => g∈S))=_
      rw [h,level_zero])
    obtain ⟨y,rfl⟩ := forced_shape Q hQ own x S hs no
    rw [canon_blocks] at no
    have ord (j : Fin h) : ∃ z, order (localMinor (Q j) own x y j) (2*z) := by
      apply skew_order
      · exact pull_skew _ (hQ j) Subtype.val
      · exact Finset.prod_ne_zero_iff.mp no j (mem_univ _)
    choose z hz using ord
    exact ⟨y,z,hz,(eq _).trans (cost.trans (level_of_order (local_packet Q own x y z hz)))⟩

private def terminal (own : Terms t n → Fin h) : Option (Fin t) → Places t n h :=
  fun p => p.elim (hole none) (fun i => pin own (.inl i))

private theorem terminal_inj (own : Terms t n → Fin h) : Function.Injective (terminal own) := by
  intro p q e
  cases p <;> cases q <;> simp_all [terminal,pin,hole]

private def changed (x : Word t) := univ.filter (fun i => x i=true)

private def optSlice {α : Type*} [DecidableEq α] (S : Finset α) (p : Option α) : Prop :=
  p.elim (S.card % 2=1) (fun i => i∈S)

private noncomputable def pricedMinor {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix (Option α) (Option α) K) (S : Finset α) :=
  @principal _ _ _ _ _ A (optSlice S) (fun _ => Classical.propDecidable _)

private def boundaryUse (x : Word t) (p : Option (Fin t)) : Prop :=
  optSlice (changed x) p

private theorem raw_has (own : Terms t n → Fin h) (x : Word t) :
    (rawMask own x).card = (rawMask own (fun _ => false)).card + (changed x).card := by
  classical
  let f : Fin t ↪ Places t n h := ⟨terminal own ∘ some, (terminal_inj own).comp (Option.some_injective _)⟩
  have eq : rawMask own x = rawMask own (fun _ => false) ∪ (changed x).map f := by
    ext ⟨e,j⟩
    have z : (e,j)∈(changed x).map f ↔ ∃ i, x i=true ∧ (e,j) = pin own (.inl i) := by
      constructor
      · intro h
        obtain ⟨i,hi,he⟩ := mem_map.mp h
        exact ⟨i,(mem_filter.mp hi).2,he.symm⟩
      · rintro ⟨i,hi,he⟩
        exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,he.symm⟩
    rw [mem_union,z]
    cases e with
    | none =>
      change hole j∈rawMask own x ↔ hole j∈rawMask own (fun _ => false) ∨ _
      have E (x : Word t) : hole j∈rawMask own x ↔ j.isSome=true :=
        hole_layout (own:=own) (x:=x) (y:=fun _ => true) (ext:=fun j => j.isSome=true) j
      rw [E,E]
      simp [pin,hole]
    | some e =>
      cases e with
      | inl e =>
        unfold rawMask layout
        rw [mem_filter,mem_filter]
        simp only [mem_univ,true_and,bits,Sum.elim_inl,Bool.false_eq_true,and_false,false_or,
          pin,Prod.mk.injEq,Option.some.injEq,Sum.inl.injEq]
        constructor
        · intro hy
          exact ⟨e,hy.2,rfl,hy.1⟩
        · rintro ⟨i,hy,he,hj⟩
          subst i
          exact ⟨hj,hy⟩
      | inr e =>
        unfold rawMask layout
        rw [mem_filter,mem_filter]
        simp [bits,pin]
  have dj : Disjoint (rawMask own (fun _ => false)) ((changed x).map f) := by
    rw [disjoint_left]
    intro g hg hm
    obtain ⟨i,_,rfl⟩ := mem_map.mp hm
    change pin own (.inl i)∈layout own (fun _ => false) (fun _ => true) _ at hg
    exact Bool.false_ne_true ((pin_layout (.inl i)).mp hg)
  rw [eq,card_union_of_disjoint dj,card_map]

private theorem mask_difference (own : Terms t n → Fin h) (x : Word t) (g : Places t n h) :
    (g∈mask own x ↔ g∉mask own (fun _ => false)) ↔
      ∃ p : Option (Fin t), boundaryUse x p ∧ terminal own p=g := by
  classical
  rcases g with ⟨e,j⟩
  cases e with
  | none =>
    cases j with
    | none =>
      change (hole none∈mask own x ↔ hole none∉mask own (fun _ => false)) ↔
        ∃ p, boundaryUse x p ∧ terminal own p=hole none
      simp only [dummy_mask,raw_has own x]
      have r : (∃ p, boundaryUse x p ∧ terminal own p=hole none) ↔ (changed x).card % 2=1 := by
        constructor
        · rintro ⟨p,hp,he⟩
          have e : p=none := terminal_inj own he
          subst p
          exact hp
        · intro hp
          exact ⟨none,hp,rfl⟩
      rw [r]
      omega
    | some j =>
      have e : ∀ x, (none,some j)∈mask own x := fun _ => local_mask j
      have ne : ¬∃ p, boundaryUse x p ∧ terminal own p=(none,some j) := by
        rintro ⟨p,_,hp⟩
        cases p <;> simp [terminal,pin,hole] at hp
      simp [e,ne]
  | some e =>
    by_cases E : j=some (own e)
    · subst j
      change (pin own e∈mask own x ↔ pin own e∉mask own (fun _ => false)) ↔ _
      simp only [pin_mask]
      cases e with
      | inl i =>
        have r : (∃ p, boundaryUse x p ∧ terminal own p=pin own (.inl i)) ↔ x i=true := by
          constructor
          · rintro ⟨p,hp,he⟩
            have e : p=some i := terminal_inj own he
            subst p
            simpa [boundaryUse,optSlice,changed,mem_filter] using hp
          · intro hp
            exact ⟨some i,by simp [boundaryUse,optSlice,changed,hp,mem_filter],rfl⟩
        change ((x i=true) ↔ ¬ false=true) ↔
          ∃ p, boundaryUse x p ∧ terminal own p=pin own (.inl i)
        rw [r]
        simp
      | inr e =>
        have ne : ¬∃ p, boundaryUse x p ∧ terminal own p=pin own (.inr e) := by
          rintro ⟨p,_,hp⟩
          cases p <;> simp [terminal,pin,hole] at hp
        change (true=true ↔ ¬true=true) ↔ ∃ p, boundaryUse x p ∧ terminal own p=pin own (.inr e)
        exact iff_of_false (by simp) ne
    · have no (x : Word t) : (some e,j)∉mask own x := fun he => E (pin_is_owned he)
      simp only [no,not_false_eq_true,iff_true, false_iff]
      rintro ⟨p,_,hp⟩
      cases p with
      | none => simp [terminal,hole] at hp
      | some i =>
        simp only [terminal,Option.elim_some,pin,Prod.mk.injEq,Option.some.injEq] at hp
        exact E (hp.1 ▸ hp.2.symm)

set_option maxHeartbeats 500000 in
private theorem boundary_ratio (B : Matrix (Places t n h) (Places t n h) K) (hB : skew B)
    (own : Terms t n → Fin h) (hb : principal B (fun g => g∈mask own (fun _ => false))≠0) :
    ∃ A : Matrix (Option (Fin t)) (Option (Fin t)) K, skew A ∧ ∀ x : Word t,
      pricedMinor A (changed x) * principal B (fun g => g∈mask own (fun _ => false)) =
        principal B (fun g => g∈mask own x) := by
  classical
  let S := fun g : Places t n h => g∈mask own (fun _ => false)
  obtain ⟨Z,hZ,pivot⟩ := pivot_minors B hB S hb
  refine ⟨Z.submatrix (terminal own) (terminal own),pull_skew Z hZ _,fun x => ?_⟩
  let D := fun g : Places t n h => (g∈mask own x ↔ ¬S g)
  let P := boundaryUse x
  have hp (p : Subtype P) : D (terminal own p.val) := (mask_difference own x _).mpr ⟨p.val,p.property,rfl⟩
  let f : Subtype P → Subtype D := fun p => ⟨terminal own p.val,hp p⟩
  have hf : Function.Bijective f := ⟨fun p q h => Subtype.ext (terminal_inj own (congrArg Subtype.val h)),by
    intro g
    obtain ⟨p,hp,he⟩ := (mask_difference own x g.val).mp g.property
    exact ⟨⟨p,hp⟩,Subtype.ext he⟩⟩
  let e := Equiv.ofBijective f hf
  have eq : pricedMinor (Z.submatrix (terminal own) (terminal own)) (changed x)=principal Z D := by
    let R := Z.submatrix (fun g : Subtype D => g.val) (fun g : Subtype D => g.val)
    have he : (Z.submatrix (terminal own) (terminal own)).submatrix
        (fun p : Subtype P => p.val) (fun p : Subtype P => p.val)=R.submatrix e e := by
      ext i j
      rfl
    unfold pricedMinor principal
    change ((Z.submatrix (terminal own) (terminal own)).submatrix
      (fun p : Subtype P => p.val) (fun p : Subtype P => p.val)).det=R.det
    rw [he]
    exact Matrix.det_submatrix_equiv_self e R
  calc
    _ = principal Z D * principal B S := congrArg (fun v : K => v*principal B S) eq
    _ = _ := (pivot D).trans (principal_congr _ _ _ (fun g => by unfold D; tauto))

private theorem parity_diff {α : Type*} [DecidableEq α] {A B C : Finset α}
    (h : ∀ i, i∈C ↔ (i∈A ↔ i∉B)) : C.card % 2=(A.card+B.card)%2 := by
  have eq : C=(A\B)∪(B\A) := by
    ext i
    rw [mem_union,mem_sdiff,mem_sdiff,h]
    tauto
  have d : Disjoint (A\B) (B\A) := by
    rw [disjoint_left]
    intro i hi hj
    exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
  rw [eq,card_union_of_disjoint d]
  have hA := card_sdiff_add_card_inter A B
  have hB := card_sdiff_add_card_inter B A
  rw [inter_comm] at hB
  omega

private def alter {m : ℕ} (b d : Word m) : Word m := fun i => if d i then !(b i) else b i
private def delta {m : ℕ} (b x : Word m) : Word m := fun i => decide (b i≠x i)

private theorem alter_delta {m : ℕ} (b x : Word m) : alter b (delta b x)=x := by
  funext i
  cases h : b i <;> cases j : x i <;> simp [alter,delta,h,j]

private theorem delta_alter {m : ℕ} (b x : Word m) : delta b (alter b x)=x := by
  funext i
  cases h : b i <;> cases j : x i <;> simp [alter,delta,h,j]

private noncomputable def writtenSites (own : Terms t n → Fin h) (base : Terms t n → Bool) (x : Word t) (y : Word n) (j : Fin h) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun e => own e=j ∧ bits x y e≠base e)

private def writtenFit (Q : Fin h → Matrix (Option (Terms t n)) (Option (Terms t n)) K)
    (own : Terms t n → Fin h) (base : Terms t n → Bool) (x : Word t) (y : Word n) (z : Fin h → ℤ) :=
  ∀ j, order (pricedMinor (Q j) (writtenSites own base x y j)) (2*z j)

private theorem written_symm (own : Terms t n → Fin h) (base : Terms t n → Bool)
    (b x : Word t) (c y : Word n) (j : Fin h) (e : Terms t n) :
    e∈writtenSites own base (alter b x) (alter c y) j ↔
      (e∈localSites own x y j ↔ e∉writtenSites own base b c j) := by
  classical
  have eq : bits (alter b x) (alter c y) e = if bits x y e then !(bits b c e) else bits b c e := by
    cases e <;> rfl
  unfold writtenSites localSites
  rw [@Finset.mem_filter _ (fun p => own p=j ∧ bits (alter b x) (alter c y) p≠base p)
    (fun _ => Classical.propDecidable _) _ _,
    @Finset.mem_filter _ (fun p => own p=j ∧ bits b c p≠base p)
    (fun _ => Classical.propDecidable _) _ _,mem_filter]
  simp only [mem_univ,true_and,eq]
  by_cases o : own e=j
  · cases eb : bits b c e <;> cases ex : bits x y e <;> cases z : base e <;> simp [o,eb,ex,z]
  · simp [o]

private theorem normalize_network (Q : Fin h → Matrix (Option (Terms t n)) (Option (Terms t n)) K)
    (hQ : ∀ j, skew (Q j)) (own : Terms t n → Fin h) (base : Terms t n → Bool)
    (b : Word t) (c : Word n) (z₀ : Fin h → ℤ) (hF : writtenFit Q own base b c z₀) :
    ∃ M : Fin h → Matrix (Option (Terms t n)) (Option (Terms t n)) K, (∀ j, skew (M j)) ∧
      ∀ (x : Word t) (y : Word n) (z : Fin h → ℤ),
        tight M own x y z ↔ writtenFit Q own base (alter b x) (alter c y) (fun j => z j+z₀ j) := by
  classical
  have R (j : Fin h) : ∃ Z : Matrix (Option (Terms t n)) (Option (Terms t n)) K, skew Z ∧
      ∀ x y, localMinor Z own x y j * pricedMinor (Q j) (writtenSites own base b c j) =
        pricedMinor (Q j) (writtenSites own base (alter b x) (alter c y) j) := by
    let S := optSlice (writtenSites own base b c j)
    have p : principal (Q j) S≠0 := order_ne (hF j)
    obtain ⟨Z,hZ,pivot⟩ := pivot_minors (Q j) (hQ j) S p
    refine ⟨Z,hZ,fun x y => ?_⟩
    have q := pivot (localUse own x y j)
    unfold localMinor pricedMinor
    change principal Z (localUse own x y j)*principal (Q j) S = _
    rw [q]
    apply principal_congr
    intro k
    cases k with
    | some e => exact (written_symm own base b x c y j e).symm
    | none =>
      have p := parity_diff (written_symm own base b x c y j)
      dsimp [S,localUse,optSlice]
      omega
  choose M hM eq using R
  refine ⟨M,hM,fun x y z => ?_⟩
  constructor
  · intro p j
    have e := order_add_mul (p j) (hF j)
    rw [eq j x y,show 2*z j+2*z₀ j=2*(z j+z₀ j) by ring] at e
    exact e
  · intro p j
    have e := order_sub (p j) (hF j)
    have bs := order_ne (hF j)
    rw [←eq j x y,mul_div_cancel_right₀ _ bs,show 2*(z j+z₀ j)-2*z₀ j=2*z j by ring] at e
    exact e

private noncomputable def weighted {α : Type*} (A : Matrix α α K) (w : α → ℤ) :=
  Matrix.of fun i j => uniformizer^(w i)*A i j*uniformizer^(w j)

private theorem weighted_skew {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α K) (w : α → ℤ)
    (hA : skew A) : skew (weighted A w) := scale_skew A hA _

private theorem exp_prod {α : Type*} [DecidableEq α] (s : Finset α) (w : α→ℤ) :
    (∏ i∈s,uniformizer^(w i))=uniformizer^(∑ i∈s,w i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi,sum_insert hi,ih,zpow_add₀ uniformizer_ne]

private theorem weighted_det {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α K) (w : α → ℤ) :
    (weighted A w).det=uniformizer^(2*(∑ i,w i))*A.det := by
  let s : α → K := fun i => uniformizer^(w i)
  have eq : weighted A w = Matrix.diagonal s*A*Matrix.diagonal s := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    rfl
  rw [eq,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]
  simp only [s,exp_prod]
  calc
    _ = (uniformizer^(∑ i,w i)*uniformizer^(∑ i,w i))*A.det := by ring
    _ = _ := by rw [←zpow_add₀ uniformizer_ne,show (∑ i,w i)+(∑ i,w i)=2*(∑ i,w i) by ring]

private noncomputable def sliceWeight (own : Terms t n → Fin h) (x : Word t) (y : Word n)
    (w : Option (Terms t n) → ℤ) (j : Fin h) : ℤ := by
  classical
  exact ∑ i∈univ.filter (localUse own x y j), w i

private theorem weighted_local (A : Matrix (Option (Terms t n)) (Option (Terms t n)) K)
    (own : Terms t n → Fin h) (x : Word t) (y : Word n) (j : Fin h) (w : Option (Terms t n) → ℤ) :
    localMinor (weighted A w) own x y j =
      uniformizer^(2*sliceWeight own x y w j)*localMinor A own x y j := by
  classical
  let P := localUse own x y j
  letI : Fintype (Subtype P) := Subtype.fintype P
  have h := weighted_det (A.submatrix Subtype.val Subtype.val) (fun i : Subtype P => w i.val)
  have eq : (∑ i : Subtype P,w i.val)=sliceWeight own x y w j := by
    unfold sliceWeight
    refine Finset.sum_bij (fun (i : Subtype P) _ => i.val) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun i _ => mem_filter.mpr ⟨mem_univ _,i.property⟩
    · exact fun i _ k _ h => Subtype.ext h
    · intro i hi
      exact ⟨⟨i,(mem_filter.mp hi).2⟩,mem_univ _,rfl⟩
  rw [eq] at h
  exact h

private theorem weighted_tight (M : Fin h → Matrix (Option (Terms t n)) (Option (Terms t n)) K)
    (own : Terms t n → Fin h) (x : Word t) (y : Word n) (w : Option (Terms t n) → ℤ) (z : Fin h → ℤ) :
    tight M own x y z ↔ tight (fun j => weighted (M j) w) own x y (fun j => z j+sliceWeight own x y w j) := by
  constructor
  · intro p j
    rw [weighted_local,show 2*(z j+sliceWeight own x y w j)=2*sliceWeight own x y w j+2*z j by ring]
    exact order_add_mul (order_zpow _) (p j)
  · intro p j
    have e := p j
    rw [weighted_local] at e
    have e := order_sub e (order_zpow (2*sliceWeight own x y w j))
    rw [mul_comm, mul_div_cancel_right₀ _ (zpow_ne_zero _ uniformizer_ne),
      show 2*(z j+sliceWeight own x y w j)-2*sliceWeight own x y w j=2*z j by ring] at e
    exact e

private theorem weights_total (own : Terms t n → Fin h) (x : Word t) (y : Word n)
    (w : Option (Terms t n) → ℤ) (w0 : w none=0) :
    (∑ j,sliceWeight own x y w j) =
      ∑ e∈univ.filter (fun e => bits x y e=true), w (some e) := by
  classical
  have row (j : Fin h) : sliceWeight own x y w j = ∑ e∈localSites own x y j,w (some e) := by
    unfold sliceWeight
    rw [Finset.sum_filter,Fintype.sum_option]
    simp only [w0,ite_self,zero_add,localUse,Option.elim_some]
    have e : (univ.filter (fun e => e∈localSites own x y j)) = localSites own x y j := by
      ext e
      simp
    have h := Finset.sum_filter (s:=univ) (fun e => e∈localSites own x y j) (fun e => w (some e))
    rw [e] at h
    refine Eq.trans ?_ h.symm
    apply sum_congr rfl
    intro i _
    by_cases p : i∈localSites own x y j <;> simp [p]
  simp_rw [row]
  let s := (univ : Finset (Terms t n)).filter (fun e => bits x y e=true)
  have e (j : Fin h) : localSites own x y j=s.filter (fun e => own e=j) := by
    ext e
    simp [localSites,s,and_comm]
  simp_rw [e]
  exact Finset.sum_fiberwise s own _

private def charge (od : Fin t → ℤ) (nd : Fin n → ℤ) (a : Option (Terms t n)) : ℤ :=
  a.elim 0 (Sum.elim od (fun p => if p.2 then 0 else nd p.1))

private theorem charge_total (own : Terms t n → Fin h) (x : Word t) (y : Word n)
    (od : Fin t → ℤ) (nd : Fin n → ℤ) :
    (∑ j,sliceWeight own x y (charge od nd) j) =
      (∑ i, if x i then od i else 0)+(∑ j, if y j then nd j else 0) := by
  rw [weights_total own x y _ rfl,sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [charge,bits,Fintype.sum_bool] <;> apply sum_congr rfl <;> intro i _ <;>
    by_cases hi : x i=true <;> simp [hi]

private def price (offset : ℤ) (O : Fin t → Bool → ℤ) (I : Fin n → Bool → ℤ)
    (x : Word t) (y : Word n) (z : Fin h → ℤ) :=
  offset+(∑ j,z j)+(∑ i,O i (x i))+(∑ i,I i (y i))

private def bestPrice (Q : Fin h → Matrix (Option (Terms t n)) (Option (Terms t n)) K)
    (own : Terms t n → Fin h) (base : Terms t n → Bool)
    (offset : ℤ) (O : Fin t → Bool → ℤ) (I : Fin n → Bool → ℤ) (x : Word t) (m : ℤ) :=
  (∃ y z,writtenFit Q own base x y z ∧ price offset O I x y z=m) ∧
    ∀ y z,writtenFit Q own base x y z → m≤price offset O I x y z

set_option maxHeartbeats 1200000 in
private theorem priced_network (Q : Fin h → Matrix (Option (Terms t n)) (Option (Terms t n)) K)
    (hQ : ∀ j, skew (Q j)) (own : Terms t n → Fin h) (base : Terms t n → Bool)
    (offset : ℤ) (O : Fin t → Bool → ℤ) (I : Fin n → Bool → ℤ)
    (b : Word t) (c : Word n) (z₀ : Fin h → ℤ) (he : writtenFit Q own base b c z₀) :
    ∃ (v : ℤ) (A : Matrix (Option (Fin t)) (Option (Fin t)) K),
      bestPrice Q own base offset O I b v ∧ skew A ∧ ∀ x,
      let m := pricedMinor A (changed (delta b x))
      ((∃ y z, writtenFit Q own base x y z) ↔ m ≠ 0) ∧
        ∀ u, bestPrice Q own base offset O I x u ↔ order m (2*(u-v)) := by
  classical
  obtain ⟨M,hM,norm⟩ := normalize_network Q hQ own base b c z₀ he
  let p₀ := price offset O I b c z₀
  let w := charge (fun i => O i (!(b i))-O i (b i)) (fun i => I i (!(c i))-I i (c i))
  let W (x : Word t) (y : Word n) := sliceWeight own x y w
  let packs (x : Word t) (y : Word n) (z : Fin h → ℤ) := fun j => z j - W x y j+z₀ j
  let Qw := fun j => weighted (M j) w
  have packed (x : Word t) (y : Word n) (z : Fin h → ℤ) :
      tight Qw own x y z ↔ writtenFit Q own base (alter b x) (alter c y) (packs x y z) := by
    have eq : (fun j => z j - W x y j + W x y j)=z := by funext j; ring
    have p := weighted_tight M own x y w (fun j => z j-W x y j)
    change tight M own x y _ ↔ tight Qw own x y _ at p
    rw [eq] at p
    exact p.symm.trans (norm x y _)
  have psum (x : Word t) (y : Word n) (z : Fin h → ℤ) :
      price offset O I (alter b x) (alter c y) (packs x y z)=p₀+∑ j,z j := by
    have p := charge_total own x y (fun i => O i (!(b i))-O i (b i)) (fun i => I i (!(c i))-I i (c i))
    change (∑ j,W x y j)=_ at p
    have t (m : ℕ) (f : Fin m → Bool → ℤ) (a d : Word m) :
        (∑ i,f i (alter a d i))=(∑ i,f i (a i))+(∑ i,if d i then f i (!(a i))-f i (a i) else 0) := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hi : d i <;> simp [alter,hi]
    simp only [price,packs,p₀,sum_add_distrib,sum_sub_distrib,p,t]
    ring
  obtain ⟨N,hN,nm⟩ := network_minimum Qw (fun j => weighted_skew _ _ (hM j)) own
  let m (x : Word t) := costOn N (mask own (delta b x))
  have ingress (x : Word t) (y : Word n) (z : Fin h → ℤ) (hf : writtenFit Q own base x y z) :
      m x ≤ ↑(2*(price offset O I x y z-p₀)) := by
    let s := fun j => z j-z₀ j+W (delta b x) (delta c y) j
    have pack : packs (delta b x) (delta c y) s=z := by funext i; unfold packs s; ring
    have h : tight Qw own (delta b x) (delta c y) s := (packed ..).mpr (by simpa [alter_delta,pack] using hf)
    have p := psum (delta b x) (delta c y) s
    rw [alter_delta,alter_delta,pack] at p
    have lo := (nm (delta b x)).1 _ _ h
    unfold m
    rw [p,add_sub_cancel_left]
    exact lo
  have take (x : Word t) (hx : m x ≠ ⊤) :
      ∃ y z,writtenFit Q own base x y z ∧ m x = ↑(2*(price offset O I x y z-p₀)) := by
    obtain ⟨y,z,hz,ec⟩ := (nm (delta b x)).2 hx
    have h := (packed (delta b x) y z).mp hz
    have p := psum (delta b x) y z
    rw [alter_delta] at h p
    refine ⟨alter c y,packs (delta b x) y z,h,?_⟩
    rw [p,add_sub_cancel_left]
    exact ec
  have best_at (x : Word t) (v : ℤ) :
      bestPrice Q own base offset O I x v ↔ m x=↑(2*(v-p₀)) := by
    constructor
    · rintro ⟨⟨y,z,h,hp⟩,hq⟩
      have lo := ingress x y z h
      rw [hp] at lo
      have nz : m x≠⊤ := by
        intro e
        rw [e] at lo
        exact WithTop.not_top_le_coe _ lo
      obtain ⟨Y,Z,hh,ee⟩ := take x nz
      apply le_antisymm lo
      rw [ee,WithTop.coe_le_coe]
      have p := hq Y Z hh
      omega
    · intro h
      obtain ⟨Y,Z,hf,eq⟩ := take x (by rw [h]; exact WithTop.coe_ne_top)
      refine ⟨⟨Y,Z,hf,?_⟩,fun y z hf => ?_⟩
      · have e := WithTop.coe_inj.mp (eq.symm.trans h)
        omega
      · have p := ingress x y z hf
        rw [h,WithTop.coe_le_coe] at p
        omega
  have hb0 : delta b b=(fun _ => false) := by funext i; simp [delta]
  have hb : m b≠⊤ := by
    have p := ingress b c z₀ he
    intro e
    rw [e] at p
    exact WithTop.not_top_le_coe _ p
  obtain ⟨Y,Z,hBest,bb⟩ := take b hb
  let v := price offset O I b Y Z
  have bo : order (principal N (fun g => g∈mask own (fun _ => false))) (2*(v-p₀)) := by
    apply order_of_level
    change costOn N (mask own (fun _ => false))=_
    rw [←hb0]
    exact bb
  obtain ⟨A,hA,eq⟩ := boundary_ratio N hN own (order_ne bo)
  refine ⟨v,A,(best_at b v).2 bb,hA,fun x => ⟨?_,?_⟩⟩
  · have e := eq (delta b x)
    have nz : m x≠⊤ ↔ pricedMinor A (changed (delta b x))≠0 := by
      change (level (principal N (fun g => g∈mask own (delta b x)))≠⊤) ↔ _
      rw [level_ne_top,←e]
      exact ⟨fun h => (mul_ne_zero_iff.mp h).1,fun h => mul_ne_zero h (order_ne bo)⟩
    constructor
    · rintro ⟨y,z,h⟩
      have lo := ingress x y z h
      apply nz.mp
      intro p
      rw [p] at lo
      exact WithTop.not_top_le_coe _ lo
    · intro p
      obtain ⟨y,z,h,_⟩ := take x (nz.mpr p)
      exact ⟨y,z,h⟩
  · intro u
    have e := eq (delta b x)
    constructor
    · intro hu
      have el := order_of_level ((best_at x u).1 hu)
      change order (principal N (fun g => g∈mask own (delta b x))) _ at el
      have f := order_sub el bo
      rw [←e,mul_div_cancel_right₀ _ (order_ne bo),show 2*(u-p₀)-2*(v-p₀)=2*(u-v) by ring] at f
      exact f
    · intro hu
      have f := order_add_mul hu bo
      rw [e,show 2*(u-v)+2*(v-p₀)=2*(u-p₀) by ring] at f
      exact (best_at x u).2 (level_of_order f)

end Network

end PEqualNP.Outside.L_lib_2523_aux

set_option maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_2523 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let K := FractionRing (Polynomial ℚ)
  let inc := algebraMap (Polynomial ℚ) K
  let ord := fun (u : K) (v : Int) =>
  ∃ p q : Polynomial ℚ, p.eval 0 ≠ 0 ∧ q.eval 0 ≠ 0 ∧
    u * inc q = (inc Polynomial.X)^v * inc p
  ∀ t n h : Nat,
  let E := Fin t ⊕ (Fin n × Bool)
  ∀ (owner : E → Fin h) (base : E → Bool)
    (Q : Fin h → Matrix (Option E) (Option E) K) (offset : Int)
    (outCost : Fin t → Bool → Int) (inCost : Fin n → Bool → Int),
  (∀ j i k, Q j i k = -Q j k i) →
  let fits := fun (x : Fin t → Bool) (y : Fin n → Bool) (z : Fin h → Int) =>
    let bits := Sum.elim x (fun p : Fin n × Bool => y p.1)
    ∀ j : Fin h,
      let diff := Finset.univ.filter (fun p : E => owner p = j ∧ bits p ≠ base p)
      let use := fun a : Option E => a.elim (diff.card % 2 = 1) (fun p => p ∈ diff)
      ord (Matrix.det ((Q j).submatrix (fun i : {u // use u} => i.val)
        (fun i : {v // use v} => i.val))) (2*z j)
  let price := fun (x : Fin t → Bool) (y : Fin n → Bool) (z : Fin h → Int) =>
    offset + (∑ j, z j) + (∑ i : Fin t, outCost i (x i)) + ∑ i : Fin n, inCost i (y i)
  let best := fun (x : Fin t → Bool) (m : Int) =>
    (∃ y z, fits x y z ∧ price x y z = m) ∧ ∀ y z, fits x y z → m ≤ price x y z
  let minor := fun (b x : Fin t → Bool) (A : Matrix (Option (Fin t)) (Option (Fin t)) K) =>
    let diff := Finset.univ.filter (fun i : Fin t => x i ≠ b i)
    let use := fun a : Option (Fin t) => a.elim (diff.card % 2 = 1) (fun i => i ∈ diff)
    Matrix.det (A.submatrix (fun i : {u // use u} => i.val) (fun i : {v // use v} => i.val))
  (∃ x y z, fits x y z) →
    ∃ (b : Fin t → Bool) (v : Int) (A : Matrix (Option (Fin t)) (Option (Fin t)) K),
      best b v ∧ (∀ i j, A i j = -A j i) ∧ ∀ x,
        ((∃ y z, fits x y z) ↔ minor b x A ≠ 0) ∧
        ∀ m : Int, best x m ↔ ord (minor b x A) (2*(m-v)) := by
  intro K inc ord t n h E owner base Q offset outCost inCost hQ fits price best minor existsFit
  have skewQ (j : Fin h) : PEqualNP.Outside.L_lib_2523_aux.skew (Q j) := by
    ext i k
    exact hQ j k i
  obtain ⟨b,c,z₀,hF⟩ := existsFit
  have ef : ∀ x y z, fits x y z ↔ PEqualNP.Outside.L_lib_2523_aux.writtenFit Q owner base x y z := by
    intro x y z
    unfold fits PEqualNP.Outside.L_lib_2523_aux.writtenFit
    apply forall_congr'
    intro j
    change PEqualNP.Outside.L_lib_2523_aux.order _ (2*z j) ↔ PEqualNP.Outside.L_lib_2523_aux.order _ (2*z j)
    apply iff_of_eq
    apply congrArg (fun d => PEqualNP.Outside.L_lib_2523_aux.order d (2*z j))
    unfold PEqualNP.Outside.L_lib_2523_aux.pricedMinor PEqualNP.Outside.L_lib_2523_aux.principal
      PEqualNP.Outside.L_lib_2523_aux.writtenSites PEqualNP.Outside.L_lib_2523_aux.optSlice PEqualNP.Outside.L_lib_2523_aux.bits
    apply PEqualNP.Outside.L_lib_2523_aux.det_instances
  obtain ⟨v,A,hb,hA,contract⟩ :=
    PEqualNP.Outside.L_lib_2523_aux.priced_network Q skewQ owner base offset outCost inCost b c z₀ ((ef b c z₀).1 hF)
  have eBest (x : Fin t → Bool) (v : Int) :
      best x v ↔ PEqualNP.Outside.L_lib_2523_aux.bestPrice Q owner base offset outCost inCost x v := by
    constructor
    · rintro ⟨⟨y,z,h,p⟩,hr⟩
      exact ⟨⟨y,z,(ef x y z).mp h,p⟩,fun y z h => hr y z ((ef x y z).mpr h)⟩
    · rintro ⟨⟨y,z,h,p⟩,hr⟩
      exact ⟨⟨y,z,(ef x y z).mpr h,p⟩,fun y z h => hr y z ((ef x y z).mp h)⟩
  refine ⟨b,v,A,(eBest b v).2 hb,fun i j => congrFun (congrFun hA j) i,fun x => ?_⟩
  let diff := PEqualNP.Outside.L_lib_2523_aux.changed (PEqualNP.Outside.L_lib_2523_aux.delta b x)
  have eq :
      (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
       (Finset.univ.filter (fun i : Fin t => x i ≠ b i))) = diff := by
    ext i
    unfold diff PEqualNP.Outside.L_lib_2523_aux.changed PEqualNP.Outside.L_lib_2523_aux.delta
    rw [@Finset.mem_filter _ (fun i : Fin t => x i ≠ b i)
      (fun _ => Classical.propDecidable _) _ _,Finset.mem_filter]
    simp only [Finset.mem_univ,true_and,decide_eq_true_eq]
    exact ne_comm
  have readback : minor b x A = PEqualNP.Outside.L_lib_2523_aux.pricedMinor A diff := by
    refine Eq.trans ?_ (congrArg (PEqualNP.Outside.L_lib_2523_aux.pricedMinor A) eq)
    unfold minor PEqualNP.Outside.L_lib_2523_aux.pricedMinor PEqualNP.Outside.L_lib_2523_aux.principal
      PEqualNP.Outside.L_lib_2523_aux.optSlice
    apply PEqualNP.Outside.L_lib_2523_aux.det_instances
  obtain ⟨hFeasible,hBest⟩ := contract x
  constructor
  · rw [readback]
    exact (exists_congr (fun y => exists_congr (ef x y))).trans hFeasible
  · intro u
    rw [readback]
    exact (eBest x u).trans (hBest u)
