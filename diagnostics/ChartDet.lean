import PEqualNP.Defs
namespace ChartDet
open Polynomial
theorem label (S : Finset ℕ) (small : S.card≤4) :
    ∃ f : Fin 4 → ℕ,∀a∈S,∃i,f i=a := by
  classical
  let e := Fintype.equivFin S
  let idx (a : S) : Fin 4 := ⟨(e a).val,lt_of_lt_of_le (e a).isLt (by simpa using small)⟩
  let pick (i : Fin 4) : ℕ := if h : ∃a:S,idx a=i then (Classical.choose h).val else 0
  refine ⟨pick,?_⟩
  intro a ha
  let v : S := ⟨a,ha⟩
  have z : ∃u:S,idx u=idx v := ⟨v,rfl⟩
  refine ⟨idx v,?_⟩
  change (if h : ∃u:S,idx u=idx v then (Classical.choose h).val else 0)=a
  rw [dif_pos z]
  have same : Classical.choose z=v := e.injective (Fin.ext (congrArg (fun w : Fin 4 => w.val) (Classical.choose_spec z)))
  exact congrArg Subtype.val same


abbrev Poly := ℝ[X]
noncomputable def mu (p : Poly) (x : ℝ) (n : ℕ) := ∑j∈p.support,((j:ℝ)^n*p.coeff j)*x^j

theorem recur (p : Poly) (sp : p.support.card≤4) (x : ℝ) :
  ∃ a b c d : ℕ, ∀ n : ℕ,
    mu p x (n+4) = ((a:ℝ)+b+c+d)*mu p x (n+3)
       -((a:ℝ)*b+a*c+a*d+(b:ℝ)*c+b*d+(c:ℝ)*d)*mu p x (n+2)
       +((a:ℝ)*b*c+a*b*d+a*c*d+(b:ℝ)*c*d)*mu p x (n+1)
       -(a:ℝ)*b*c*d*mu p x n := by
  classical
  obtain ⟨f,hf⟩ := label p.support sp
  refine ⟨f 0,f 1,f 2,f 3,?_⟩
  intro n
  let a : ℝ := f 0
  let b : ℝ := f 1
  let c : ℝ := f 2
  let d : ℝ := f 3
  change mu p x (n+4)=(a+b+c+d)*mu p x (n+3)-(a*b+a*c+a*d+b*c+b*d+c*d)*mu p x (n+2)+
    (a*b*c+a*b*d+a*c*d+b*c*d)*mu p x (n+1)-a*b*c*d*mu p x n
  unfold mu
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have zero : ((j:ℝ)-a)*(j-b)*(j-c)*(j-d)=0 := by
    obtain ⟨i,ri⟩ := hf j hj
    fin_cases i <;> simp [a,b,c,d,←ri]
  simp only [pow_add]
  linear_combination ((j:ℝ)^n*p.coeff j*x^j)*zero

def matrixAt (m : ℕ → ℝ) (base : ℕ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => m (base+i.val+j.val)

theorem recurrenceDet (m : ℕ → ℝ) (base : ℕ) {A B C D : ℝ}
    (rel : ∀ i : Fin 5,
      m (base+i.val+4) = A*m (base+i.val+3)-B*m (base+i.val+2)+C*m (base+i.val+1)-D*m (base+i.val)) :
    (matrixAt m base).det=0 := by
  let v : Fin 5 → ℝ := ![D,-C,B,-A,1]
  have nv : v≠0 := by
    intro eq
    have at4 := congrFun eq (4 : Fin 5)
    norm_num [v] at at4
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v,nv,?_⟩
  ext i
  change (∑ j : Fin 5, m (base+i.val+j.val)*v j)=0
  simp [Fin.sum_univ_succ,v]
  linear_combination rel i

theorem physical (p : Poly) (x : ℝ) (sp : p.support.card ≤ 4) (b : ℕ) :
    (matrixAt (mu p x) b).det=0 := by
  obtain ⟨a,c,e,f,h⟩ := recur p sp x
  exact recurrenceDet _ _ (fun i => h (b+i.val))

theorem ofLocalMoments (p : Poly) (x : ℝ) (sp : p.support.card ≤ 4)
    (b : ℕ) (m : ℕ → ℝ) (jets : ∀i : Fin 5, ∀j : Fin 5,
    m (b+i.val+j.val)=mu p x (b+i.val+j.val)) : (matrixAt m b).det=0 := by
  have same : matrixAt m b=matrixAt (mu p x) b := by ext i j;exact jets i j
  rw [same]
  exact physical p x sp b

def infty : Fin 9 → ℚ := ![(0/1:ℚ),(0/1:ℚ),(2/1:ℚ),(2/1:ℚ),(-8/3:ℚ),(200/27:ℚ),(-800/27:ℚ),(12320/81:ℚ),(-689920/729:ℚ)]
def inftyMatrix : Matrix (Fin 5) (Fin 5) ℚ := fun i j => infty ⟨i.val+j.val, by omega⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem inftyDet : inftyMatrix.det=(-1071104/9:ℚ) := by decide +kernel

def zero : Fin 9 → ℚ := ![(0/1:ℚ),(0/1:ℚ),(2/1:ℚ),(4/1:ℚ),(-8/3:ℚ),(160/27:ℚ),(-560/27:ℚ),(7840/81:ℚ),(-407680/729:ℚ)]
def zeroMatrix : Matrix (Fin 5) (Fin 5) ℚ := fun i j => zero ⟨i.val+j.val, by omega⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem zeroDet : zeroMatrix.det=(-2228224/9:ℚ) := by decide +kernel

end ChartDet
