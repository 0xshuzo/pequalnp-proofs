import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_5060.Moments
abbrev J := Fin 21
def flag (i j : J) : Nat := if (j.val+21-i.val)%21 ∈ ([0,5,7,17,20] : List Nat) then 1 else 0
def entry (transpose : Bool) (i j : J) : Nat := if transpose then flag j i else flag i j
theorem degree : ∀ t,∀ p, (∑ l : J,entry t p l)=5 := by decide +kernel
theorem inner : ∀ t,∀ p q : J, (∑ l : J,entry t p l * entry t q l)=if p=q then 5 else 1 := by decide +kernel
def deg (t : Bool) (A : Finset J) (l : J) := ∑ p∈A,entry t p l
def flags (t : Bool) (A B : Finset J) := ∑ l∈B,deg t A l
theorem total (t : Bool) (A : Finset J) : (∑ l : J,deg t A l)=5*A.card := by
  unfold deg
  rw [Finset.sum_comm]
  simp [degree,Nat.mul_comm]
theorem squares (t : Bool) (A : Finset J) : (∑ l : J,deg t A l*deg t A l)=A.card*A.card+4*A.card := by
  have prod (l : J) : deg t A l * deg t A l =
      ∑ p∈A,∑ q∈A,entry t p l * entry t q l := by simp [deg,Finset.sum_mul,Finset.mul_sum]
  have sums (p : J) : (∑ l : J, ∑ q∈A, entry t p l * entry t q l) =
      ∑ q∈A, if p=q then 5 else 1 := by
    rw [Finset.sum_comm]; simp only [inner]
  have line (p : J) (h : p∈A) : (∑ q∈A, if p=q then 5 else 1) = A.card+4 := by
    have point (q : J) : (if p=q then 5 else 1) = 1+(if p=q then 4 else 0) := by split <;> simp_all
    simp only [point,Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
    simp [h,eq_comm]
  simp only [prod]
  rw [Finset.sum_comm]
  simp only [sums]
  calc
    _ = ∑ _p∈A, (A.card+4) := Finset.sum_congr rfl line
    _ = _ := by simp [Nat.mul_add,Nat.mul_comm]
theorem deg_le (t : Bool) (A : Finset J) (l : J) : deg t A l≤5 := by
  have le : deg t A l≤∑ p : J, entry t p l :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)
  have sw : ∀ (t : Bool) (p l : J), entry t p l=entry (!t) l p := by intro t p l; cases t <;> rfl
  simpa only [sw t _ l,degree] using le

theorem scalar : ∀ d q : Fin 6, (2*q.val+1)*d.val ≤ d.val*d.val+q.val*(q.val+1) := by decide +kernel
theorem partial (t : Bool) (A B : Finset J) (q : Fin 6) :
    (2*q.val+1)*flags t A B ≤ (∑ l∈B,deg t A l * deg t A l) + B.card*(q.val*(q.val+1)) := by
  have le := Finset.sum_le_sum (s:=B) (fun l _ => scalar (⟨deg t A l,by have := deg_le t A l; omega⟩ : Fin 6) q)
  simpa only [flags,←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul] using le

theorem split_moment (t : Bool) (A B : Finset J) (q r : Fin 6) :
  (2*q.val+1)*flags t A B + (2*r.val+1)*(5*A.card-flags t A B) ≤
    A.card*A.card+4*A.card+B.card*(q.val*(q.val+1))+(21-B.card)*(r.val*(r.val+1)) := by
  let R := Finset.univ \\ B
  have part (f : J → Nat) : (∑ l∈B,f l)+(∑ l∈R,f l)=∑l : J,f l := by
    rw [←Finset.sum_union Finset.disjoint_sdiff,Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have sum := part (deg t A)
  change flags t A B+flags t A R=∑ l : J,deg t A l at sum
  rw [total] at sum
  have sumSq:=part (fun l=>deg t A l*deg t A l)
  rw [squares] at sumSq
  have rc : R.card=21-B.card := by simp [R,Finset.card_sdiff_of_subset (Finset.subset_univ B)]
  have other : flags t A R=5*A.card-flags t A B := by omega
  have low := Nat.add_le_add (partial t A B q) (partial t A R r)
  rw [other,rc] at low
  omega
end PEqualNP.Outside.L_meta_5060.Moments
