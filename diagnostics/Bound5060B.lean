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
      ∑ p∈A,∑ q∈A,entry t p l * entry t q l := by
    simp only [deg,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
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
theorem on_subset (t : Bool) (A B : Finset J) (q : Fin 6) :
    (2*q.val+1)*flags t A B ≤ (∑ l∈B,deg t A l * deg t A l) + B.card*(q.val*(q.val+1)) := by
  have le := Finset.sum_le_sum (s:=B) (fun l _ => scalar (⟨deg t A l,by have := deg_le t A l; omega⟩ : Fin 6) q)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul] at le
  unfold flags
  rw [Finset.mul_sum]
  exact le

theorem split_moment (t : Bool) (A B : Finset J) (q r : Fin 6) :
  (2*q.val+1)*flags t A B + (2*r.val+1)*(5*A.card-flags t A B) ≤
    A.card*A.card+4*A.card+B.card*(q.val*(q.val+1))+(21-B.card)*(r.val*(r.val+1)) := by
  let R := Finset.univ \ B
  have part (f : J → Nat) : (∑ l∈B,f l)+(∑ l∈R,f l)=∑l : J,f l := by
    rw [←Finset.sum_union Finset.disjoint_sdiff,Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have sum := part (deg t A)
  change flags t A B+flags t A R=∑ l : J,deg t A l at sum
  rw [total] at sum
  have sumSq:=part (fun l=>deg t A l*deg t A l)
  rw [squares] at sumSq
  have rc : R.card=21-B.card := by simp [R,Finset.card_sdiff_of_subset (Finset.subset_univ B)]
  have other : flags t A R=5*A.card-flags t A B := by omega
  have low := Nat.add_le_add (on_subset t A B q) (on_subset t A R r)
  rw [other,rc] at low
  omega
end PEqualNP.Outside.L_meta_5060.Moments
namespace PEqualNP.Outside.L_meta_5060.Width
abbrev J := Fin 22
def row0 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def row1 : Array Nat := #[0,1,2,3,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5]
def row2 : Array Nat := #[0,2,3,4,5,6,7,8,9,10,10,10,10,10,10,10,10,10,10,10,10,10]
def row3 : Array Nat := #[0,3,4,6,7,8,9,10,11,12,13,14,15,15,15,15,15,15,15,15,15,15]
def row4 : Array Nat := #[0,4,5,7,9,10,12,13,14,15,16,17,18,19,20,20,20,20,20,20,20,20]
def row5 : Array Nat := #[0,5,6,8,10,12,14,15,17,18,20,21,22,23,24,25,25,25,25,25,25,25]
def row6 : Array Nat := #[0,5,7,9,12,14,16,18,19,21,22,24,25,26,28,30,30,30,30,30,30,30]
def row7 : Array Nat := #[0,5,8,10,13,15,18,21,22,23,25,27,28,30,31,33,34,35,35,35,35,35]
def row8 : Array Nat := #[0,5,9,11,14,17,19,22,24,26,28,30,32,33,35,36,38,39,40,40,40,40]
def row9 : Array Nat := #[0,5,10,12,15,18,21,23,26,28,30,33,36,37,38,40,42,43,45,45,45,45]
def row10 : Array Nat := #[0,5,10,13,16,20,22,25,28,30,33,35,38,40,42,44,46,47,49,50,50,50]
def row11 : Array Nat := #[0,5,10,14,17,21,24,27,30,33,35,38,40,43,45,47,50,51,53,55,55,55]
def row12 : Array Nat := #[0,5,10,15,18,22,25,28,32,36,38,40,43,46,48,51,53,55,57,60,60,60]
def row13 : Array Nat := #[0,5,10,15,19,23,26,30,33,37,40,43,46,49,52,54,57,59,61,64,65,65]
def row14 : Array Nat := #[0,5,10,15,20,24,28,31,35,38,42,45,48,52,56,58,60,63,65,68,70,70]
def row15 : Array Nat := #[0,5,10,15,20,25,30,33,36,40,44,47,51,54,58,61,64,67,69,72,75,75]
def row16 : Array Nat := #[0,5,10,15,20,25,30,34,38,42,46,50,53,57,60,64,67,70,73,76,80,80]
def row17 : Array Nat := #[0,5,10,15,20,25,30,35,39,43,47,51,55,59,63,67,70,74,77,80,84,85]
def row18 : Array Nat := #[0,5,10,15,20,25,30,35,40,45,49,53,57,61,65,69,73,77,81,84,88,90]
def row19 : Array Nat := #[0,5,10,15,20,25,30,35,40,45,50,55,60,64,68,72,76,80,84,88,92,95]
def row20 : Array Nat := #[0,5,10,15,20,25,30,35,40,45,50,55,60,65,70,75,80,84,88,92,96,100]
def row21 : Array Nat := #[0,5,10,15,20,25,30,35,40,45,50,55,60,65,70,75,80,85,90,95,100,105]
def table : Array (Array Nat) := #[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21]
def bound (a b : Nat) := (table[a]?.getD #[])[b]?.getD 0

def level (u v : Nat) : Fin 6 := ⟨min 5 (u/v), by have := Nat.min_le_left 5 (u/v); omega⟩
def momentOK (a b f : Nat) := let q := (level f b).val; let r := (level (5*a-f) (21-b)).val
  decide (f≤5*a ∧ 5*a-f ≤ 5*(21-b) ∧ (2*q+1)*f+(2*r+1)*(5*a-f) ≤
    a*a+4*a+b*(q*(q+1))+(21-b)*(r*(r+1)))
def necessary (a b f : Nat) := decide (f≤a*b) && momentOK a b f && momentOK b a f
def above (a : Nat) := (List.range 22).all fun b =>
  (List.range (106-(bound a b+1))).all fun k => !(necessary a b (bound a b+1+k))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling0 : above 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling1 : above 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling2 : above 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling3 : above 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling4 : above 4=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling5 : above 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling6 : above 6=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling7 : above 7=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling8 : above 8=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling9 : above 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling10 : above 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling11 : above 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling12 : above 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling13 : above 13=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling14 : above 14=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling15 : above 15=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling16 : above 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling17 : above 17=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling18 : above 18=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling19 : above 19=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling20 : above 20=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ceiling21 : above 21=true := by decide +kernel
theorem allAbove (a : J) : above a.val=true := by
  fin_cases a
  · exact ceiling0
  · exact ceiling1
  · exact ceiling2
  · exact ceiling3
  · exact ceiling4
  · exact ceiling5
  · exact ceiling6
  · exact ceiling7
  · exact ceiling8
  · exact ceiling9
  · exact ceiling10
  · exact ceiling11
  · exact ceiling12
  · exact ceiling13
  · exact ceiling14
  · exact ceiling15
  · exact ceiling16
  · exact ceiling17
  · exact ceiling18
  · exact ceiling19
  · exact ceiling20
  · exact ceiling21

theorem table_sound (a b f : Nat) (ha : a≤21) (hb : b≤21) (hf : f≤105)
    (n : necessary a b f=true) : f≤bound a b := by
  by_contra! h
  have x:=allAbove (⟨a,by omega⟩ : J)
  change above a=true at x
  have y:=List.all_eq_true.mp x b (List.mem_range.mpr (by omega))
  have z:=List.all_eq_true.mp y (f-(bound a b+1)) (List.mem_range.mpr (by omega))
  have eq : bound a b+1+(f-(bound a b+1))=f := by omega
  simp [eq,n] at z
end PEqualNP.Outside.L_meta_5060.Width

namespace PEqualNP.Outside.L_meta_5060.Moments
open PEqualNP.Outside.L_meta_5060.Width (bound momentOK necessary level table_sound)
theorem flip (t : Bool) (A B : Finset J) : flags t A B=flags (!t) B A := by
  unfold flags deg
  rw [Finset.sum_comm]
  cases t <;> rfl
theorem rectangle (t : Bool) (A B : Finset J) : flags t A B≤A.card*B.card := by
  have bound (l : J) : deg t A l≤A.card := by
    have one : ∀ t p l, entry t p l≤1 := by decide +kernel
    have le := Finset.sum_le_sum (s:=A) (fun p _ => one t p l)
    simpa [deg] using le
  have le := Finset.sum_le_sum (s:=B) (fun l _ => bound l)
  simpa [flags,Nat.mul_comm] using le
theorem degree_bound (t : Bool) (A B : Finset J) : flags t A B≤5*B.card := by
  have le := Finset.sum_le_sum (s:=B) (fun l _ => deg_le t A l)
  simpa [flags,Nat.mul_comm] using le
theorem allowed (t : Bool) (A B : Finset J) : momentOK A.card B.card (flags t A B)=true := by
  let R := Finset.univ \ B
  have sum : flags t A B+flags t A R=5*A.card := by
    unfold flags
    rw [←Finset.sum_union Finset.disjoint_sdiff,Finset.union_sdiff_of_subset (Finset.subset_univ _),total]
  have rc : R.card=21-B.card := by simp [R,Finset.card_sdiff_of_subset (Finset.subset_univ B)]
  have ub:=degree_bound t A R
  rw [rc] at ub
  apply decide_eq_true
  exact ⟨by omega,by omega,split_moment t A B _ _⟩
theorem actual_bound (t : Bool) (A B : Finset J) : flags t A B≤bound A.card B.card := by
  have ha : A.card≤21 := by simpa using Finset.card_le_univ A
  have hb : B.card≤21 := by simpa using Finset.card_le_univ B
  have cap:=degree_bound t A B
  apply table_sound _ _ _ ha hb (by omega)
  simp only [necessary,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨rectangle t A B,allowed t A B⟩,by rw [flip t A B]; exact allowed (!t) B A⟩
end PEqualNP.Outside.L_meta_5060.Moments
