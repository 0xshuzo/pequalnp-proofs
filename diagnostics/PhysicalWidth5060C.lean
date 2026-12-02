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
namespace PEqualNP.Outside.L_meta_5060.Width
def big (a b : Nat) := (5≤min a b ∧ 6≤max a b) ∨ (4≤min a b ∧ 14≤max a b)
instance (a b : Nat) : Decidable (big a b) := by unfold big; infer_instance
def one (a : Nat) := if a=1 then 1 else 0
def linePure (a b : Nat) := if a=0 then b else 0
def charge (a b c d : Nat) :=
  let p:=a+c
  let l:=b+d
  let f:=bound a d + bound b c
  let sp:=one a + one c
  let sl:=one b + one d
  let pl:=linePure a b + linePure c d
  decide (20*f+17*sp+18*sl+pl+2*p*l ≤ 30*p+29*l ∧
          25*f+15*sp+26*sl+2*p*l ≤ 36*p+34*l)
def slices (a : Nat) := (List.range 22).all fun b =>
  (List.range (22-a)).all fun c => (List.range (22-b)).all fun d =>
    decide (big (a+b) (c+d)) || charge a b c d
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part0 : slices 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part1 : slices 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part2 : slices 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part3 : slices 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part4 : slices 4=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part5 : slices 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part6 : slices 6=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part7 : slices 7=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part8 : slices 8=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part9 : slices 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part10 : slices 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part11 : slices 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part12 : slices 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part13 : slices 13=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part14 : slices 14=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part15 : slices 15=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part16 : slices 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part17 : slices 17=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part18 : slices 18=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part19 : slices 19=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part20 : slices 20=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part21 : slices 21=true := by decide +kernel
theorem allSlices (a : J) : slices a.val=true := by
  fin_cases a
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7
  · exact part8
  · exact part9
  · exact part10
  · exact part11
  · exact part12
  · exact part13
  · exact part14
  · exact part15
  · exact part16
  · exact part17
  · exact part18
  · exact part19
  · exact part20
  · exact part21

theorem gate_duals (a b c d : Nat) (p : a+c≤21) (l : b+d≤21) (narrow : ¬big (a+b) (c+d)) :
    charge a b c d=true := by
  have x := allSlices (⟨a,by omega⟩ : J)
  change slices a=true at x
  have y:=List.all_eq_true.mp x b (List.mem_range.mpr (by omega))
  have z:=List.all_eq_true.mp y c (List.mem_range.mpr (by omega))
  have proof:=List.all_eq_true.mp z d (List.mem_range.mpr (by omega))
  simpa [narrow] using proof

def okay (x y : Nat) :=
  let need:=105+(x*y-bound x y)
  decide (30*(42+x)+29*(42+y) < 20*105+17*21+18*21+21+2*need ∨
    36*(42+x)+34*(42+y) < 25*105+15*21+26*21+2*need)
theorem conflict : ∀ x y : J, x≤y → okay x.val y.val=true := by decide +kernel
end PEqualNP.Outside.L_meta_5060.Width

namespace PEqualNP.Outside.L_meta_5060.Width
/-- In an arbitrary gate order, the two local inequalities yield a wide gate once the
singleton, pure, reader, birth and mixed-overlap counts have been supplied. -/
theorem wide_of_totals {I : Type*} [Fintype I] (a b c d : I → Nat)
    (x y : J) (xy : x≤y)
    (pbound : ∀ i, a i+c i≤21) (lbound : ∀ i,b i+d i≤21)
    (sp : 21≤∑ i : I, (one (a i)+one (c i))) (sl : 21≤∑ i : I, (one (b i)+one (d i)))
    (pureL : 21≤∑ i : I, (linePure (a i) (b i)+linePure (c i) (d i)))
    (cover : 105≤∑ i : I, (bound (a i) (d i)+bound (b i) (c i)))
    (overlap : 105+(x.val*y.val-bound x.val y.val)≤∑ i,(a i+c i)*(b i+d i))
    (pointReads : (∑ i : I, (a i+c i))≤42+x.val) (lineReads : (∑ i : I, (b i+d i))≤42+y.val) :
    ∃ i,big (a i+b i) (c i+d i) := by
  classical
  by_contra! no
  let f (i : I) := bound (a i) (d i)+bound (b i) (c i)
  let u (i : I) := a i+c i
  let v (i : I) := b i+d i
  let s (i : I) := one (a i)+one (c i)
  let t (i : I) := one (b i)+one (d i)
  let pl (i : I) := linePure (a i) (b i)+linePure (c i) (d i)
  have both (i : I) : 20*f i+17*s i+18*t i+pl i+2*(u i*v i) ≤ 30*u i+29*v i ∧
      25*f i+15*s i+26*t i+2*(u i*v i) ≤ 36*u i+34*v i := by
    have le:=of_decide_eq_true (gate_duals (a i) (b i) (c i) (d i) (pbound i) (lbound i) (no i))
    simpa only [f,u,v,s,t,pl,Nat.mul_assoc] using le
  have first:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (both i).1)
  have second:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (both i).2)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at first second
  change 21≤∑ i,s i at sp
  change 21≤∑ i,t i at sl
  change 21≤∑ i,pl i at pureL
  change 105≤∑ i,f i at cover
  change 105+(x.val*y.val-bound x.val y.val)≤∑ i,u i*v i at overlap
  change (∑ i,u i)≤42+x.val at pointReads
  change (∑ i,v i)≤42+y.val at lineReads
  have clash:=of_decide_eq_true (conflict x y xy)
  change 30*(42+x.val)+29*(42+y.val) < 20*105+17*21+18*21+21+2*(105+(x.val*y.val-bound x.val y.val)) ∨
    36*(42+x.val)+34*(42+y.val) < 25*105+15*21+26*21+2*(105+(x.val*y.val-bound x.val y.val)) at clash
  omega
end PEqualNP.Outside.L_meta_5060.Width

namespace PEqualNP.Outside.L_meta_8528.Donor

open PEqualNP.AndCount AndCountCircuit
open scoped BigOperators

abbrev V := Fin 42

def rel (v w : V) : Prop :=
  v.val < 21 ∧ 21 ≤ w.val ∧ (w.val + 21 - v.val) % 21 ∈ ([0,5,7,17,20] : List ℕ)

def plane : SimpleGraph V := SimpleGraph.fromRel rel

def adjDec (v w : V) : Decidable (plane.Adj v w) := by
  change Decidable (v ≠ w ∧ (rel v w ∨ rel w v))
  unfold rel
  infer_instance

def color (v : V) : Bool := decide (v.val < 21)

def part (b : Bool) : Finset V := Finset.univ.filter fun v => color v = b

def neighbors (v : V) : Finset V :=
  @Finset.filter V (plane.Adj v) (adjDec v) Finset.univ

lemma mem_neighbors {v w : V} : w ∈ neighbors v ↔ plane.Adj v w := by
  simp [neighbors]

lemma mem_part {b : Bool} {v : V} : v ∈ part b ↔ color v = b := by
  simp [part]

lemma part_card (b : Bool) : (part b).card = 21 := by
  cases b <;> decide

def neighborTable (v : V) : Finset V :=
  let f (d : ℕ) : V :=
    if v.val < 21 then Fin.ofNat 42 (21 + (v.val + d) % 21)
    else Fin.ofNat 42 ((v.val + 21 - d) % 21)
  {f 0, f 5, f 7, f 17, f 20}

lemma neighbors_table : ∀ v, neighbors v = neighborTable v := by decide +kernel

lemma table_degree : ∀ v, (neighborTable v).card = 5 := by decide +kernel

lemma degree (v : V) : (neighbors v).card = 5 := by
  rw [neighbors_table, table_degree]

lemma cross {v w : V} (edge : plane.Adj v w) : color v ≠ color w := by
  change v ≠ w ∧ (rel v w ∨ rel w v) at edge
  rcases edge.2 with e | e <;> simp [color, e.1, Nat.not_lt.mpr e.2.1]

lemma table_intersection : ∀ v w : V, v ≠ w →
    (neighborTable v ∩ neighborTable w).card = if color v = color w then 1 else 0 := by
  decide +kernel

lemma intersections (v w : V) (ne : v ≠ w) : (neighbors v ∩ neighbors w).card ≤ 1 := by
  rw [neighbors_table, neighbors_table, table_intersection v w ne]
  split <;> decide

lemma common_same (v w : V) (ne : v ≠ w) (col : color v = color w) :
    (neighbors v ∩ neighbors w).Nonempty := by
  apply Finset.card_pos.mp
  rw [neighbors_table, neighbors_table, table_intersection v w ne, ite_eq_left col]
  decide

lemma unique_common {v w a b : V} (vw : v ≠ w)
    (va : plane.Adj v a) (wa : plane.Adj w a)
    (vb : plane.Adj v b) (wb : plane.Adj w b) : a = b :=
  Finset.card_le_one.mp (intersections v w vw) a
    (Finset.mem_inter.mpr ⟨mem_neighbors.mpr va, mem_neighbors.mpr wa⟩) b
    (Finset.mem_inter.mpr ⟨mem_neighbors.mpr vb, mem_neighbors.mpr wb⟩)

lemma has_neighbor (v : V) : ∃ w, plane.Adj v w := by
  have h : 0 < (neighbors v).card := by rw [degree]; decide
  obtain ⟨w, hw⟩ := Finset.card_pos.mp h
  exact ⟨w, mem_neighbors.mp hw⟩

lemma avoids (v : V) (T : Finset V) (hcard : T.card ≤ 4) (hv : v ∉ T) :
    ∃ w, plane.Adj v w ∧ ∀ t ∈ T, ¬ plane.Adj t w := by
  classical
  by_contra! h
  have sub : neighbors v ⊆ T.biUnion (fun t => neighbors v ∩ neighbors t) := by
    intro w hw
    obtain ⟨t, ht, he⟩ := h w (mem_neighbors.mp hw)
    exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_inter.mpr ⟨hw, mem_neighbors.mpr he⟩⟩
  have bound : (neighbors v).card ≤ ∑ t ∈ T, (neighbors v ∩ neighbors t).card :=
    (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have cap : (∑ t ∈ T, (neighbors v ∩ neighbors t).card) ≤ ∑ _t ∈ T, 1 :=
    Finset.sum_le_sum fun t ht => intersections v t (fun eq => hv (eq ▸ ht))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at cap
  rw [degree] at bound
  omega

def Independent (U : Finset V) : Prop :=
  ∀ v ∈ U, ∀ w ∈ U, ¬ plane.Adj v w

lemma independent_parts {A B : Finset V} {b : Bool}
    (hA : ∀ a ∈ A, color a = b) (hB : ∀ a ∈ B, color a ≠ b)
    (no : ∀ a ∈ A, ∀ w ∈ B, ¬ plane.Adj a w) : Independent (A ∪ B) := by
  intro v hv w hw e
  rcases Finset.mem_union.mp hv with hv | hv <;> rcases Finset.mem_union.mp hw with hw | hw
  · exact cross e ((hA v hv).trans (hA w hw).symm)
  · exact no v hv w hw e
  · exact no w hw v hv e.symm
  · exact cross e ((Bool.eq_not_of_ne (hB v hv)).trans (Bool.eq_not_of_ne (hB w hw)).symm)

abbrev Slot (C : AndCountCircuit 42) := Fin C.size × Bool

def other {C : AndCountCircuit 42} (s : Slot C) : Slot C := (s.1, !s.2)

lemma other_other {C : AndCountCircuit 42} (s : Slot C) : other (other s) = s := by
  rcases s with ⟨i, b⟩
  cases b <;> rfl

lemma other_ne {C : AndCountCircuit 42} (s : Slot C) : other s ≠ s := by
  rcases s with ⟨i, b⟩
  cases b <;> simp [other]

lemma other_inj {C : AndCountCircuit 42} {s t : Slot C} (h : other s = other t) : s = t := by
  simpa only [other_other] using congrArg other h

lemma other_of_gate {C : AndCountCircuit 42} {s t : Slot C}
    (h : s.1 = t.1) (ne : s ≠ t) : other s = t := by
  rcases s with ⟨i, b⟩
  rcases t with ⟨j, d⟩
  change i = j at h
  subst j
  cases b <;> cases d <;> first | rfl | exact (ne rfl).elim

def raw (C : AndCountCircuit 42) (s : Slot C) : Finset V :=
  if s.2 then C.rightVars s.1 else C.leftVars s.1

def positions (C : AndCountCircuit 42) (v : V) : Finset (Slot C) :=
  Finset.univ.filter fun s => v ∈ raw C s

lemma mem_positions {C : AndCountCircuit 42} {v : V} {s : Slot C} :
    s ∈ positions C v ↔ v ∈ raw C s := by simp [positions]

noncomputable def readCount (C : AndCountCircuit 42) (v : V) : ℕ :=
  {i : Fin C.size | v ∈ C.leftVars i ∨ v ∈ C.rightVars i}.ncard

lemma positions_card (C : AndCountCircuit 42) (hd : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (v : V) : (positions C v).card = readCount C v := by
  let gates : Finset (Fin C.size) :=
    Finset.univ.filter fun i => v ∈ C.leftVars i ∨ v ∈ C.rightVars i
  have img : (positions C v).image Prod.fst = gates := by
    ext i
    simp only [gates, Finset.mem_image, mem_positions, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j,b⟩,hj,rfl⟩
      cases b <;> simp_all [raw]
    · rintro (h | h)
      · exact ⟨(i,false), h, rfl⟩
      · exact ⟨(i,true), h, rfl⟩
  have inj : Set.InjOn Prod.fst (positions C v : Set (Slot C)) := by
    rintro ⟨i,b⟩ hi ⟨j,d⟩ hj eq
    change i = j at eq
    subst j
    have h₁ := mem_positions.mp (Finset.mem_coe.mp hi)
    have h₂ := mem_positions.mp (Finset.mem_coe.mp hj)
    have no {a : V} : a ∈ C.leftVars i → a ∉ C.rightVars i :=
      fun ha => Finset.disjoint_left.mp (hd i) ha
    cases b <;> cases d <;> first | rfl | exact (by simp [raw] at h₁ h₂; tauto)
  rw [← Finset.card_image_of_injOn inj, img]
  have eq : (gates : Set (Fin C.size)) = {i | v ∈ C.leftVars i ∨ v ∈ C.rightVars i} := by
    ext i
    simp [gates]
  rw [readCount, ← eq, Set.ncard_coe_finset]

def Hits (C : AndCountCircuit 42) (U : Finset V) (s : Slot C) : Prop :=
  ∃ v ∈ raw C s, v ∈ U

lemma eval_eq_of_hits (C : AndCountCircuit 42) (out : C.outVars = ∅)
    {U W : Finset V} (h : ∀ s, Hits C U s ↔ Hits C W s) : C.eval U = C.eval W := by
  have fuel (d : ℕ) (i : Fin C.size) : C.gateValFuel U d i = C.gateValFuel W d i := by
    induction d generalizing i with
    | zero => rfl
    | succ d ih =>
      have l := h (i,false)
      have r := h (i,true)
      simp only [Hits, raw, Bool.false_eq_true, ite_false, ite_true] at l r
      simp only [gateValFuel, sideTrue, ih]
      congr 1
      · exact decide_eq_decide.mpr (or_congr l Iff.rfl)
      · exact decide_eq_decide.mpr (or_congr r Iff.rfl)
  simp only [AndCountCircuit.eval, out, Finset.notMem_empty, false_and, exists_false, false_or,
    gateVal, fuel]

lemma separation {C : AndCountCircuit 42} (hc : C.Computes plane) (out : C.outVars = ∅)
    {U : Finset V} (hu : Independent U) {v w : V} (hw : w ∈ U) (edge : plane.Adj v w) :
    ∃ s ∈ positions C v, ¬ Hits C U s := by
  classical
  by_contra! h
  have eq := eval_eq_of_hits C out (U := U) (W := insert v U) fun s => by
    constructor
    · rintro ⟨a, ha, hm⟩
      exact ⟨a, ha, Finset.mem_insert_of_mem hm⟩
    · rintro ⟨a, ha, hm⟩
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact h s (mem_positions.mpr ha)
      · exact ⟨a, ha, hm⟩
  have yes : C.eval (insert v U) = true :=
    (hc _).mpr ⟨v, by simp, w, Finset.mem_insert_of_mem hw, edge⟩
  obtain ⟨a, ha, b, hb, ab⟩ := (hc _).mp (eq.trans yes)
  exact hu a ha b hb ab

lemma witness {C : AndCountCircuit 42} (hc : C.Computes plane) (out : C.outVars = ∅)
    (hd : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) {v w : V} (edge : plane.Adj v w) :
    ∃ s ∈ positions C v, w ∈ raw C (other s) := by
  have yes := (hc ({v,w} : Finset V)).mpr ⟨v, by simp, w, by simp, edge⟩
  simp only [AndCountCircuit.eval, out, decide_eq_true_eq, Finset.notMem_empty, false_and,
    exists_false, false_or, gateVal] at yes
  have base (d : ℕ) (i : Fin C.size) (h : C.gateValFuel {v,w} d i = true) :
      ∃ s ∈ positions C v, w ∈ raw C (other s) := by
    induction d generalizing i with
    | zero => simp [gateValFuel] at h
    | succ d ih =>
      simp only [gateValFuel, Bool.and_eq_true, sideTrue, decide_eq_true_eq] at h
      rcases h with ⟨⟨a, ha, ma⟩ | ⟨j, _, _, hj⟩, ⟨b, hb, mb⟩ | ⟨k, _, _, hk⟩⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ma mb
        rcases ma with rfl | rfl <;> rcases mb with rfl | rfl
        · exact (Finset.disjoint_left.mp (hd i) ha hb).elim
        · exact ⟨(i,false), mem_positions.mpr ha, hb⟩
        · exact ⟨(i,true), mem_positions.mpr hb, ha⟩
        · exact (Finset.disjoint_left.mp (hd i) ha hb).elim
      · exact ih k hk
      · exact ih j hj
      · exact ih j hj
  obtain ⟨i, _, hi⟩ := yes
  exact base _ i hi

lemma pure_slot {C : AndCountCircuit 42} (hc : C.Computes plane) (out : C.outVars = ∅)
    (v : V) : ∃ s ∈ positions C v, ∀ w ∈ raw C s, color w = color v := by
  let U := part (!color v)
  have hi : Independent U := fun p hp q hq e => cross e ((mem_part.mp hp).trans (mem_part.mp hq).symm)
  obtain ⟨w, hw⟩ := has_neighbor v
  have hwU : w ∈ U := mem_part.mpr (Bool.eq_not_of_ne (cross hw).symm)
  obtain ⟨s, hs, hn⟩ := separation hc out hi hwU hw
  refine ⟨s, hs, fun a ha => ?_⟩
  by_contra ne
  exact hn ⟨a, ha, mem_part.mpr (Bool.eq_not_of_ne ne)⟩

lemma private_slot {C : AndCountCircuit 42} (hc : C.Computes plane) (out : C.outVars = ∅)
    (v : V) (cap : (positions C v).card ≤ 4) :
    ∃ s ∈ positions C v, ∀ w ∈ raw C s, color w = color v → w = v := by
  classical
  by_contra! h
  let f (s : Slot C) : V := if hs : s ∈ positions C v then Classical.choose (h s hs) else v
  let T := (positions C v).image f
  have spec (s : Slot C) (hs : s ∈ positions C v) :
      f s ∈ raw C s ∧ color (f s) = color v ∧ f s ≠ v := by
    simpa only [f, dite_eq_left hs] using Classical.choose_spec (h s hs)
  have hv : v ∉ T := by
    intro hm
    obtain ⟨s, hs, eq⟩ := Finset.mem_image.mp hm
    exact (spec s hs).2.2 eq
  obtain ⟨w, e, no⟩ := avoids v T (Finset.card_image_le.trans cap) hv
  have cols : ∀ a ∈ T, color a = color v := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    exact (spec s hs).2.1
  have ind : Independent (T ∪ {w}) := independent_parts cols
    (by simpa using (cross e).symm) (by simpa using no)
  obtain ⟨s, hs, hn⟩ := separation hc out ind (by simp) e
  exact hn ⟨f s, (spec s hs).1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)⟩


end PEqualNP.Outside.L_meta_8528.Donor

namespace PEqualNP.Outside.L_meta_5060.Cells
open PEqualNP.AndCount PEqualNP.Outside.L_meta_8528.Donor
abbrev J := Fin 21
def vertex (t : Bool) (p : J) : V := if t then Fin.castAdd 21 p else Fin.natAdd 21 p
theorem col_vertex : ∀ t p, color (vertex t p)=t := by decide +kernel
theorem inj_vertex : ∀ t (p q : J),vertex t p=vertex t q → p=q := by decide +kernel
def cell (C : AndCountCircuit 42) (s : Slot C) (t : Bool) : Finset J :=
  Finset.univ.filter fun p => vertex t p∈raw C s
lemma mem_cell (C : AndCountCircuit 42) (s : Slot C) (t : Bool) (p : J) :
    p∈cell C s t ↔ vertex t p∈raw C s := by simp [cell]
lemma cover_sum {I U : Type*} [Fintype I] [Fintype U] [DecidableEq U]
    (A B : I → Finset U) (covers : ∀ x,∃ i,x∈A i ∨ x∈B i) :
    Fintype.card U ≤ ∑ i : I, ((A i).card + (B i).card) := by
  classical
  have sub : (Finset.univ : Finset U) ⊆ Finset.univ.biUnion (fun i => A i∪B i) := by
    intro x _
    obtain ⟨i,hi⟩ := covers x
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_union.mpr hi⟩
  have le:=Finset.card_le_card sub
  rw [Finset.card_univ] at le
  exact le.trans ((Finset.card_biUnion_le ..).trans (Finset.sum_le_sum (fun i _=>Finset.card_union_le _ _)))
def singletonOnly (U : Finset J) := if U.card=1 then U else ∅
def alone (U W : Finset J) := if W=∅ then U else ∅
theorem singletonCount (C : AndCountCircuit 42) (comp : C.Computes plane) (out : C.outVars=∅)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (cap : ∀ v,readCount C v ≤ 3) (t : Bool) :
    21 ≤ ∑ i : Fin C.size, ((if (cell C (i,false) t).card=1 then 1 else 0)+(if (cell C (i,true) t).card=1 then 1 else 0)) := by
  have sc (U : Finset J) : (singletonOnly U).card=(if U.card=1 then 1 else 0) := by
    by_cases h : U.card=1 <;> simp [singletonOnly,h]
  have le:=cover_sum (fun i => singletonOnly (cell C (i,false) t)) (fun i => singletonOnly (cell C (i,true) t)) (by
    intro p
    have low : (positions C (vertex t p)).card ≤ 4 := by rw [positions_card C dis]; exact (cap _).trans (by decide)
    obtain ⟨s,hs,only⟩ := private_slot comp out (vertex t p) low
    have uniq : cell C s t={p} := by
      ext q
      rw [mem_cell,Finset.mem_singleton]
      exact ⟨fun h => inj_vertex t q p (only _ h ((col_vertex ..).trans (col_vertex ..).symm)),
        fun h => h ▸ mem_positions.mp hs⟩
    have inf : p∈singletonOnly (cell C s t) := by simp [singletonOnly,uniq]
    rcases s with ⟨i,b⟩
    exact ⟨i,by cases b with | false => exact Or.inl inf | true => exact Or.inr inf⟩)
  simpa only [sc,Fintype.card_fin] using le

theorem pureCount (C : AndCountCircuit 42) (comp : C.Computes plane) (out : C.outVars=∅) (t : Bool) :
    21 ≤ ∑ i : Fin C.size, ((if (cell C (i,false) (!t)).card=0 then (cell C (i,false) t).card else 0)+
      (if (cell C (i,true) (!t)).card=0 then (cell C (i,true) t).card else 0)) := by
  have pc (U W : Finset J) : (alone U W).card=(if W.card=0 then U.card else 0) := by
    by_cases h : W=∅ <;> simp [alone,h,Finset.card_eq_zero]
  have le:=cover_sum (fun i => alone (cell C (i,false) t) (cell C (i,false) (!t)))
      (fun i => alone (cell C (i,true) t) (cell C (i,true) (!t))) (by
    intro p
    obtain ⟨s,hs,mono⟩ := pure_slot comp out (vertex t p)
    have empty : cell C s (!t)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q h
      have impossible := mono _ ((mem_cell ..).mp h)
      rw [col_vertex,col_vertex] at impossible
      exact (show ∀ u : Bool,(!u) ≠ u by decide) t impossible
    have inf : p∈alone (cell C s t) (cell C s (!t)) := by
      simpa [alone,empty,mem_cell] using mem_positions.mp hs
    rcases s with ⟨i,b⟩
    exact ⟨i,by cases b with | false => exact Or.inl inf | true => exact Or.inr inf⟩)
  simpa only [pc,Fintype.card_fin] using le
end PEqualNP.Outside.L_meta_5060.Cells

namespace PEqualNP.Outside.L_meta_5060.Cells
open PEqualNP.AndCount PEqualNP.Outside.L_meta_8528.Donor
open PEqualNP.Outside.L_meta_5060.Moments (entry flags deg)
local instance : DecidableRel plane.Adj := adjDec
theorem matrix_graph : ∀ (t : Bool) (p l : J),entry (!t) p l=1 ↔ plane.Adj (vertex t p) (vertex (!t) l) := by decide +kernel
def listed (t : Bool) (A B : Finset J) := (A.product B).filter fun z => entry (!t) z.1 z.2=1
theorem listed_card (t : Bool) (A B : Finset J) : (listed t A B).card=flags (!t) A B := by
  have bit : ∀ t p l, (if entry t p l=1 then 1 else 0)=entry t p l := by decide +kernel
  unfold listed flags deg
  rw [Finset.card_filter]
  simp only [bit]
  change (∑ e ∈ A ×ˢ B,entry (!t) e.1 e.2)=_
  rw [Finset.sum_product,Finset.sum_comm]
theorem all_card : ∀ t,(listed t Finset.univ Finset.univ).card=105 := by decide +kernel

theorem member_edges (C : AndCountCircuit 42) (comp : C.Computes plane) (out : C.outVars=∅)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (t : Bool) (p l : J) (e : entry (!t) p l=1) :
    ∃ i, (p∈cell C (i,false) t ∧ l∈cell C (i,true) (!t)) ∨
      (p∈cell C (i,true) t ∧ l∈cell C (i,false) (!t)) := by
  obtain ⟨⟨i,s⟩,hp,hl⟩ := witness comp out dis ((matrix_graph ..).mp e)
  have read:=mem_positions.mp hp
  refine ⟨i,?_⟩
  cases s with
  | false => exact Or.inl ⟨(mem_cell ..).mpr read,(mem_cell ..).mpr hl⟩
  | true => exact Or.inr ⟨(mem_cell ..).mpr read,(mem_cell ..).mpr hl⟩
theorem gate_cover (C : AndCountCircuit 42) (comp : C.Computes plane) (out : C.outVars=∅)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (t : Bool) :
    105≤∑ i : Fin C.size, (flags (!t) (cell C (i,false) t) (cell C (i,true) (!t))+
      flags (!t) (cell C (i,true) t) (cell C (i,false) (!t))) := by
  let L (i : Fin C.size) := listed t (cell C (i,false) t) (cell C (i,true) (!t))
  let R (i : Fin C.size) := listed t (cell C (i,true) t) (cell C (i,false) (!t))
  have sub : listed t Finset.univ Finset.univ ⊆ Finset.univ.biUnion (fun i=>L i ∪ R i) := by
    intro z h
    have e:=(Finset.mem_filter.mp h).2
    obtain ⟨i,hi⟩ := member_edges C comp out dis t z.1 z.2 e
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_union.mpr ?_⟩
    exact hi.elim (fun h => Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr h,e⟩))
      (fun h => Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr h,e⟩))
  have le:=Finset.card_le_card sub
  rw [all_card] at le
  have c := le.trans ((Finset.card_biUnion_le ..).trans
    (Finset.sum_le_sum (fun i _=>Finset.card_union_le (L i) (R i))))
  simpa only [L,R,listed_card] using c
end PEqualNP.Outside.L_meta_5060.Cells
namespace PEqualNP.Outside.L_meta_5060.Reads
variable {P I : Type*} [Fintype P] [Fintype I] [DecidableEq P] [DecidableEq I]
def tags (R : P → Finset I) (i : I) := Finset.univ.filter fun p => i∈R p
def three (R : P → Finset I) := Finset.univ.filter fun p => (R p).card=3
theorem total (R : P → Finset I) : (∑ i : I,(tags R i).card) = ∑ p : P, (R p).card := by
  classical
  calc
    _ = ∑ i : I, ∑ p : P, if i∈R p then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [tags,Finset.card_filter]
    _ = ∑ p : P, ∑ i : I, if i∈R p then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      simp
theorem bound (R : P → Finset I) (cap : ∀ p : P,(R p).card≤3) :
    (∑ i : I,(tags R i).card) ≤ 2*Fintype.card P+(three R).card := by
  classical
  have item (p : P) : (R p).card ≤ 2+(if (R p).card=3 then 1 else 0) := by
    have := cap p
    split <;> omega
  have le:=Finset.sum_le_sum (s:=Finset.univ) (fun p _=>item p)
  rw [total]
  simpa only [three,Finset.card_filter,Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Nat.mul_comm] using le
end PEqualNP.Outside.L_meta_5060.Reads
namespace PEqualNP.Outside.L_meta_5060.Overlap
variable {P L I : Type*} [Fintype P] [Fintype L] [Fintype I] [DecidableEq P] [DecidableEq L] [DecidableEq I]
def tags {V : Type*} [Fintype V] (R : V → Finset I) (i : I) := Finset.univ.filter fun p => i∈R p
theorem count (R : P → Finset I) (S : L → Finset I) (E : Finset (P×L)) (X : Finset P) (Y : Finset L)
    (edge : ∀ e∈E, (R e.1 ∩ S e.2).Nonempty)
    (left : ∀ p∈X, (R p).card=3) (right : ∀ l∈Y, (S l).card=3)
    (unionCap : ∀ p∈X,∀ l∈Y, (p,l)∉E → (R p∪S l).card ≤ 5) :
    E.card + (X.card*Y.card-(E ∩ X.product Y).card) ≤
      ∑ i : I,(tags R i).card*(tags S i).card := by
  classical
  let T := X.product Y
  let K (i : I) := (tags R i).product (tags S i)
  have joined (e : P×L) (out : e∉E) (inside : e∈T) : (R e.1 ∩ S e.2).Nonempty := by
    obtain ⟨px,ly⟩ := Finset.mem_product.mp inside
    have cap:=unionCap e.1 px e.2 ly out
    have sum:=Finset.card_union_add_card_inter (R e.1) (S e.2)
    rw [left _ px,right _ ly] at sum
    exact Finset.card_pos.mp (by omega)
  have cover : E∪T ⊆ Finset.univ.biUnion K := by
    intro e he
    have hit : (R e.1∩S e.2).Nonempty := by
      by_cases yes : e∈E
      · exact edge e yes
      · exact joined e yes ((Finset.mem_union.mp he).resolve_left yes)
    obtain ⟨i,ir,il⟩ := (show ∃ i,i∈R e.1 ∧ i∈S e.2 from by
      obtain ⟨i,mem⟩ := hit
      exact ⟨i,Finset.mem_inter.mp mem⟩)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ir⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,il⟩⟩⟩
  have large := Finset.card_le_card cover
  have upper := Finset.card_biUnion_le (s:=Finset.univ) (t:=K)
  have card : T.card=X.card*Y.card := Finset.card_product _ _
  have union := Finset.card_union_add_card_inter E T
  have sub : (E∩T).card≤T.card := Finset.card_le_card Finset.inter_subset_right
  have cost : (∑ i : I, (K i).card)=∑ i : I,(tags R i).card*(tags S i).card := by
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.card_product _ _
  change E.card+(X.card*Y.card-(E∩T).card) ≤ _
  rw [←cost]
  omega
end PEqualNP.Outside.L_meta_5060.Overlap

namespace PEqualNP.Outside.L_meta_5060.Cells
open PEqualNP.AndCount PEqualNP.Outside.L_meta_8528.Donor
def seen (C : AndCountCircuit 42) (t : Bool) (x : J) : Finset (Fin C.size) := Finset.univ.filter fun i =>
  vertex t x∈C.leftVars i ∨ vertex t x∈C.rightVars i
lemma mem_seen (C : AndCountCircuit 42) (t : Bool) (x : J) (i : Fin C.size) :
    i∈seen C t x ↔ x∈cell C (i,false) t ∨ x∈cell C (i,true) t := by simp [seen,cell,raw]
lemma seen_count (C : AndCountCircuit 42) (t : Bool) (p : J) :
    (seen C t p).card=readCount C (vertex t p) := by
  rw [←Set.ncard_coe_finset]; unfold readCount
  congr 1
  ext i
  simp [seen]
lemma distinct_cells (C : AndCountCircuit 42) (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (t : Bool)
    (i : Fin C.size) : Disjoint (cell C (i,false) t) (cell C (i,true) t) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact Finset.disjoint_left.mp (dis i) ((mem_cell ..).mp hx) ((mem_cell ..).mp hy)
lemma support_count (C : AndCountCircuit 42) (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (t : Bool)
    (i : Fin C.size) : (PEqualNP.Outside.L_meta_5060.Overlap.tags (seen C t) i).card=
        (cell C (i,false) t).card+(cell C (i,true) t).card := by
  rw [←Finset.card_union_of_disjoint (distinct_cells C dis t i)]
  congr 1
  ext x
  simp [PEqualNP.Outside.L_meta_5060.Overlap.tags,mem_seen]
def high (C : AndCountCircuit 42) (t : Bool) := Finset.univ.filter fun p => (seen C t p).card=3
theorem overlap_count (C : AndCountCircuit 42) (comp : C.Computes plane) (out : C.outVars=∅)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (t : Bool)
    (cap : ∀ p l : J, ¬plane.Adj (vertex t p) (vertex (!t) l) →
       (seen C t p∪seen C (!t) l).card≤5) :
    105+((high C t).card*(high C (!t)).card-(listed t (high C t) (high C (!t))).card) ≤
      ∑ i,((cell C (i,false) t).card+(cell C (i,true) t).card)*
          ((cell C (i,false) (!t)).card+(cell C (i,true) (!t)).card) := by
  let E := listed t Finset.univ Finset.univ
  let X := high C t
  let Y := high C (!t)
  have both (e : J×J) (h : e∈E) : ((seen C t e.1)∩(seen C (!t) e.2)).Nonempty := by
    obtain ⟨i,found⟩:=member_edges C comp out dis t e.1 e.2 (Finset.mem_filter.mp h).2
    refine ⟨i,Finset.mem_inter.mpr ?_⟩
    rw [mem_seen,mem_seen]
    exact found.elim (fun h => ⟨Or.inl h.1,Or.inr h.2⟩) (fun h=>⟨Or.inr h.1,Or.inl h.2⟩)
  have lim (p : J) (_ : p∈X) (l : J) (_ : l∈Y) (no : (p,l)∉E) :=
    cap p l (fun e => no (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,(matrix_graph ..).mpr e⟩))
  have h:=PEqualNP.Outside.L_meta_5060.Overlap.count (seen C t) (seen C (!t)) E X Y both
    (fun p hp => (Finset.mem_filter.mp hp).2) (fun l hl => (Finset.mem_filter.mp hl).2) lim
  have sub : E∩X.product Y=listed t X Y := by ext e; simp [E,listed,Finset.mem_product, and_comm,and_left_comm]
  rw [sub,show E.card=105 from all_card t] at h
  simpa only [support_count C dis,X,Y] using h
end PEqualNP.Outside.L_meta_5060.Cells

namespace PEqualNP.Outside.L_meta_5060.Cells
open PEqualNP.AndCount PEqualNP.Outside.L_meta_8528.Donor
open PEqualNP.Outside.L_meta_5060.Width (one linePure big bound wide_of_totals)
open PEqualNP.Outside.L_meta_5060.Moments (actual_bound)
theorem all_vertices : ∀ (t : Bool) (v : V), (∃ p : J,vertex t p=v) ∨ ∃ l : J,vertex (!t) l=v := by decide +kernel
theorem arm_size (C : AndCountCircuit 42) (i : Fin C.size) (s t : Bool) :
    (cell C (i,s) t).card+(cell C (i,s) (!t)).card=(raw C (i,s)).card := by
  let A := (cell C (i,s) t).image (vertex t)
  let B := (cell C (i,s) (!t)).image (vertex (!t))
  have distinct : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro w wa wb
    obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp wa
    obtain ⟨l,_,eq⟩:=Finset.mem_image.mp wb
    have hc:=congrArg color eq
    rw [col_vertex,col_vertex] at hc
    cases t <;> contradiction
  have full : A∪B=raw C (i,s) := by
    ext v
    constructor
    · intro h
      rcases Finset.mem_union.mp h with ha|hb
      · obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha; exact (mem_cell ..).mp hp
      · obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp hb; exact (mem_cell ..).mp hl
    · intro hv
      rcases all_vertices t v with ⟨p,rfl⟩|⟨l,rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ((mem_cell ..).mpr hv))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((mem_cell ..).mpr hv))
  rw [←full,Finset.card_union_of_disjoint distinct,
    Finset.card_image_of_injective _ (fun _ _ => inj_vertex t _ _),
    Finset.card_image_of_injective _ (fun _ _ => inj_vertex (!t) _ _)]
theorem ordering (C : AndCountCircuit 42) : ∃ t : Bool,(high C t).card ≤ (high C (!t)).card := by
  rcases le_total (high C true).card (high C false).card with h|h
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩
theorem physical_width (C : AndCountCircuit 42) (comp : C.Computes plane) (out : C.outVars=∅)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (cap : ∀ v,readCount C v ≤ 3)
    (pairs : ∀ t p l, ¬plane.Adj (vertex t p) (vertex (!t) l) →
       (seen C t p∪seen C (!t) l).card≤5) :
    ∃ i,big (C.leftVars i).card (C.rightVars i).card := by
  obtain ⟨t,ordering⟩:=ordering C
  let X:=high C t
  let Y:=high C (!t)
  let x : Fin 22 := ⟨X.card,by have h:=Finset.card_le_univ X; simp only [Fintype.card_fin] at h; omega⟩
  let y : Fin 22 := ⟨Y.card,by have h:=Finset.card_le_univ Y; simp only [Fintype.card_fin] at h; omega⟩
  let a i:=(cell C (i,false) t).card
  let b i:=(cell C (i,false) (!t)).card
  let c i:=(cell C (i,true) t).card
  let d i:=(cell C (i,true) (!t)).card
  have lim (z : Bool) (i : Fin C.size) : (cell C (i,false) z).card+(cell C (i,true) z).card ≤ 21 := by
    rw [←Finset.card_union_of_disjoint (distinct_cells C dis z i)]
    simpa using Finset.card_le_univ (cell C (i,false) z∪ cell C (i,true) z)
  have f:=gate_cover C comp out dis t
  have flagMax : 105≤∑ i : Fin C.size, (bound (a i) (d i)+bound (b i) (c i)) := by
    refine f.trans (Finset.sum_le_sum (fun i _ => Nat.add_le_add (actual_bound (!t) _ _) ?_))
    rw [PEqualNP.Outside.L_meta_5060.Moments.flip]
    exact actual_bound _ _ _
  have over:=overlap_count C comp out dis t (pairs t)
  rw [listed_card] at over
  have Emax:=actual_bound (!t) X Y
  have bounded : 105+(x.val*y.val-bound x.val y.val)≤∑ i,(a i+c i)*(b i+d i) :=
    (Nat.add_le_add_left (Nat.sub_le_sub_left Emax _) _).trans over
  have counts (z : Bool) : (∑ i : Fin C.size, ((cell C (i,false) z).card+(cell C (i,true) z).card))≤42+(high C z).card := by
    have q:=PEqualNP.Outside.L_meta_5060.Reads.bound (seen C z) (fun p=>by rw [seen_count]; exact cap _)
    change (∑ i,(PEqualNP.Outside.L_meta_5060.Overlap.tags (seen C z) i).card) ≤
      2*Fintype.card J+(high C z).card at q
    simpa only [support_count C dis,Fintype.card_fin] using q
  have pure := pureCount C comp out (!t)
  simp only [Bool.not_not] at pure
  obtain ⟨i,large⟩:=wide_of_totals a b c d x y ordering (lim t) (lim (!t)) (singletonCount C comp out dis cap t)
    (singletonCount C comp out dis cap (!t)) pure flagMax bounded (counts t) (counts (!t))
  refine ⟨i,?_⟩
  change big ((cell C (i,false) t).card+(cell C (i,false) (!t)).card)
    ((cell C (i,true) t).card+(cell C (i,true) (!t)).card) at large
  simpa only [arm_size,raw,Bool.false_eq_true,if_false,if_true] using large
end PEqualNP.Outside.L_meta_5060.Cells

namespace PEqualNP.Outside.L_meta_5060.Cells
open PEqualNP.AndCount PEqualNP.Outside.L_meta_8528.Donor
/-- The gate-width conjunct of the existing R-5060-47 geometry premise, on its exact plane. -/
theorem posted_width (C : AndCountCircuit 42) (comp : C.Computes plane) (out : C.outVars=∅)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (cap : ∀ v, {j : Fin C.size | v∈C.leftVars j ∨ v∈C.rightVars j}.ncard ≤ 3)
    (pairs : ∀ p l : V, p.val<21 → 21≤l.val → ¬plane.Adj p l →
      {j : Fin C.size | p∈C.leftVars j ∨ p∈C.rightVars j ∨ l∈C.leftVars j ∨ l∈C.rightVars j}.ncard≤5) :
    ∃ j : Fin C.size, let a := (C.leftVars j).card; let b := (C.rightVars j).card
      (5≤min a b ∧ 6≤max a b) ∨ (4≤min a b ∧ 14≤max a b) := by
  have ab (p l : J) (no : ¬plane.Adj (vertex true p) (vertex false l)) :
      (seen C true p∪seen C false l).card≤5 := by
    have le:=pairs (vertex true p) (vertex false l) (by exact p.isLt)
      (by change 21≤21+l.val; omega) no
    have eq : (↑(seen C true p∪seen C false l) : Set (Fin C.size)) =
      {j | vertex true p∈C.leftVars j ∨ vertex true p∈C.rightVars j ∨
           vertex false l∈C.leftVars j ∨ vertex false l∈C.rightVars j} := by
      ext i
      simp [seen,or_assoc]
    rwa [←eq,Set.ncard_coe_finset] at le
  apply physical_width C comp out dis cap
  intro t p l no
  cases t with
  | true => exact ab p l no
  | false =>
    rw [Finset.union_comm]
    exact ab l p (fun e => no e.symm)
end PEqualNP.Outside.L_meta_5060.Cells
