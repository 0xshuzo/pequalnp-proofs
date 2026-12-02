import PEqualNP.Defs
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
    (sp : 21≤∑ i,one (a i)+one (c i)) (sl : 21≤∑ i,one (b i)+one (d i))
    (pureL : 21≤∑ i,linePure (a i) (b i)+linePure (c i) (d i))
    (cover : 105≤∑ i,bound (a i) (d i)+bound (b i) (c i))
    (overlap : 105+(x.val*y.val-bound x.val y.val)≤∑ i,(a i+c i)*(b i+d i))
    (pointReads : (∑ i,a i+c i)≤42+x.val) (lineReads : (∑ i,b i+d i)≤42+y.val) :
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
