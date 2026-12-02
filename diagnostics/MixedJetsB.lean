import Mathlib
namespace PEqualNP.Outside.L_gct_236.MixedJets
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def simpleM (e b d : ℝ) : Nat → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | n+3 => e*simpleM e b d (n+2) + b*simpleM e b d (n+1) + (d-e*b)*simpleM e b d n

def simple (e b d : ℝ) (n : Nat) : ℝ := simpleM e b d (n+1)/(n+1).factorial

def complete (a b c : ℝ) : Nat → ℝ
  | 0 => 1
  | 1 => a
  | 2 => a*a-b
  | n+3 => a*complete a b c (n+2)-b*complete a b c (n+1)+c*complete a b c n

def double (a b c : ℝ) (n : Nat) : ℝ := 2*complete a b c n/(n+2).factorial

def cube (p : Nat → ℝ) : Nat → ℝ
  | 0 => 1 * p 0 * p 0 * p 0
  | 1 => 3 * p 0 * p 0 * p 1
  | 2 => 3 * p 0 * p 0 * p 2 + 3 * p 0 * p 1 * p 1
  | 3 => 3 * p 0 * p 0 * p 3 + 6 * p 0 * p 1 * p 2 + 1 * p 1 * p 1 * p 1
  | 4 => 3 * p 0 * p 0 * p 4 + 6 * p 0 * p 1 * p 3 + 3 * p 0 * p 2 * p 2 + 3 * p 1 * p 1 * p 2
  | 5 => 3 * p 0 * p 0 * p 5 + 6 * p 0 * p 1 * p 4 + 6 * p 0 * p 2 * p 3 + 3 * p 1 * p 1 * p 3 + 3 * p 1 * p 2 * p 2
  | 6 => 3 * p 0 * p 0 * p 6 + 6 * p 0 * p 1 * p 5 + 6 * p 0 * p 2 * p 4 + 3 * p 0 * p 3 * p 3 + 3 * p 1 * p 1 * p 4 + 6 * p 1 * p 2 * p 3 + 1 * p 2 * p 2 * p 2
  | 7 => 3 * p 0 * p 0 * p 7 + 6 * p 0 * p 1 * p 6 + 6 * p 0 * p 2 * p 5 + 6 * p 0 * p 3 * p 4 + 3 * p 1 * p 1 * p 5 + 6 * p 1 * p 2 * p 4 + 3 * p 1 * p 3 * p 3 + 3 * p 2 * p 2 * p 3
  | 8 => 3 * p 0 * p 0 * p 8 + 6 * p 0 * p 1 * p 7 + 6 * p 0 * p 2 * p 6 + 6 * p 0 * p 3 * p 5 + 3 * p 0 * p 4 * p 4 + 3 * p 1 * p 1 * p 6 + 6 * p 1 * p 2 * p 5 + 6 * p 1 * p 3 * p 4 + 3 * p 2 * p 2 * p 4 + 3 * p 2 * p 3 * p 3
  | 9 => 3 * p 0 * p 0 * p 9 + 6 * p 0 * p 1 * p 8 + 6 * p 0 * p 2 * p 7 + 6 * p 0 * p 3 * p 6 + 6 * p 0 * p 4 * p 5 + 3 * p 1 * p 1 * p 7 + 6 * p 1 * p 2 * p 6 + 6 * p 1 * p 3 * p 5 + 3 * p 1 * p 4 * p 4 + 3 * p 2 * p 2 * p 5 + 6 * p 2 * p 3 * p 4 + 1 * p 3 * p 3 * p 3
  | 10 => 3 * p 0 * p 0 * p 10 + 6 * p 0 * p 1 * p 9 + 6 * p 0 * p 2 * p 8 + 6 * p 0 * p 3 * p 7 + 6 * p 0 * p 4 * p 6 + 3 * p 0 * p 5 * p 5 + 3 * p 1 * p 1 * p 8 + 6 * p 1 * p 2 * p 7 + 6 * p 1 * p 3 * p 6 + 6 * p 1 * p 4 * p 5 + 3 * p 2 * p 2 * p 6 + 6 * p 2 * p 3 * p 5 + 3 * p 2 * p 4 * p 4 + 3 * p 3 * p 3 * p 4
  | 11 => 3 * p 0 * p 0 * p 11 + 6 * p 0 * p 1 * p 10 + 6 * p 0 * p 2 * p 9 + 6 * p 0 * p 3 * p 8 + 6 * p 0 * p 4 * p 7 + 6 * p 0 * p 5 * p 6 + 3 * p 1 * p 1 * p 9 + 6 * p 1 * p 2 * p 8 + 6 * p 1 * p 3 * p 7 + 6 * p 1 * p 4 * p 6 + 3 * p 1 * p 5 * p 5 + 3 * p 2 * p 2 * p 7 + 6 * p 2 * p 3 * p 6 + 6 * p 2 * p 4 * p 5 + 3 * p 3 * p 3 * p 5 + 3 * p 3 * p 4 * p 4
  | _ => 0
def target (A H B D : ℝ) (n : Nat) : ℝ :=
 4*(cube (simple (A+H) B (D+1)) (n+3) - cube (simple (A-H) B (D-1)) (n+3))
def fitted (A H B D : ℝ) : Nat → ℝ
  | 0 => 1
  | 1 => (A + D*H)/15
  | 2 => (3*A^2 + 6*A*D*H + 60*B - 2*D^2*H^2 + 5*H^2)/450
  | 3 => (34*A^3 + 102*A^2*D*H + 432*A*B - 84*A*D^2*H^2 + 186*A*H^2 + 432*B*D*H + 28*D^3*H^3 + 6*D*H^3 + 1755*D)/56700
  | 4 => (151*A^4 + 604*A^3*D*H + 2430*A^2*B - 984*A^2*D^2*H^2 + 1890*A^2*H^2 + 4860*A*B*D*H + 784*A*D^3*H^3 - 180*A*D*H^3 + 26460*A*D + 17145*B^2 - 1440*B*D^2*H^2 + 3870*B*H^2 - 224*D^4*H^4 + 120*D^2*H^4 + 6210*D^2*H + 255*H^4 + 20250*H)/3402000
  | 5 => (639*A^5 + 3195*A^4*D*H + 16350*A^3*B - 10160*A^3*D^2*H^2 + 16550*A^3*H^2 + 49050*A^2*B*D*H + 15240*A^2*D^3*H^3 - 8850*A^2*D*H^3 + 384750*A^2*D + 50625*A*B^2 - 34200*A*B*D^2*H^2 + 83250*A*B*H^2 - 10080*A*D^4*H^4 + 8400*A*D^2*H^4 + 182250*A*D^2*H + 4875*A*H^4 + 587250*A*H + 50625*B^2*D*H + 9600*B*D^3*H^3 + 6750*B*D*H^3 + 324000*B*D + 2464*D^5*H^5 - 2200*D^3*H^5 - 27000*D^3*H^2 + 375*D*H^5 + 411750*D*H^2)/255150000
  | 6 => (29006*A^6 + 174036*A^5*D*H + 1598400*A^4*B - 1276860*A^4*D^2*H^2 + 1711950*A^4*H^2 + 6393600*A^3*B*D*H + 3470320*A^3*D^3*H^3 - 2890200*A^3*D*H^3 + 79920000*A^3*D + 4556250*A^2*B^2 - 8472600*A^2*B*D^2*H^2 + 18063000*A^2*B*H^2 - 4119360*A^2*D^4*H^4 + 4426200*A^2*D^2*H^4 + 57753000*A^2*D^2*H + 128250*A^2*H^4 + 182007000*A^2*H + 9112500*A*B^2*D*H + 5367600*A*B*D^3*H^3 + 1026000*A*B*D*H^3 + 47385000*A*B*D + 2276736*A*D^5*H^5 - 2629200*A*D^3*H^5 - 18144000*A*D^3*H^2 + 526500*A*D*H^5 + 257904000*A*D*H^2 + 38272500*B^3 - 1822500*B^2*D^2*H^2 + 6378750*B^2*H^2 - 1209600*B*D^4*H^4 - 27000*B*D^2*H^4 + 9112500*B*D^2*H + 2835000*B*H^4 + 38272500*B*H - 482944*D^6*H^6 + 571200*D^4*H^6 + 3213000*D^4*H^3 - 85500*D^2*H^6 + 14337000*D^2*H^3 + 7745625*D^2 + 26250*H^6 + 62370000*H^3 + 105249375)/321489000000
  | 7 => (29494*A^7 + 206458*A^6*D*H + 16373880*A^5*B - 14020116*A^5*D^2*H^2 + 14639490*A^5*H^2 + 81869400*A^4*B*D*H + 76735340*A^4*D^3*H^3 - 75703050*A^4*D*H^3 + 1912518000*A^4*D + 61445250*A^3*B^2 - 204910200*A^3*B*D^2*H^2 + 368649000*A^3*B*H^2 - 152743360*A^3*D^4*H^4 + 192053400*A^3*D^2*H^4 + 1875379500*A^3*D^2*H - 38277750*A^3*H^4 + 5774692500*A^3*H + 184335750*A^2*B^2*D*H + 231481800*A^2*B*D^3*H^3 - 67743000*A^2*B*D*H^3 + 271552500*A^2*B*D + 146524224*A^2*D^5*H^5 - 201306600*A^2*D^3*H^5 - 950697000*A^2*D^3*H^2 + 55401750*A^2*D*H^5 + 12425805000*A^2*D*H^2 + 263047500*A*B^3 - 53905500*A*B^2*D^2*H^2 + 238241250*A*B^2*H^2 - 113097600*A*B*D^4*H^4 + 38907000*A*B*D^2*H^4 - 29160000*A*B*D^2*H + 156060000*A*B*H^4 + 572265000*A*B*H - 69060992*A*D^6*H^6 + 98683200*A*D^4*H^6 + 359667000*A*D^4*H^3 - 27274500*A*D^2*H^6 + 1306327500*A*D^2*H^3 - 1112180625*A*D^2 - 2141250*A*H^6 + 5984077500*A*H^3 + 7013435625*A + 263047500*B^3*D*H - 1633500*B^2*D^3*H^3 + 63078750*B^2*D*H^3 + 3084581250*B^2*D + 19514880*B*D^5*H^5 + 99000*B*D^3*H^5 + 66825000*B*D^3*H^2 - 3240000*B*D*H^5 + 204727500*B*D*H^2 + 12901504*D^7*H^7 - 18701760*D^5*H^7 - 58212000*D^5*H^4 + 4933500*D^3*H^7 - 75735000*D^3*H^4 - 223711875*D^3*H + 896250*D*H^7 + 2046465000*D*H^4 + 6124966875*D*H)/53045685000000
  | 8 => (-60537*A^8 - 484296*A^7*D*H + 8301912*A^6*B - 4203512*A^6*D^2*H^2 + 2508476*A^6*H^2 + 49811472*A^5*B*D*H + 90292752*A^5*D^3*H^3 - 93682824*A^5*D*H^3 + 2983916880*A^5*D + 64662300*A^4*B^2 - 278097120*A^4*B*D^2*H^2 + 402625800*A^4*B*H^2 - 309254880*A^4*D^4*H^4 + 427566840*A^4*D^2*H^4 + 3708455400*A^4*D^2*H - 122549550*A^4*H^4 + 11211129000*A^4*H + 258649200*A^3*B^2*D*H + 536543040*A^3*B*D^3*H^3 - 370504800*A^3*B*D*H^3 - 1228932000*A^3*B*D + 473019008*A^3*D^5*H^5 - 732886880*A^3*D^3*H^5 - 2716081200*A^3*D^3*H^2 + 256477800*A^3*D*H^5 + 32555250000*A^3*D*H^2 + 227083500*A^2*B^3 - 92680200*A^2*B^2*D^2*H^2 + 480654000*A^2*B^2*H^2 - 443805120*A^2*B*D^4*H^4 + 317476800*A^2*B*D^2*H^4 - 1317546000*A^2*B*D^2*H + 250857000*A^2*B*H^4 - 2369250000*A^2*B*H - 377938176*A^2*D^6*H^6 + 619861440*A^2*D^4*H^6 + 1675792800*A^2*D^4*H^3 - 239617800*A^2*D^2*H^6 + 4704156000*A^2*D^2*H^3 - 8111036250*A^2*D^2 - 4000500*A^2*H^6 + 23459220000*A^2*H^3 + 22676456250*A^2 + 454167000*A*B^3*D*H - 77338800*A*B^2*D^3*H^3 + 335988000*A*B^2*D*H^3 + 8430885000*A*B^2*D + 159046272*A*B*D^5*H^5 - 52588800*A*B*D^3*H^5 + 918054000*A*B*D^3*H^2 - 56646000*A*B*D*H^5 - 4604850000*A*B*D*H^2 + 154818048*A*D^7*H^7 - 261174144*A*D^5*H^7 - 578793600*A*D^5*H^4 + 103342800*A*D^3*H^7 - 448902000*A*D^3*H^4 - 2782957500*A*D^3*H + 2529000*A*D*H^7 + 15947280000*A*D*H^4 + 31913797500*A*D*H + 201841875*B^4 - 169614000*B^3*D^2*H^2 + 396697500*B^3*H^2 + 43480800*B^2*D^4*H^4 - 87561000*B^2*D^2*H^4 + 2148727500*B^2*D^2*H + 108742500*B^2*H^4 + 6282157500*B^2*H - 18213888*B*D^6*H^6 - 14731200*B*D^4*H^6 - 269082000*B*D^4*H^3 + 30132000*B*D^2*H^6 + 48600000*B*D^2*H^3 + 9229140000*B*D^2 + 11115000*B*H^6 - 1008450000*B*H^3 - 7348320000*B - 25803008*D^8*H^8 + 44016896*D^6*H^8 + 80498880*D^6*H^5 - 17080800*D^4*H^8 + 54648000*D^4*H^5 + 390015000*D^4*H^2 - 1203000*D^2*H^8 + 483975000*D^2*H^5 + 3757083750*D^2*H^2 + 9375*H^8 + 2364795000*H^5 + 10418321250*H^2)/636548220000000
  | _ => 0

private theorem check0 (A H B D : ℝ) : cube (fitted A H B D) 0 = target A H B D 0 := by
  norm_num [cube,fitted,target,simple,simpleM,Nat.factorial] <;> ring
private theorem check1 (A H B D : ℝ) : cube (fitted A H B D) 1 = target A H B D 1 := by
  norm_num [cube,fitted,target,simple,simpleM,Nat.factorial] <;> ring
private theorem check2 (A H B D : ℝ) : cube (fitted A H B D) 2 = target A H B D 2 := by
  norm_num [cube,fitted,target,simple,simpleM,Nat.factorial] <;> ring
private theorem check3 (A H B D : ℝ) : cube (fitted A H B D) 3 = target A H B D 3 := by
  norm_num [cube,fitted,target,simple,simpleM,Nat.factorial] <;> ring
private theorem check4 (A H B D : ℝ) : cube (fitted A H B D) 4 = target A H B D 4 := by
  norm_num [cube,fitted,target,simple,simpleM,Nat.factorial] <;> ring
private theorem check5 (A H B D : ℝ) : cube (fitted A H B D) 5 = target A H B D 5 := by
  norm_num [cube,fitted,target,simple,simpleM,Nat.factorial] <;> ring
private theorem check6 (A H B D : ℝ) : cube (fitted A H B D) 6 = target A H B D 6 := by
  norm_num [cube,fitted,target,simple,simpleM,Nat.factorial] <;> ring
private theorem check7 (A H B D : ℝ) : cube (fitted A H B D) 7 = target A H B D 7 := by
  norm_num [cube,fitted,target,simple,simpleM,Nat.factorial] <;> ring
private theorem check8 (A H B D : ℝ) : cube (fitted A H B D) 8 = target A H B D 8 := by
  norm_num [cube,fitted,target,simple,simpleM,Nat.factorial] <;> ring

theorem calcCube (A H B D : ℝ) : ∀ j : Fin 9, cube (fitted A H B D) j.val = target A H B D j.val := by
  intro j
  fin_cases j
  · exact check0 A H B D
  · exact check1 A H B D
  · exact check2 A H B D
  · exact check3 A H B D
  · exact check4 A H B D
  · exact check5 A H B D
  · exact check6 A H B D
  · exact check7 A H B D
  · exact check8 A H B D

theorem unique (p q : Nat → ℝ) (p0 : p 0=1) (q0 : q 0=1) (h : ∀ j : Fin 9,cube p j.val=cube q j.val) : ∀j : Fin 9,p j.val=q j.val := by
  have e0 : p 0=q 0 := p0.trans q0.symm
  have e1 : p 1 = q 1 := by
    have u := h 1
    change cube p 1 = cube q 1 at u
    simp only [cube,p0,q0] at u
    linarith only [u]
  have e2 : p 2 = q 2 := by
    have u := h 2
    change cube p 2 = cube q 2 at u
    simp only [cube,p0,q0,e1] at u
    linarith only [u]
  have e3 : p 3 = q 3 := by
    have u := h 3
    change cube p 3 = cube q 3 at u
    simp only [cube,p0,q0,e1,e2] at u
    linarith only [u]
  have e4 : p 4 = q 4 := by
    have u := h 4
    change cube p 4 = cube q 4 at u
    simp only [cube,p0,q0,e1,e2,e3] at u
    linarith only [u]
  have e5 : p 5 = q 5 := by
    have u := h 5
    change cube p 5 = cube q 5 at u
    simp only [cube,p0,q0,e1,e2,e3,e4] at u
    linarith only [u]
  have e6 : p 6 = q 6 := by
    have u := h 6
    change cube p 6 = cube q 6 at u
    simp only [cube,p0,q0,e1,e2,e3,e4,e5] at u
    linarith only [u]
  have e7 : p 7 = q 7 := by
    have u := h 7
    change cube p 7 = cube q 7 at u
    simp only [cube,p0,q0,e1,e2,e3,e4,e5,e6] at u
    linarith only [u]
  have e8 : p 8 = q 8 := by
    have u := h 8
    change cube p 8 = cube q 8 at u
    simp only [cube,p0,q0,e1,e2,e3,e4,e5,e6,e7] at u
    linarith only [u]
  intro j
  fin_cases j
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7
  · exact e8

def moment (A H B D : ℝ) (n : Nat) : ℝ := (n+2).factorial * fitted A H B D n / 2
def residual (A H B D : ℝ) (n : Nat) : ℝ :=
  let M := moment A H B D
  let a := M 1
  let b := a*M 1-M 2
  let c := M 3 - a*M 2 + b*M 1
  M (n+3) - a*M (n+2)+b*M (n+1)-c*M n
theorem necessary (A H B D a b c : ℝ)
    (jets : ∀j : Fin 9,cube (double a b c) j.val=target A H B D j.val) :
    ∀ j : Fin 5,residual A H B D (j.val+1)=0 := by
  let M := moment A H B D
  have fit := calcCube A H B D
  have eq := unique (double a b c) (fitted A H B D) (by norm_num [double,complete,Nat.factorial])
    (by norm_num [fitted]) (fun i => (jets i).trans (fit i).symm)
  have moments (j : Fin 9) : M j.val=complete a b c j.val := by
    change (↑(j.val+2).factorial : ℝ)*fitted A H B D j.val/2=_
    rw [←eq j,double]
    have hn : (↑(j.val+2).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have m1 : M 1=a := moments 1
  have m2 : M 2=a*a-b := moments 2
  have m3 : M 3=a*(a*a-b)-b*a+c*1 := moments 3
  have eb : M 1*M 1-M 2=b := by rw [m1,m2];ring
  have ec : M 3-M 1*M 2+(M 1*M 1-M 2)*M 1=c := by rw [eb,m3,m2,m1];ring
  intro j
  change M (j.val+1+3) - M 1*M (j.val+1+2)+(M 1*M 1-M 2)*M (j.val+1+1)
    -(M 3-M 1*M 2+(M 1*M 1-M 2)*M 1)*M (j.val+1)=0
  rw [ec,eb,m1]
  have atN (n : Nat) (hn : n<9) : M n=complete a b c n := moments ⟨n,hn⟩
  have ltj := j.isLt
  rw [atN _ (by omega),atN _ (by omega),atN _ (by omega),atN _ (by omega),complete]
  ring

def E4 (A H B D : ℝ) : ℝ := 251*A^4 + 1004*A^3*D*H + 810*A^2*B - 7624*A^2*D^2*H^2 + 9130*A^2*H^2 + 1620*A*B*D*H + 9744*A*D^3*H^3 - 8740*A*D*H^3 + 162000*A*D - 58725*B^2 + 2160*B*D^2*H^2 - 1350*B*H^2 - 3654*D^4*H^4 + 3180*D^2*H^4 - 6750*D^2*H + 725*H^4 + 168750*H
theorem integer4 (A H B D : ℝ) : residual A H B D 1 = (1 : ℝ)/78750 * E4 A H B D := by
  norm_num [residual,moment,fitted,E4,Nat.factorial] <;> ring
def E5 (A H B D : ℝ) : ℝ := 212*A^5 + 1060*A^4*D*H + 8760*A^3*B - 26735*A^3*D^2*H^2 + 28855*A^3*H^2 + 26280*A^2*B*D*H + 54680*A^2*D^3*H^3 - 52560*A^2*D*H^3 + 891000*A^2*D - 89100*A*B^2 - 20745*A*B*D^2*H^2 + 47025*A*B*H^2 - 40530*A*D^4*H^4 + 42365*A*D^2*H^4 + 195750*A*D^2*H - 775*A*H^4 + 1586250*A*H - 89100*B^2*D*H + 4860*B*D^3*H^3 + 3900*B*D*H^3 - 810000*B*D + 10332*D^5*H^5 - 11220*D^3*H^5 - 37125*D^3*H^2 + 1100*D*H^5 + 928125*D*H^2
theorem integer5 (A H B D : ℝ) : residual A H B D 2 = (2 : ℝ)/590625 * E5 A H B D := by
  norm_num [residual,moment,fitted,E5,Nat.factorial] <;> ring
def E6 (A H B D : ℝ) : ℝ := -3821*A^6 - 22926*A^5*D*H + 246978*A^4*B - 481584*A^4*D^2*H^2 + 424269*A^4*H^2 + 987912*A^3*B*D*H + 1718234*A^3*D^3*H^3 - 1794654*A^3*D*H^3 + 30143880*A^3*D - 1597725*A^2*B^2 - 2744982*A^2*B*D^2*H^2 + 4226850*A^2*B*H^2 - 2239314*A^2*D^4*H^4 + 2610474*A^2*D^2*H^4 + 14765490*A^2*D^2*H - 428475*A^2*H^4 + 75666150*A^2*H - 3195450*A*B^2*D*H + 2411262*A*B*D^3*H^3 - 1423350*A*B*D*H^3 - 19780200*A*B*D + 1308888*A*D^5*H^5 - 1565214*A*D^3*H^5 - 6480810*A*D^3*H^2 + 233400*A*D*H^5 + 96912450*A*D*H^2 - 3742200*B^3 + 2101950*B^2*D^2*H^2 - 3699675*B^2*H^2 - 689472*B*D^4*H^4 + 341100*B*D^2*H^4 - 12125700*B*D^2*H + 595350*B*H^4 - 7654500*B*H - 291060*D^6*H^6 + 338814*D^4*H^6 + 1128330*D^4*H^3 - 37050*D^2*H^6 + 2035800*D^2*H^3 - 22052250*D^2 - 14525*H^6 + 26979750*H^3 + 49116375
theorem integer6 (A H B D : ℝ) : residual A H B D 3 = (1 : ℝ)/7441875 * E6 A H B D := by
  norm_num [residual,moment,fitted,E6,Nat.factorial] <;> ring
def E7 (A H B D : ℝ) : ℝ := -578552*A^7 - 4049864*A^6*D*H + 15753240*A^5*B - 25684912*A^5*D^2*H^2 + 13535320*A^5*H^2 + 78766200*A^4*B*D*H + 203499120*A^4*D^3*H^3 - 223748440*A^4*D*H^3 + 4358361465*A^4*D - 81906120*A^3*B^2 - 426315780*A^3*B*D^2*H^2 + 583848180*A^3*B*H^2 - 449743140*A^3*D^4*H^4 + 581163000*A^3*D^2*H^4 + 3343841460*A^3*D^2*H - 151669180*A^3*H^4 + 14089604400*A^3*H - 245718360*A^2*B^2*D*H + 573095160*A^2*B*D^3*H^3 - 415562760*A^2*B*D*H^3 - 4779846450*A^2*B*D + 459436208*A^2*D^5*H^5 - 635390360*A^2*D^3*H^5 - 2501922060*A^2*D^3*H^2 + 163804560*A^2*D*H^5 + 28652090850*A^2*D*H^2 - 39706200*A*B^3 + 436001940*A*B^2*D^2*H^2 - 681720300*A*B^2*H^2 - 290353140*A*B*D^4*H^4 + 158128740*A*B*D^2*H^4 - 3493197900*A*B*D^2*H + 210990600*A*B*H^4 - 6066495000*A*B*H - 227078544*A*D^6*H^6 + 324082220*A*D^4*H^6 + 1111932360*A*D^4*H^3 - 86363640*A*D^2*H^6 + 1091191500*A*D^2*H^3 - 7450380000*A*D^2 - 14689900*A*H^6 + 15230322000*A*H^3 + 18557059500*A - 39706200*B^3*D*H - 182227320*B^2*D^3*H^3 + 100321200*B^2*D*H^3 + 1687361625*B^2*D + 46236960*B*D^5*H^5 + 31680*B*D^3*H^5 + 1017343800*B*D^3*H^2 - 30515400*B*D*H^5 - 5797190250*B*D*H^2 + 44085888*D^7*H^7 - 64070160*D^5*H^7 - 212037210*D^5*H^4 + 16532120*D^3*H^7 - 116899200*D^3*H^4 - 1704948750*D^3*H + 2873600*D*H^7 + 4687297875*D*H^4 + 12811628250*D*H
theorem integer7 (A H B D : ℝ) : residual A H B D 4 = (1 : ℝ)/818606250 * E7 A H B D := by
  norm_num [residual,moment,fitted,E7,Nat.factorial] <;> ring
def E8 (A H B D : ℝ) : ℝ := -598318*A^8 - 4786544*A^7*D*H + 8354070*A^6*B + 1253336*A^6*D^2*H^2 - 18006240*A^6*H^2 + 50124420*A^5*B*D*H + 382422832*A^5*D^3*H^3 - 415928640*A^5*D*H^3 + 12172506525*A^5*D - 10498275*A^4*B^2 - 1035722700*A^4*B*D^2*H^2 + 1161033750*A^4*B*H^2 - 1510179935*A^4*D^4*H^4 + 2102940050*A^4*D^2*H^4 + 12659223375*A^4*D^2*H - 634642375*A^4*H^4 + 48203309250*A^4*H - 41993100*A^3*B^2*D*H + 2266727100*A^3*B*D^3*H^3 - 2099645700*A^3*B*D*H^3 - 20119351050*A^3*B*D + 2478960792*A^3*D^5*H^5 - 3845611000*A^3*D^3*H^5 - 13361930100*A^3*D^3*H^2 + 1333144400*A^3*D*H^5 + 135086995350*A^3*D*H^2 + 9841500*A^2*B^3 + 955727100*A^2*B^2*D^2*H^2 - 1018716750*A^2*B^2*H^2 - 1868441850*A^2*B*D^4*H^4 + 1418225400*A^2*B*D^2*H^4 - 17483862150*A^2*B*D^2*H + 575527500*A^2*B*H^4 - 42874191000*A^2*B*H - 2078734504*A^2*D^6*H^6 + 3412465650*A^2*D^4*H^6 + 9299693700*A^2*D^4*H^3 - 1318935300*A^2*D^2*H^6 + 6713932050*A^2*D^2*H^3 - 51633976500*A^2*D^2 - 31548750*A^2*H^6 + 105711439500*A^2*H^3 + 104503061250*A^2 + 19683000*A*B^3*D*H - 1190465100*A*B^2*D^3*H^3 + 1148472000*A*B^2*D*H^3 + 29510740125*A*B^2*D + 601274520*A*B*D^5*H^5 - 19493100*A*B*D^3*H^5 + 10340670600*A*B*D^3*H^2 - 531657000*A*B*D*H^5 - 70698723750*A*B*D*H^2 + 883994496*A*D^7*H^7 - 1494271240*A*D^5*H^7 - 3382429050*A*D^5*H^4 + 596268200*A*D^3*H^7 - 820897200*A*D^3*H^4 - 18243771750*A*D^3*H + 9222000*A*D*H^7 + 65065858875*A*D*H^4 + 123981941250*A*D*H - 5726750625*B^4 - 289656000*B^3*D^2*H^2 + 299497500*B^3*H^2 + 392240475*B^2*D^4*H^4 - 353936250*B^2*D^2*H^4 + 4835912625*B^2*D^2*H - 48802500*B^2*H^4 + 24674827500*B^2*H - 43908480*B*D^6*H^6 - 162892950*B*D^4*H^6 - 2622925800*B*D^4*H^3 + 205780500*B*D^2*H^6 - 915725250*B*D^2*H^3 + 34357770000*B*D^2 + 9375000*B*H^6 - 16580700000*B*H^3 - 55265490000*B - 151972128*D^8*H^8 + 259727160*D^6*H^8 + 453637800*D^6*H^5 - 102753475*D^4*H^8 + 92381850*D^4*H^5 + 3166776000*D^4*H^2 - 5261750*D^2*H^8 + 717271875*D^2*H^5 - 845640000*D^2*H^2 - 338125*H^8 + 10909215000*H^5 + 50547948750*H^2
theorem integer8 (A H B D : ℝ) : residual A H B D 5 = (1 : ℝ)/1754156250 * E8 A H B D := by
  norm_num [residual,moment,fitted,E8,Nat.factorial] <;> ring
end
end PEqualNP.Outside.L_gct_236.MixedJets

namespace PEqualNP.Outside.L_gct_236.MixedEqual
set_option maxHeartbeats 0
def G4 (y z t : ℝ) : ℝ := (-58725*y^2 + 810*y + 162000*z + 251)
def G5 (y z t : ℝ) : ℝ := (-89100*y^2 - 810000*y*z + 8760*y + 891000*z + 212)
def G6 (y z t : ℝ) : ℝ := (49116375*t - 3742200*y^3 - 1597725*y^2 - 19780200*y*z + 246978*y - 22052250*z^2 + 30143880*z - 3821)
def G7 (y z t : ℝ) : ℝ := (18557059500*t - 39706200*y^3 + 1687361625*y^2*z - 81906120*y^2 - 4779846450*y*z + 15753240*y - 7450380000*z^2 + 4358361465*z - 578552)
def G8 (y z t : ℝ) : ℝ := (-55265490000*t*y + 104503061250*t - 5726750625*y^4 + 9841500*y^3 + 29510740125*y^2*z - 10498275*y^2 + 34357770000*y*z^2 - 20119351050*y*z + 8354070*y - 51633976500*z^2 + 12172506525*z - 598318)
theorem noNormalized (y z t : ℝ) (h4 : G4 y z t=0) (h5 : G5 y z t=0) (h6 : G6 y z t=0) (h7 : G7 y z t=0) : False := by
  unfold G4 at h4
  unfold G5 at h5
  unfold G6 at h6
  unfold G7 at h7
  have hz : z=((58725*y^2 - 810*y - 251) / 162000) := by linarith only [h4]
  rw [hz] at h5 h6 h7
  have ht : t=((417283700625*y^4 + 1559891965500*y^3 - 1361167565850*y^2 - 18225219780*y + 7283281681) / 7072758000000) := by linear_combination (1/49116375:ℝ)*h6
  rw [ht] at h7
  have no : (1:ℝ)=0 := by
    linear_combination ((-59396008831474815629814007125*y^3 - 243543078120693552200846603625*y^2 - 1239600721665777790105166895*y + 154539938498846487266928746221) / 31451493040149315984400089874432) * h5 + ((-4494977911940554510931250*y^2 - 336716765838580838789375*y + 3380542161701900661541625) / 5897154945027996747075016851456) * h7
  norm_num at no
def F4 (A B D : ℝ) : ℝ := 251*A^4 + 810*A^2*B + 162000*A*D - 58725*B^2
def F5 (A B D : ℝ) : ℝ := 212*A^5 + 8760*A^3*B + 891000*A^2*D - 89100*A*B^2 - 810000*B*D
def F6 (A B D : ℝ) : ℝ := -3821*A^6 + 246978*A^4*B + 30143880*A^3*D - 1597725*A^2*B^2 - 19780200*A*B*D - 3742200*B^3 - 22052250*D^2 + 49116375
def F7 (A B D : ℝ) : ℝ := -578552*A^7 + 15753240*A^5*B + 4358361465*A^4*D - 81906120*A^3*B^2 - 4779846450*A^2*B*D - 39706200*A*B^3 - 7450380000*A*D^2 + 18557059500*A + 1687361625*B^2*D
def F8 (A B D : ℝ) : ℝ := -598318*A^8 + 8354070*A^6*B + 12172506525*A^5*D - 10498275*A^4*B^2 - 20119351050*A^3*B*D + 9841500*A^2*B^3 - 51633976500*A^2*D^2 + 104503061250*A^2 + 29510740125*A*B^2*D - 5726750625*B^4 + 34357770000*B*D^2 - 55265490000*B
theorem noEqual (A B D : ℝ) (realNodes : 0 < A^2+2*B) (h4 : F4 A B D=0) (h5 : F5 A B D=0) (h6 : F6 A B D=0) (h7 : F7 A B D=0) : False := by
  by_cases az : A=0
  · subst A
    norm_num [F4] at h4
    nlinarith
  · apply noNormalized (B/A^2) (D/A^3) (1/A^6)
    · have eq : G4 (B/A^2) (D/A^3) (1/A^6) = F4 A B D / A^4 := by
        unfold G4 F4
        field_simp [az] <;> ring
      rw [eq,h4,zero_div]
    · have eq : G5 (B/A^2) (D/A^3) (1/A^6) = F5 A B D / A^5 := by
        unfold G5 F5
        field_simp [az] <;> ring
      rw [eq,h5,zero_div]
    · have eq : G6 (B/A^2) (D/A^3) (1/A^6) = F6 A B D / A^6 := by
        unfold G6 F6
        field_simp [az] <;> ring
      rw [eq,h6,zero_div]
    · have eq : G7 (B/A^2) (D/A^3) (1/A^6) = F7 A B D / A^7 := by
        unfold G7 F7
        field_simp [az] <;> ring
      rw [eq,h7,zero_div]
end PEqualNP.Outside.L_gct_236.MixedEqual

namespace PEqualNP.Outside.L_gct_236.MixedJets
open PEqualNP.Outside.L_gct_236.MixedEqual

/-- Equal node sums for the two simple cubands are incompatible with the required jets. -/
theorem noEqualNormalized (A B D a b c : ℝ) (nodes : 0 < A^2+2*B)
    (jets : ∀j : Fin 9,cube (double a b c) j.val=target A 0 B D j.val) : False := by
  have cond := necessary A 0 B D a b c jets
  apply noEqual A B D nodes
  · have z := cond 0
    change residual A 0 B D 1=0 at z
    have ee := integer4 A 0 B D
    have van : E4 A 0 B D=0 := by linarith only [z,ee]
    simpa [E4,F4] using van
  · have z := cond 1
    change residual A 0 B D 2=0 at z
    have ee := integer5 A 0 B D
    have van : E5 A 0 B D=0 := by linarith only [z,ee]
    simpa [E5,F5] using van
  · have z := cond 2
    change residual A 0 B D 3=0 at z
    have ee := integer6 A 0 B D
    have van : E6 A 0 B D=0 := by linarith only [z,ee]
    simpa [E6,F6] using van
  · have z := cond 3
    change residual A 0 B D 4=0 at z
    have ee := integer7 A 0 B D
    have van : E7 A 0 B D=0 := by linarith only [z,ee]
    simpa [E7,F7] using van
end PEqualNP.Outside.L_gct_236.MixedJets
