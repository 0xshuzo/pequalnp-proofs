import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_120.Oldest
def axis : List (Nat × Bool) := [(7,false), (56,false), (448,false), (3584,false), (9,true), (65,true), (72,true), (513,true), (520,true), (576,true), (18,true), (130,true), (144,true), (1026,true), (1040,true), (1152,true), (36,true), (260,true), (288,true), (2052,true), (2080,true), (2304,true)]
def violates (x : Nat) (s : Nat × Bool) : Bool := (x &&& s.1) == (if s.2 then s.1 else 0)
def labels (x : Nat) : List Nat :=
  ((List.range 22).filter (fun i => violates x (axis.getD i (0,false)))).map (fun i => i+1)
def privatePoints : List Nat := [672, 644, 532, 84, 1289, 1121, 1100, 673, 652, 596, 786, 674, 660, 1122, 1108, 1164, 676, 788, 802, 2132, 2146, 2314]

end PEqualNP.Outside.L_pcx_120.Oldest
namespace PEqualNP.Outside.L_pcx_118.Linear

def smear (s a : Nat) : Nat := a ^^^ (a >>> s)

def parity (a q : Nat) : Bool :=
  (smear 1 (smear 2 (smear 4 (smear 8 (a &&& q))))).testBit 0

theorem smear_xor (s a b : Nat) :
    smear s (a ^^^ b) = smear s a ^^^ smear s b := by
  simp only [smear, Nat.shiftRight_xor_distrib]
  ac_rfl

theorem parity_left (a b q : Nat) :
    parity (a ^^^ b) q = (parity a q ^^ parity b q) := by
  simp only [parity, Nat.and_xor_distrib_right, smear_xor, Nat.testBit_xor]


end PEqualNP.Outside.L_pcx_118.Linear



namespace PhaseCut.Literal
def privatePoints : List (Nat × Bool × List Nat) := [(7,false,[672, 784, 1120, 1288, 2128, 2184]), (56,false,[644, 770, 1092, 1281, 2114, 2177]), (448,false,[532, 546, 1036, 1057, 2058, 2065]), (3584,false,[84, 98, 140, 161, 266, 273]), (9,true,[1289, 2185]), (65,true,[1121, 2129]), (72,true,[1100, 2122]), (513,true,[673, 785]), (520,true,[652, 778]), (576,true,[596, 610]), (18,true,[786, 2130]), (130,true,[674, 2186]), (144,true,[660, 2193]), (1026,true,[1122, 1290]), (1040,true,[1108, 1297]), (1152,true,[1164, 1185]), (36,true,[676, 1124]), (260,true,[788, 1292]), (288,true,[802, 1313]), (2052,true,[2132, 2188]), (2080,true,[2146, 2209]), (2304,true,[2314, 2321])]
def fault (x m : Nat) (b : Bool) := (x &&& m) == (if b then m else 0)
def recAt (i : Fin 22) := privatePoints.getD i.val (0,false,[])
def axisList := privatePoints.map (fun (m,b,_) => (m,b))
def litLabels (x : Nat) :=
  ((List.range 22).filter (fun i => fault x (axisList.getD i (0,false)).1
    (axisList.getD i (0,false)).2)).map (fun i => i+1)
def isUnique (i : Fin 22) (x : Nat) := ∀ k ∈ litLabels x, k=i.val+1
structure Options (par : Nat → Nat → Bool) (f m n : Nat) (s t : Bool) (owner : Fin 22→Nat) : Prop where
  routed : ∀ x, ∃ i : Fin 22, i.val+1∈litLabels x ∧
    ((owner i=0 ∧ ∀ y, isUnique i y → par x f=par y f) ∨
     (owner i=1 ∧ par x m=s ∧ ∀ y,isUnique i y → par y m=s) ∨
     (owner i=2 ∧ par x n=t ∧ ∀ y,isUnique i y → par y n=t))


end PhaseCut.Literal

namespace PhaseCut.Literal
open PEqualNP.Outside.L_pcx_118.Linear
abbrev Claim := Fin 22 × Nat
def home (i : Fin 22) := PEqualNP.Outside.L_pcx_120.Oldest.privatePoints.getD i.val 0
private theorem uniqueHome : ∀ i : Fin 22, (litLabels (home i)).all (fun k => k==i.val+1)=true := by decide +kernel
theorem home_only (i : Fin 22) : isUnique i (home i) := by
  intro k hk
  exact beq_iff_eq.mp (List.all_eq_true.mp (uniqueHome i) k hk)
def offer (f m n : Nat) (s t : Bool) (x : Nat) := (List.finRange 22).flatMap fun i =>
  if i.val+1 ∈ litLabels x then
    (if parity x f=parity (home i) f then [((i,0) : Claim)] else []) ++
    (if parity x m=s ∧ parity (home i) m=s then [((i,1) : Claim)] else []) ++
    (if parity x n=t ∧ parity (home i) n=t then [((i,2) : Claim)] else [])
  else []
theorem offer_real {f m n : Nat} {s t : Bool} {own : Fin 22→Nat} (real : Options parity f m n s t own)
    (x : Nat) : ∃ u ∈ offer f m n s t x, own u.1=u.2 := by
  obtain ⟨i,fail,fees⟩ := real.routed x
  have make (k : Nat) (fee : own i=k)
      (mem : (i,k) ∈ (if parity x f=parity (home i) f then [((i,0) : Claim)] else []) ++
      (if parity x m=s ∧ parity (home i) m=s then [((i,1) : Claim)] else []) ++
      (if parity x n=t ∧ parity (home i) n=t then [((i,2) : Claim)] else [])) :
      ∃ u ∈ offer f m n s t x, own u.1=u.2 := by
    refine ⟨(i,k),List.mem_flatMap.mpr ⟨i,by simp,?_⟩,fee⟩
    simpa only [if_pos fail] using mem
  rcases fees with ⟨fee,stable⟩ | ⟨fee,here,stable⟩ | ⟨fee,here,stable⟩
  · apply make 0 fee
    simp [stable _ (home_only i)]
  · apply make 1 fee
    simp [here,stable _ (home_only i)]
  · apply make 2 fee
    simp [here,stable _ (home_only i)]
def compatible (u v : Claim) := decide (u.1=v.1 → u.2=v.2)
def coherent (A B C : List Claim) :=
  A.any fun a => B.any fun b => C.any fun c => compatible a b && compatible a c && compatible b c
theorem retain {f m n : Nat} {s t : Bool} {own : Fin 22→Nat} (real : Options parity f m n s t own)
    (x y z : Nat) : coherent (offer f m n s t x) (offer f m n s t y) (offer f m n s t z)=true := by
  obtain ⟨a,ha,pa⟩ := offer_real real x
  obtain ⟨b,hb,pb⟩ := offer_real real y
  obtain ⟨c,hc,pc⟩ := offer_real real z
  have pair (u v : Claim) (p : own u.1=u.2) (q : own v.1=v.2) :
      compatible u v=true := decide_eq_true (fun e => p.symm.trans ((congrArg own e).trans q))
  exact List.any_eq_true.mpr ⟨a,ha,List.any_eq_true.mpr ⟨b,hb,List.any_eq_true.mpr
    ⟨c,hc,by simp [pair a b pa pb,pair a c pa pc,pair b c pb pc]⟩⟩⟩
def roots : Array Nat := #[7,56,448,3584]
def normals : Array Nat := #[113,897,7169,126,910,7182,15,897,7169,126,1008,7280,15,113,7169,910,1008,8064,15,113,897,7182,7280,8064]
def triples : Array (Nat×Nat×Nat) := #[(3,3,3),(3,3,3),(3,3,3),(70,518,14),(67,67,67),(515,515,515),(3,3,3),(3,3,3),(3,3,3),(11,11,11),(14,518,70),(515,515,515),(3,3,3),(3,3,3),(3,3,3),(11,11,11),(67,67,67),(14,70,518),(70,518,14),(11,11,11),(11,11,11),(11,11,11),(75,75,75),(523,523,523),(67,67,67),(14,518,70),(67,67,67),(75,75,75),(67,67,67),(579,579,579),(515,515,515),(515,515,515),(14,70,518),(523,523,523),(579,579,579),(515,515,515),(24,24,24),(24,24,24),(24,24,24),(112,560,14),(88,88,88),(536,536,536),(24,24,24),(24,24,24),(24,24,24),(25,25,25),(28,560,112),(536,536,536),(24,24,24),(24,24,24),(24,24,24),(25,25,25),(88,88,88),(28,112,560),(112,560,14),(25,25,25),(25,25,25),(25,25,25),(89,89,89),(537,537,537),(88,88,88),(28,560,112),(88,88,88),(89,89,89),(88,88,88),(600,600,600),(536,536,536),(536,536,536),(28,112,560),(537,537,537),(600,600,600),(536,536,536),(192,192,192),(192,192,192),(192,192,192),(224,896,70),(200,200,200),(704,704,704),(192,192,192),(192,192,192),(192,192,192),(193,193,193),(196,896,112),(704,704,704),(192,192,192),(192,192,192),(192,192,192),(193,193,193),(200,200,200),(196,224,896),(224,896,70),(193,193,193),(193,193,193),(193,193,193),(201,201,201),(705,705,705),(200,200,200),(196,896,112),(200,200,200),(201,201,201),(200,200,200),(712,712,712),(704,704,704),(704,704,704),(196,224,896),(705,705,705),(712,712,712),(704,704,704),(1536,1536,1536),(1536,1536,1536),(1536,1536,1536),(1568,1792,518),(1544,1544,1544),(1600,1600,1600),(1536,1536,1536),(1536,1536,1536),(1536,1536,1536),(1537,1537,1537),(1540,1792,560),(1600,1600,1600),(1536,1536,1536),(1536,1536,1536),(1536,1536,1536),(1537,1537,1537),(1544,1544,1544),(1540,1568,896),(1568,1792,518),(1537,1537,1537),(1537,1537,1537),(1537,1537,1537),(1545,1545,1545),(1601,1601,1601),(1544,1544,1544),(1540,1792,560),(1544,1544,1544),(1545,1545,1545),(1544,1544,1544),(1608,1608,1608),(1600,1600,1600),(1600,1600,1600),(1540,1568,896),(1601,1601,1601),(1608,1608,1608),(1600,1600,1600)]
def headOf (r : Fin 4) := roots[r.val]?.getD 0
def dirOf (r : Fin 4) (i : Fin 6) := normals[6*r.val+i.val]?.getD 0
def pointsOf (r : Fin 4) (i j : Fin 6) := triples[36*r.val+6*i.val+j.val]?.getD (0,0,0)
def badTable (r : Fin 4) (i j : Fin 6) :=
  let p:=pointsOf r i j
  let a:=dirOf r i
  let b:=dirOf r j
  let test:=offer (headOf r) (a/2) (b/2) (a%2==1) (b%2==1)
  coherent (test p.1) (test p.2.1) (test p.2.2)
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
private theorem rows : ∀ r : Fin 4,∀ i j : Fin 6,badTable r i j=false := by decide +kernel
theorem last144 (r : Fin 4) (i j : Fin 6) (own : Fin 22→Nat) :
    ¬ Options parity (headOf r) (dirOf r i/2) (dirOf r j/2)
      (dirOf r i%2==1) (dirOf r j%2==1) own := by
  intro real
  have h := retain real (pointsOf r i j).1 (pointsOf r i j).2.1 (pointsOf r i j).2.2
  change badTable r i j=true at h
  rw [rows] at h
  contradiction
end PhaseCut.Literal
