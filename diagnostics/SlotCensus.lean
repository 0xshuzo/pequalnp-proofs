import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9806.ThreeSlots

-- Inputs 0 and 1 are the leaf and neighbor. Input 2 stands for any original
-- core wire. Its low- and high-endpoint values on the neutral face are 0 and 1.
structure Step where
  op : Nat
  a : Nat
  b : Nat
def step (n code : Nat) : Step :=
  if code<n then ⟨2,code,code⟩ else
  let t := code-n
  ⟨t / (n*n),(t/n)%n,t%n⟩
structure Marks where
  prof : Nat
  leaves : Nat
def readMark (xs : List Marks) (i occurrence : Nat) : Marks :=
  if i=2 then ⟨2,1 <<< (occurrence+2)⟩ else xs.getD i ⟨0,0⟩
def extend (xs : List Marks) (s : Step) (k : Nat) : List Marks :=
  let a := readMark xs s.a (2*k)
  let b := readMark xs s.b (2*k+1)
  let c := if s.op=2 then 3 ^^^ a.prof else if s.op=0 then a.prof &&& b.prof else a.prof ||| b.prof
  xs ++ [⟨c,if s.op=2 then a.leaves else a.leaves ||| b.leaves⟩]
def binReads (s : Step) (i : Nat) : Bool := s.op != 2 && (s.a==i || s.b==i)
def onePure (u : Nat) := ((u/4) &&& (u/4-1))==0
def outputs (a b c : Nat) (leaf : Bool) : List Marks :=
  let w := [⟨if leaf then 3 else 0,1⟩,⟨0,2⟩,⟨2,0⟩]
  (extend (extend (extend w (step 3 a) 0) (step 4 b) 1) (step 5 c) 2).drop 3
def invIndex (a b c : Nat) := if (step 3 a).op=2 then 0 else if (step 4 b).op=2 then 1 else 2
def meaningful (a b c : Nat) (endpoints : List Marks) : Bool :=
  let gates := [step 3 a,step 4 b,step 5 c]
  let i := invIndex a b c
  gates.countP (fun g => g.op==2)==1 && gates.any (fun g => binReads g 0) &&
    gates.any (fun g => binReads g 1) &&
    ((endpoints.getD i ⟨0,0⟩).prof==2 || gates.any (fun g => binReads g (3+i)))
def uniqueExit (a b c : Nat) (leaf : Bool) : Bool :=
  let ends := outputs a b c leaf
  !meaningful a b c ends || (decide (ends.countP (fun m => m.prof==2) ≤ 1) &&
    ends.all (fun m => (m.leaves &&& 3) != 3 || onePure m.leaves))

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
theorem check0 : ∀ b : Fin 36, ∀ c : Fin 55, ∀ x : Bool, uniqueExit 0 b.val c.val x=true := by decide +kernel
theorem check1 : ∀ b : Fin 36, ∀ c : Fin 55, ∀ x : Bool, uniqueExit 1 b.val c.val x=true := by decide +kernel
theorem check2 : ∀ b : Fin 36, ∀ c : Fin 55, ∀ x : Bool, uniqueExit 2 b.val c.val x=true := by decide +kernel
theorem check3 : ∀ b : Fin 36, ∀ c : Fin 55, ∀ x : Bool, uniqueExit 3 b.val c.val x=true := by decide +kernel
theorem check4 : ∀ b : Fin 36, ∀ c : Fin 55, ∀ x : Bool, uniqueExit 4 b.val c.val x=true := by decide +kernel
theorem check5 : ∀ b : Fin 36, ∀ c : Fin 55, ∀ x : Bool, uniqueExit 5 b.val c.val x=true := by decide +kernel
theorem check6 : ∀ b : Fin 36, ∀ c : Fin 55, ∀ x : Bool, uniqueExit 6 b.val c.val x=true := by decide +kernel
theorem check7 : ∀ b : Fin 36, ∀ c : Fin 55, ∀ x : Bool, uniqueExit 7 b.val c.val x=true := by decide +kernel
theorem check8 : ∀ b : Fin 36, ∀ c : Fin 55, ∀ x : Bool, uniqueExit 8 b.val c.val x=true := by decide +kernel
theorem check9 : ∀ b : Fin 36, ∀ c : Fin 55, ∀ x : Bool, uniqueExit 9 b.val c.val x=true := by decide +kernel
theorem check10 : ∀ b : Fin 36, ∀ c : Fin 55, ∀ x : Bool, uniqueExit 10 b.val c.val x=true := by decide +kernel
theorem check11 : ∀ b : Fin 36, ∀ c : Fin 55, ∀ x : Bool, uniqueExit 11 b.val c.val x=true := by decide +kernel
theorem check12 : ∀ b : Fin 36, ∀ c : Fin 55, ∀ x : Bool, uniqueExit 12 b.val c.val x=true := by decide +kernel
theorem check13 : ∀ b : Fin 36, ∀ c : Fin 55, ∀ x : Bool, uniqueExit 13 b.val c.val x=true := by decide +kernel
theorem check14 : ∀ b : Fin 36, ∀ c : Fin 55, ∀ x : Bool, uniqueExit 14 b.val c.val x=true := by decide +kernel
theorem check15 : ∀ b : Fin 36, ∀ c : Fin 55, ∀ x : Bool, uniqueExit 15 b.val c.val x=true := by decide +kernel
theorem check16 : ∀ b : Fin 36, ∀ c : Fin 55, ∀ x : Bool, uniqueExit 16 b.val c.val x=true := by decide +kernel
theorem check17 : ∀ b : Fin 36, ∀ c : Fin 55, ∀ x : Bool, uniqueExit 17 b.val c.val x=true := by decide +kernel
theorem check18 : ∀ b : Fin 36, ∀ c : Fin 55, ∀ x : Bool, uniqueExit 18 b.val c.val x=true := by decide +kernel
theorem check19 : ∀ b : Fin 36, ∀ c : Fin 55, ∀ x : Bool, uniqueExit 19 b.val c.val x=true := by decide +kernel
theorem check20 : ∀ b : Fin 36, ∀ c : Fin 55, ∀ x : Bool, uniqueExit 20 b.val c.val x=true := by decide +kernel
theorem allInsertions (a : Fin 21) (b : Fin 36) (c : Fin 55) (x : Bool) :
    uniqueExit a.val b.val c.val x=true := by
  fin_cases a <;> first
  | exact check0 b c x
  | exact check1 b c x
  | exact check2 b c x
  | exact check3 b c x
  | exact check4 b c x
  | exact check5 b c x
  | exact check6 b c x
  | exact check7 b c x
  | exact check8 b c x
  | exact check9 b c x
  | exact check10 b c x
  | exact check11 b c x
  | exact check12 b c x
  | exact check13 b c x
  | exact check14 b c x
  | exact check15 b c x
  | exact check16 b c x
  | exact check17 b c x
  | exact check18 b c x
  | exact check19 b c x
  | exact check20 b c x
theorem budget (a : Fin 21) (b : Fin 36) (c : Fin 55) (x : Bool)
    (used : meaningful a.val b.val c.val (outputs a.val b.val c.val x)=true) :
    (outputs a.val b.val c.val x).countP (fun m => m.prof==2) ≤ 1 ∧
    ∀ m ∈ outputs a.val b.val c.val x, m.leaves &&& 3 = 3 → onePure m.leaves=true := by
  have result := allInsertions a b c x
  simp only [uniqueExit,used,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,Bool.or_eq_true,bne_iff_ne] at result
  exact ⟨result.1,fun m hm hh => (result.2 m hm).resolve_left (fun h => h hh)⟩
end PEqualNP.Outside.L_meta_9806.ThreeSlots
