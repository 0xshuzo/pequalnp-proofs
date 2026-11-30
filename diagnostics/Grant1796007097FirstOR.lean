import PEqualNP.Defs
namespace Sharp17147
open PEqualNP.CircuitLowerBounds
abbrev Bank := Nat → Bool
def gateValue (g : Gate) (x : Bank) : Bool := g.op.eval (g.inputs.map x)

def step (n : Nat) (g : Gate) (x : Bank) : Bank :=
  fun j => if j = n then gateValue g x else x j

def execute : (n : Nat) → List Gate → Bank → Bank
  | _, [], x => x
  | n, g :: gs, x => execute (n+1) gs (step n g x)

namespace Cut
def joins (gs : List Gate) : Nat :=
  (gs.map (fun g => match g.op with | .and => 1 | _ => 0)).sum

end Cut
namespace Choices
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.HeptadCover PEqualNP.GenericRejection
def code (n : Nat) (gs : List Gate) (x : Bank) : List Bool :=
  match gs with
  | [] => []
  | g::tail =>
    let b := code (n+1) tail (step n g x)
    match g.op with
    | .and => x (g.inputs.headD 0) :: b
    | _ => b
def meet0 (x y z : Bank) := ∀ j, x j=false → y j=false → z j=false

theorem intersectAnd (ins : List Nat) (fan : ins.length≤2) (x y z : Bank)
    (same : x (ins.headD 0)=y (ins.headD 0)) (link : meet0 x y z)
    (a : GateOp.and.eval (ins.map x)=false) (b : GateOp.and.eval (ins.map y)=false) :
    GateOp.and.eval (ins.map z)=false := by
  cases ins with
  | nil => simp [GateOp.eval] at a
  | cons i rest =>
    change x i=y i at same
    cases e : x i with
    | false =>
      have fail := link i e (same.symm.trans e)
      simp [GateOp.eval,fail]
    | true =>
      have ey := same.symm.trans e
      cases rest with
      | nil => simp [GateOp.eval,e] at a
      | cons j tail =>
        have len : tail.length = 0 := by simp only [List.length_cons] at fan; omega
        have nilTail := List.length_eq_zero_iff.mp len
        subst tail
        have a' : x j=false := by simpa [GateOp.eval,e] using a
        have b' : y j=false := by simpa [GateOp.eval,ey] using b
        have fail := link j a' b'
        simp [GateOp.eval,fail]

theorem retain (gs : List Gate) (n : Nat) (x y z : Bank)
    (hm : ∀ g∈gs, (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2)
    (codes : code n gs x = code n gs y) (init : meet0 x y z) :
    meet0 (execute n gs x) (execute n gs y) (execute n gs z) := by
  induction gs generalizing n x y z with
  | nil => exact init
  | cons g rest ih =>
    have h := hm g List.mem_cons_self
    have next : code (n+1) rest (step n g x)=code (n+1) rest (step n g y) := by
      rcases h.1 with op | op
      · exact (List.cons.inj (by simpa only [code,op] using codes)).2
      · simpa only [code,op] using codes
    apply ih (n+1) _ _ _ (fun g hg => hm g (List.mem_cons_of_mem _ hg)) next
    intro u au bu
    by_cases eq : u=n
    · subst u
      simp only [step,if_pos rfl] at au bu ⊢
      rcases h.1 with op|op
      · have first : x (g.inputs.headD 0)=y (g.inputs.headD 0) := by
          have both := codes
          simp only [code,op,List.cons.injEq] at both
          exact both.1
        change g.op.eval (g.inputs.map z)=false
        change g.op.eval (g.inputs.map x)=false at au
        change g.op.eval (g.inputs.map y)=false at bu
        rw [op] at au bu ⊢
        exact intersectAnd _ h.2 _ _ _ first init au bu
      · have criterion (w : Bank) : gateValue g w=false ↔ ∀ i∈g.inputs,w i=false := by simp [gateValue,op,GateOp.eval]
        exact (criterion z).mpr fun i hi => init i ((criterion x).mp au i hi) ((criterion y).mp bu i hi)
    · simp only [step,if_neg eq] at au bu ⊢
      exact init u au bu

theorem length_code (n : Nat) (gs : List Gate) (x : Bank) :
    (code n gs x).length = Cut.joins gs := by
  induction gs generalizing n x with
  | nil => rfl
  | cons g rest ih =>
    cases op : g.op <;> simp [code,op,Cut.joins,ih,Nat.add_comm]
end Choices

end Sharp17147

namespace Sharp17147.Operand
open PEqualNP.CircuitLowerBounds

variable {R P : Type*} [Fintype R] [DecidableEq R] [DecidableEq P]

def signal (x : R → Bank) (u : Nat) := Finset.univ.filter (fun a => x a u = true)
def represent (pin : P → Finset R) (x : R → Bank) :=
  ∀ u : Nat, ∃ S : Finset P, signal x u = S.biUnion pin

theorem anyRepresent (pin : P → Finset R) {x : R → Bank} (h : represent pin x) (ins : List Nat) :
    ∃ S : Finset P, ∀ r : R, (ins.map (x r)).any id = true ↔ r∈S.biUnion pin := by
  classical
  induction ins with
  | nil => exact ⟨∅, by simp⟩
  | cons i is ih =>
    obtain ⟨S,hS⟩:=h i
    obtain ⟨T,hT⟩:=ih
    refine ⟨S∪T, fun r => ?_⟩
    have eq : x r i=true ↔ r∈S.biUnion pin := by rw [←hS];simp [signal]
    simp only [List.map_cons,List.any_cons,id_eq,Bool.or_eq_true,Finset.biUnion_union,
      Finset.mem_union,eq,hT]

theorem propagate (pin : P → Finset R) (n : Nat) (gs : List Gate)
    (x : R → Bank) (init : represent pin x) (ops : ∀ g∈gs, g.op=.or) :
    represent pin (fun r => execute n gs (x r)) := by
  classical
  induction gs generalizing n x with
  | nil => exact init
  | cons g tail ih =>
    apply ih (n:=n+1) (x:=fun r => step n g (x r))
    · intro u
      by_cases h : u=n
      · subst u
        obtain ⟨S,hs⟩ := anyRepresent pin init g.inputs
        refine ⟨S, ?_⟩
        ext r
        simpa [signal,step,gateValue,ops g (by simp),GateOp.eval] using hs r
      · obtain ⟨S,w⟩:=init u
        exact ⟨S,by simpa [signal,step,h] using w⟩
    · intro k hk
      exact ops k (List.mem_cons_of_mem _ hk)

theorem orMeet (n : Nat) (gs : List Gate) (x y z : Bank)
    (h : Choices.meet0 x y z) (ops : ∀ g∈gs, g.op=.or) :
    Choices.meet0 (execute n gs x) (execute n gs y) (execute n gs z) := by
  induction gs generalizing n x y z with
  | nil => exact h
  | cons g tail ih =>
    apply ih (n:=n+1)
    · intro i a b
      by_cases e : i=n
      · subst i
        have aux (w : Bank) : step n g w n=false ↔ ∀ j∈g.inputs,w j=false := by
          simp [step,gateValue,ops g (by simp),GateOp.eval]
        exact (aux z).2 fun j hj => h j ((aux x).1 a j hj) ((aux y).1 b j hj)
      · simpa [step,e] using h i (by simpa [step,e] using a) (by simpa [step,e] using b)
    · intro k hk
      exact ops k (List.mem_cons_of_mem _ hk)
end Sharp17147.Operand
