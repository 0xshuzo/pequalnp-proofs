import PEqualNP.Defs

namespace JointCost9822
def norm (v : Nat) := if v.testBit 0 then v ^^^ 255 else v
def options (a b : Nat) : List Nat :=
  [norm (a &&& b),norm (a ||| b),norm (a &&& (255 ^^^ b)),norm (b &&& (255 ^^^ a))]
def next (bank : List Nat) : List Nat :=
  ((bank.flatMap (fun a => bank.flatMap (options a))).eraseDups).filter (fun c => !bank.contains c)
def raw : List Nat := [0,170,204,240]
def doneAt (targets bank : List Nat) := targets.all (fun v => bank.contains (norm v))
def possible (targets : List Nat) : Nat → List Nat → Bool
  | 0,bank => doneAt targets bank
  | n+1,bank => doneAt targets bank || (next bank).any (fun c => possible targets n (c::bank))
inductive Build (targets : List Nat) : Nat → List Nat → Prop
  | done {n bank} : doneAt targets bank=true → Build targets n bank
  | step {n bank c} : c∈next bank → Build targets n (c::bank) → Build targets (n+1) bank
theorem reflects {targets bank n} (h : Build targets n bank) : possible targets n bank=true := by
  induction h with
  | @done n bank h => cases n <;> simp [possible,h]
  | step hc _ ih =>
    simp only [possible,Bool.or_eq_true]
    exact Or.inr (List.any_eq_true.mpr ⟨_,hc,ih⟩)
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
theorem fee0 : ¬ Build [176,236] 3 raw := by
  intro h
  have impossible : possible [176,236] 3 raw=false := by decide +kernel
  have ok := reflects h
  rw [impossible] at ok
  contradiction
theorem fee1 : ¬ Build [92,176] 3 raw := by
  intro h
  have impossible : possible [92,176] 3 raw=false := by decide +kernel
  have ok := reflects h
  rw [impossible] at ok
  contradiction
theorem fee2 : ¬ Build [92,236] 3 raw := by
  intro h
  have impossible : possible [92,236] 3 raw=false := by decide +kernel
  have ok := reflects h
  rw [impossible] at ok
  contradiction
theorem fee3 : ¬ Build [232] 3 raw := by
  intro h
  have impossible : possible [232] 3 raw=false := by decide +kernel
  have ok := reflects h
  rw [impossible] at ok
  contradiction
theorem fee4 : ¬ Build [184] 2 raw := by
  intro h
  have impossible : possible [184] 2 raw=false := by decide +kernel
  have ok := reflects h
  rw [impossible] at ok
  contradiction
theorem fee5 : ¬ Build [102] 2 raw := by
  intro h
  have impossible : possible [102] 2 raw=false := by decide +kernel
  have ok := reflects h
  rw [impossible] at ok
  contradiction

def edgeMasks : List Nat := [6,24,17,33,66,132,264,528,160,640,576,320,288]
def pad (a : Fin 8) (b : Fin 4) : Nat :=
  (a.val &&& 1) ||| ((a.val &&& 2) <<< 1) ||| ((a.val &&& 4) <<< 3) |||
    ((b.val &&& 1) <<< 1) ||| ((b.val &&& 2) <<< 6)
def point (a : Fin 8) (b : Fin 4) := edgeMasks.any (fun m => (pad a b &&& m)==m)
def tag (a : Fin 8) : Fin 4 := ![0,0,2,2,1,3,2,3] a
def chosen (i : Fin 4) : Fin 8 := ![0,4,2,5] i
theorem sameRows : ∀ a b, point a b=point (chosen (tag a)) b := by decide +kernel
theorem distinctRows : ∀ i j : Fin 4, (∀ b, point (chosen i) b=point (chosen j) b) → i=j := by
  decide +kernel
theorem fourCodes (h : Fin 8 → Fin 4) (g : Fin 4 → Fin 4 → Bool)
    (rep : ∀ a b, point a b=g (h a) b) :
    ∃ p : Fin 4 → Fin 4, (∀ i j, p i=p j → i=j) ∧ ∀ a, h a=p (tag a) := by
  let p (i : Fin 4) := h (chosen i)
  have inj : Function.Injective p := by
    intro i j eq
    apply distinctRows i j
    intro b
    simp only [p] at eq
    rw [rep,rep,eq]
  refine ⟨p,fun _ _ => inj,?_⟩
  have onto : Function.Surjective p := Finite.surjective_of_injective inj
  intro a
  obtain ⟨i,eq⟩ := onto (h a)
  have same : i=tag a := by
    apply distinctRows
    intro b
    have e : point (chosen i) b=point a b := by
      change h (chosen i)=h a at eq
      rw [rep,rep,eq]
    exact e.trans (sameRows a b)
  exact eq.symm.trans (congrArg p same)
def wire (h : Fin 8 → Fin 4) (bit : Nat) : Nat :=
  ∑ x : Fin 8, if (h x).val.testBit bit then 1 <<< x.val else 0
def pairGoal (h : Fin 8 → Fin 4) : List Nat :=
  [min (norm (wire h 0)) (norm (wire h 1)), max (norm (wire h 0)) (norm (wire h 1))]
theorem shapes : ∀ p : Fin 4 → Fin 4, (∀ i j, p i=p j → i=j) →
    pairGoal (fun a => p (tag a))=[176,236] ∨
    pairGoal (fun a => p (tag a))=[92,176] ∨ pairGoal (fun a => p (tag a))=[92,236] := by
  decide +kernel
theorem producerBill (h : Fin 8 → Fin 4) (g : Fin 4 → Fin 4 → Bool)
    (rep : ∀ a b, point a b=g (h a) b) : ¬Build (pairGoal h) 3 raw := by
  obtain ⟨p,inj,each⟩ := fourCodes h g rep
  have eq : h=(fun a => p (tag a)) := funext each
  rw [eq]
  rcases shapes p inj with a|b|c
  · rw [a]; exact fee0
  · rw [b]; exact fee1
  · rw [c]; exact fee2
end JointCost9822
