import Mathlib

namespace MatchingRectangleFloor.PositiveThreshold
open Finset

inductive Tree (i : Type) where
  | var (v : i)
  | lit (b : Bool)
  | and (l r : Tree i)
  | or (l r : Tree i)

namespace Tree
variable {i : Type}

def val (x : i → Bool) : Tree i → Bool
  | .var v => x v
  | .lit b => b
  | .and l r => val x l && val x r
  | .or l r => val x l || val x r

def depth : Tree i → ℕ
  | .var _ | .lit _ => 0
  | .and l r | .or l r => max (depth l) (depth r)+1

def vote (a b c : Tree i) := or (or (and a b) (and a c)) (and b c)

theorem depth_vote {a b c : Tree i} {h:ℕ} (a0 : depth a ≤ h) (b0 : depth b ≤ h) (c0 : depth c ≤ h) :
    depth (vote a b c) ≤ h+3 := by simp only [vote,depth];omega

end Tree

end MatchingRectangleFloor.PositiveThreshold

namespace MatchingRectangleFloor.PositiveThreshold.Tree
variable {i : Type}

/-- Padded deterministic transcript. True selects the right subtree. -/
def tape : (n : ℕ) → Tree i → (i→Bool) → (i→Bool) → Fin n → Bool
  | 0, _, _, _ => Fin.elim0
  | _+1,.lit _,_,_ | _+1,.var _,_,_ => fun _ => false
  | n+1,.and a b,x,y => Fin.cons (a.val y) (tape n (if a.val y then b else a) x y)
  | n+1,.or a b,x,y => Fin.cons (!(a.val x)) (tape n (if a.val x then a else b) x y)

def read : (n : ℕ) → Tree i → (Fin n→Bool) → Option i
  | _,.var j,_ => some j
  | _,.lit _,_ => none
  | 0,_,_ => none
  | n+1,.and a b,w | n+1,.or a b,w => read n (if w 0 then b else a) (fun j => w j.succ)

private theorem equal_head {n:ℕ} {a b:Bool} {x y:Fin n→Bool} (h : Fin.cons a x=Fin.cons b y) : a=b := by
  simpa using congrFun h 0

private theorem equal_tail {n:ℕ} {a b:Bool} {x y:Fin n→Bool} (h : Fin.cons a x=Fin.cons b y) : x=y := by
  funext j
  simpa using congrFun h j.succ

theorem tape_cross (n:ℕ) (f : Tree i) (x₁ x₂ y₁ y₂ : i→Bool)
    (eq : tape n f x₁ y₁=tape n f x₂ y₂) : tape n f x₁ y₂=tape n f x₁ y₁ := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    cases f with
    | var j => rfl
    | lit v => rfl
    | and a b =>
      have same : a.val y₁ = a.val y₂ := equal_head eq
      have tail := equal_tail eq
      change tape n (if a.val y₁ then b else a) x₁ y₁=tape n (if a.val y₂ then b else a) x₂ y₂ at tail
      unfold tape
      rw [←same] at tail ⊢
      rw [ih _ tail]
    | or a b =>
      have rev : (!(a.val x₁))=(!(a.val x₂)) := equal_head eq
      have same : a.val x₁ = a.val x₂ := by simpa using congrArg (!·) rev
      have tail := equal_tail eq
      change tape n (if a.val x₁ then a else b) x₁ y₁=tape n (if a.val x₂ then a else b) x₂ y₂ at tail
      rw [←same] at tail
      unfold tape
      rw [ih _ tail]

theorem tape_answer (n : ℕ) (f : Tree i) (x y : i→Bool) (h : f.depth≤n)
    (hx : f.val x=true) (hy : f.val y=false) :
    ∃ j, read n f (tape n f x y)=some j ∧ x j=true ∧ y j=false := by
  induction n generalizing f with
  | zero =>
    cases f with
    | var j => exact ⟨j,rfl,hx,hy⟩
    | lit b => change b=true at hx; change b=false at hy; simp_all
    | and a b => simp [depth] at h
    | or a b => simp [depth] at h
  | succ n ih =>
    cases f with
    | var j => exact ⟨j,rfl,hx,hy⟩
    | lit b => change b=true at hx; change b=false at hy; simp_all
    | and a b =>
      have width : max a.depth b.depth ≤ n := Nat.le_of_succ_le_succ h
      have tx := Bool.and_eq_true_iff.mp hx
      cases row : a.val y with
      | false => simpa [tape,read,row] using ih a ((le_max_left _ _).trans width) tx.1 row
      | true =>
        have rb : b.val y=false := by simpa [val,row] using hy
        simpa [tape,read,row] using ih b ((le_max_right _ _).trans width) tx.2 rb
    | or a b =>
      have width : max a.depth b.depth ≤ n := Nat.le_of_succ_le_succ h
      have ty := Bool.or_eq_false_iff.mp hy
      cases row : a.val x with
      | false =>
        have rb : b.val x=true := by simpa [val,row] using hx
        simpa [tape,read,row] using ih b ((le_max_right _ _).trans width) rb ty.2
      | true => simpa [tape,read,row] using ih a ((le_max_left _ _).trans width) row ty.1

end MatchingRectangleFloor.PositiveThreshold.Tree
