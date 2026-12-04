import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_238.EndpointArithmetic
open Polynomial
variable {K : Type*} [Field K]
abbrev P := Polynomial K
theorem fermat_wronskian (A B D : P (K:=K)) (three : (3:K)≠0)
    (eq : A^3+B^3=D^3) :
    A^2*(derivative A*B-A*derivative B)=D^2*(derivative D*B-D*derivative B) := by
  have der := congrArg derivative eq
  simp only [derivative_add,derivative_pow] at der
  norm_num at der
  have cm : (C (3:K):K[X])=3 := Polynomial.C_eq_natCast 3
  rw [cm] at der
  have h : (3 : K[X])*(A^2*(derivative A*B-A*derivative B)) =
      (3 : K[X])*(D^2*(derivative D*B-D*derivative B)) := by
    linear_combination B*der-3*derivative B*eq
  have ne : (3 : K[X])≠0 := by
    intro bad
    have := congrArg (fun p : K[X] => p.coeff 0) bad
    exact three (by simpa using this)
  exact mul_left_cancel₀ ne h

def armTest (A B Z : List ℕ) : Bool := Id.run do
  let pair := A.filter fun x => x ∈ B
  let all := (A++B++Z).eraseDups
  for h in pair do
    for z in Z do
      for d in A++B do
        if h != z && 2*h+d == 3*z then return false
    if h ∈ Z then
      for l in pair++Z do
        for d in all do
          if l < h && h+d == 2*l then return false
  return true

def shapeTest (A B Z : List ℕ) : Bool := Id.run do
  let common := A.filter fun x => x ∈ B ∧ x ∈ Z
  let repeated := (A.filter fun x => x ∈ B ∨ x ∈ Z)++(B.filter fun x => x ∈ Z)
  for h in common do
    for l in repeated do
      for d in A++B++Z do
        if h != l && h+d == 2*l then return false
  return armTest A B Z && armTest B Z A && armTest Z A B

def cubeModes (A : List ℕ) : List ℕ :=
  A.flatMap fun x => A.flatMap fun y => A.map fun z => x+y+z

def layoutTest (A B Z : List ℕ) (k : ℕ) : Bool :=
  shapeTest A B Z && ((cubeModes A++cubeModes B++cubeModes Z).eraseDups.length == k)

theorem checked_layouts : (layoutTest [0, 2, 5, 6] [0, 4, 5, 7] [0, 1, 3, 8] 22 &&
    layoutTest [0, 1, 5, 6] [0, 1, 2, 4] [1, 3, 5, 7] 20 &&
    layoutTest [0, 3, 7, 8] [1, 6, 7, 8] [2, 3, 6, 7] 21 &&
    layoutTest [0, 1, 5, 6] [0, 1, 5, 8] [1, 3, 4, 7] 20 &&
    layoutTest [0, 1, 5, 6] [1, 3, 5, 6] [0, 1, 2, 8] 20 &&
    layoutTest [0, 3, 4, 5] [0, 4, 5, 7] [0, 2, 3, 7] 20 &&
    layoutTest [0, 4, 5, 6] [0, 4, 5, 6] [0, 1, 3, 7] 20 &&
    layoutTest [0, 1, 5, 6] [0, 1, 5, 8] [0, 1, 4, 7] 21 &&
    layoutTest [0, 1, 2, 5] [0, 1, 5, 7] [1, 2, 5, 6] 21 &&
    layoutTest [0, 3, 6, 7] [0, 3, 7, 8] [3, 6, 7, 8] 21 &&
    layoutTest [0, 1, 5, 7] [0, 1, 5, 7] [0, 1, 4, 6] 21 &&
    layoutTest [0, 1, 4, 5] [0, 1, 5, 6] [0, 1, 5, 7] 21 &&
    layoutTest [1, 2, 5, 6] [1, 2, 5, 6] [0, 1, 5, 6] 19) = true := by decide +kernel

end PEqualNP.Outside.L_gct_238.EndpointArithmetic
