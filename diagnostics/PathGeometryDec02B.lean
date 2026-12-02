import PEqualNP.Outside.L_meta_9752
namespace PEqualNP.Outside.HeawoodPathGeometry
open PEqualNP.Outside.L_meta_9752.Engine
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
def full (x : Nat → Bool) : Bool := (x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)
def projection (p i : Nat) : Nat := (((#[#[0,0,5,2,1,3,4,0,7,8,11,10,9,6],#[0,5,0,4,1,3,2,7,0,9,11,10,8,6],#[0,2,5,0,3,1,4,0,7,10,11,8,6,9],#[0,5,1,4,0,2,3,7,11,9,0,8,10,6],#[0,5,3,4,2,0,1,7,11,6,0,10,8,9],#[0,5,2,4,3,1,0,7,0,6,11,8,10,9],#[0,11,8,7,9,10,6,0,0,1,2,5,4,3],#[0,11,10,7,6,8,9,0,2,3,0,5,4,1],#[0,10,11,9,6,8,7,2,0,4,0,5,3,1],#[5,0,0,4,2,3,1,7,6,11,9,10,8,0],#[2,0,5,0,4,1,3,0,9,11,10,8,6,7],#[5,0,2,4,0,1,3,7,9,11,6,8,10,0],#[5,0,3,4,1,0,2,7,9,0,6,10,8,11],#[5,0,1,4,3,2,0,7,6,0,9,8,10,11],#[11,0,10,7,9,8,6,0,1,0,3,5,4,2],#[11,0,8,7,6,10,9,0,3,2,1,5,4,0],#[10,0,11,9,7,8,6,2,1,0,4,5,3,0],#[5,4,0,0,3,2,1,7,6,10,9,11,0,8],#[5,2,0,3,0,1,4,9,7,10,6,8,11,0],#[5,3,0,2,1,0,4,9,7,8,6,10,0,11],#[2,5,0,3,4,1,0,9,0,6,10,8,11,7],#[11,10,0,6,9,8,7,1,0,4,3,5,0,2],#[11,8,0,9,6,10,7,3,0,4,1,5,2,0],#[10,11,0,6,7,8,9,1,2,3,4,5,0,0],#[5,4,3,0,0,1,2,7,9,10,6,0,11,8],#[5,4,2,0,1,0,3,7,9,8,6,11,0,10],#[5,4,1,0,2,3,0,7,6,8,9,0,11,10],#[11,7,10,0,8,9,6,0,1,5,3,0,2,4],#[11,7,8,0,10,6,9,0,3,5,1,2,0,4],#[10,9,11,0,8,7,6,2,1,5,4,0,0,3],#[2,5,4,3,0,0,1,9,10,6,0,11,8,7],#[5,3,4,2,0,1,0,9,7,11,6,0,10,8],#[11,10,9,6,0,7,8,1,3,4,0,0,5,2],#[11,8,6,9,0,7,10,3,1,4,0,2,5,0],#[10,11,7,6,0,9,8,1,4,3,2,0,5,0],#[5,2,4,3,1,0,0,9,7,0,6,11,8,10],#[11,8,10,9,7,0,6,3,1,0,0,5,2,4],#[10,11,8,6,9,0,7,1,4,0,2,5,0,3],#[11,10,8,6,7,0,9,1,3,2,0,5,0,4],#[11,8,7,9,10,6,0,3,0,0,1,2,5,4],#[11,10,7,6,8,9,0,1,0,2,3,0,5,4],#[10,11,9,6,8,7,0,1,2,0,4,0,5,3]]) : Array (Array Nat)).getD p #[]).getD i 0
theorem path0 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 0 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 0 && x 0) || (x 0 && x 7) || (x 0 && x 11) || (x 0 && x 0) || (x 0 && x 8) || (x 0 && x 6) || (x 5 && x 7) || (x 5 && x 9) || (x 5 && x 6) || (x 2 && x 0) || (x 2 && x 10) || (x 2 && x 9) || (x 1 && x 11) || (x 1 && x 10) || (x 1 && x 6) || (x 3 && x 8) || (x 3 && x 11) || (x 3 && x 9) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path1 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 1 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 0 && x 7) || (x 0 && x 0) || (x 0 && x 11) || (x 5 && x 7) || (x 5 && x 9) || (x 5 && x 6) || (x 0 && x 0) || (x 0 && x 8) || (x 0 && x 6) || (x 4 && x 7) || (x 4 && x 10) || (x 4 && x 8) || (x 1 && x 11) || (x 1 && x 10) || (x 1 && x 6) || (x 3 && x 9) || (x 3 && x 11) || (x 3 && x 8) || (x 2 && x 0) || (x 2 && x 9) || (x 2 && x 10)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path2 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 2 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 0 && x 0) || (x 0 && x 7) || (x 0 && x 11) || (x 2 && x 0) || (x 2 && x 10) || (x 2 && x 9) || (x 5 && x 7) || (x 5 && x 6) || (x 5 && x 9) || (x 0 && x 0) || (x 0 && x 8) || (x 0 && x 6) || (x 3 && x 11) || (x 3 && x 8) || (x 3 && x 9) || (x 1 && x 10) || (x 1 && x 11) || (x 1 && x 6) || (x 4 && x 7) || (x 4 && x 10) || (x 4 && x 8)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path3 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 3 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 0 && x 7) || (x 0 && x 11) || (x 0 && x 0) || (x 5 && x 7) || (x 5 && x 9) || (x 5 && x 6) || (x 1 && x 11) || (x 1 && x 10) || (x 1 && x 6) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 0 && x 0) || (x 0 && x 8) || (x 0 && x 6) || (x 2 && x 9) || (x 2 && x 0) || (x 2 && x 10) || (x 3 && x 11) || (x 3 && x 9) || (x 3 && x 8)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path4 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 4 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 0 && x 7) || (x 0 && x 11) || (x 0 && x 0) || (x 5 && x 7) || (x 5 && x 6) || (x 5 && x 9) || (x 3 && x 11) || (x 3 && x 8) || (x 3 && x 9) || (x 4 && x 7) || (x 4 && x 10) || (x 4 && x 8) || (x 2 && x 0) || (x 2 && x 10) || (x 2 && x 9) || (x 0 && x 6) || (x 0 && x 0) || (x 0 && x 8) || (x 1 && x 11) || (x 1 && x 6) || (x 1 && x 10)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path5 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 5 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 0 && x 7) || (x 0 && x 0) || (x 0 && x 11) || (x 5 && x 7) || (x 5 && x 6) || (x 5 && x 9) || (x 2 && x 0) || (x 2 && x 10) || (x 2 && x 9) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 3 && x 11) || (x 3 && x 8) || (x 3 && x 9) || (x 1 && x 6) || (x 1 && x 11) || (x 1 && x 10) || (x 0 && x 0) || (x 0 && x 6) || (x 0 && x 8)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path6 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 6 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 0 && x 0) || (x 0 && x 0) || (x 0 && x 2) || (x 11 && x 0) || (x 11 && x 1) || (x 11 && x 3) || (x 8 && x 0) || (x 8 && x 4) || (x 8 && x 3) || (x 7 && x 0) || (x 7 && x 5) || (x 7 && x 4) || (x 9 && x 2) || (x 9 && x 5) || (x 9 && x 3) || (x 10 && x 1) || (x 10 && x 2) || (x 10 && x 4) || (x 6 && x 0) || (x 6 && x 1) || (x 6 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path7 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 7 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 0 && x 0) || (x 0 && x 2) || (x 0 && x 0) || (x 11 && x 0) || (x 11 && x 3) || (x 11 && x 1) || (x 10 && x 2) || (x 10 && x 4) || (x 10 && x 1) || (x 7 && x 0) || (x 7 && x 5) || (x 7 && x 4) || (x 6 && x 0) || (x 6 && x 5) || (x 6 && x 1) || (x 8 && x 3) || (x 8 && x 0) || (x 8 && x 4) || (x 9 && x 2) || (x 9 && x 3) || (x 9 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path8 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 8 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 0 && x 2) || (x 0 && x 0) || (x 0 && x 0) || (x 10 && x 2) || (x 10 && x 4) || (x 10 && x 1) || (x 11 && x 0) || (x 11 && x 3) || (x 11 && x 1) || (x 9 && x 2) || (x 9 && x 5) || (x 9 && x 3) || (x 6 && x 0) || (x 6 && x 5) || (x 6 && x 1) || (x 8 && x 4) || (x 8 && x 0) || (x 8 && x 3) || (x 7 && x 0) || (x 7 && x 4) || (x 7 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path9 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 9 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 7) || (x 5 && x 6) || (x 5 && x 9) || (x 0 && x 7) || (x 0 && x 11) || (x 0 && x 0) || (x 0 && x 6) || (x 0 && x 8) || (x 0 && x 0) || (x 4 && x 7) || (x 4 && x 10) || (x 4 && x 8) || (x 2 && x 9) || (x 2 && x 10) || (x 2 && x 0) || (x 3 && x 11) || (x 3 && x 9) || (x 3 && x 8) || (x 1 && x 6) || (x 1 && x 11) || (x 1 && x 10)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path10 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 10 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 2 && x 0) || (x 2 && x 9) || (x 2 && x 10) || (x 0 && x 0) || (x 0 && x 11) || (x 0 && x 7) || (x 5 && x 9) || (x 5 && x 6) || (x 5 && x 7) || (x 0 && x 0) || (x 0 && x 8) || (x 0 && x 6) || (x 4 && x 10) || (x 4 && x 8) || (x 4 && x 7) || (x 1 && x 11) || (x 1 && x 10) || (x 1 && x 6) || (x 3 && x 9) || (x 3 && x 11) || (x 3 && x 8)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path11 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 11 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 7) || (x 5 && x 9) || (x 5 && x 6) || (x 0 && x 7) || (x 0 && x 11) || (x 0 && x 0) || (x 2 && x 9) || (x 2 && x 10) || (x 2 && x 0) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 0 && x 6) || (x 0 && x 8) || (x 0 && x 0) || (x 1 && x 11) || (x 1 && x 6) || (x 1 && x 10) || (x 3 && x 9) || (x 3 && x 11) || (x 3 && x 8)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path12 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 12 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 7) || (x 5 && x 9) || (x 5 && x 6) || (x 0 && x 7) || (x 0 && x 0) || (x 0 && x 11) || (x 3 && x 9) || (x 3 && x 8) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 10) || (x 4 && x 8) || (x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 0 && x 0) || (x 0 && x 6) || (x 0 && x 8) || (x 2 && x 9) || (x 2 && x 0) || (x 2 && x 10)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path13 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 13 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 7) || (x 5 && x 6) || (x 5 && x 9) || (x 0 && x 7) || (x 0 && x 0) || (x 0 && x 11) || (x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 3 && x 9) || (x 3 && x 8) || (x 3 && x 11) || (x 2 && x 0) || (x 2 && x 9) || (x 2 && x 10) || (x 0 && x 6) || (x 0 && x 0) || (x 0 && x 8)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path14 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 14 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 0) || (x 11 && x 1) || (x 11 && x 3) || (x 0 && x 0) || (x 0 && x 0) || (x 0 && x 2) || (x 10 && x 1) || (x 10 && x 4) || (x 10 && x 2) || (x 7 && x 0) || (x 7 && x 5) || (x 7 && x 4) || (x 9 && x 3) || (x 9 && x 5) || (x 9 && x 2) || (x 8 && x 0) || (x 8 && x 3) || (x 8 && x 4) || (x 6 && x 1) || (x 6 && x 0) || (x 6 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path15 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 15 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 0) || (x 11 && x 3) || (x 11 && x 1) || (x 0 && x 0) || (x 0 && x 2) || (x 0 && x 0) || (x 8 && x 3) || (x 8 && x 4) || (x 8 && x 0) || (x 7 && x 0) || (x 7 && x 5) || (x 7 && x 4) || (x 6 && x 1) || (x 6 && x 5) || (x 6 && x 0) || (x 10 && x 2) || (x 10 && x 1) || (x 10 && x 4) || (x 9 && x 3) || (x 9 && x 2) || (x 9 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path16 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 16 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 10 && x 2) || (x 10 && x 1) || (x 10 && x 4) || (x 0 && x 2) || (x 0 && x 0) || (x 0 && x 0) || (x 11 && x 1) || (x 11 && x 3) || (x 11 && x 0) || (x 9 && x 2) || (x 9 && x 5) || (x 9 && x 3) || (x 7 && x 4) || (x 7 && x 5) || (x 7 && x 0) || (x 8 && x 0) || (x 8 && x 4) || (x 8 && x 3) || (x 6 && x 1) || (x 6 && x 0) || (x 6 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path17 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 17 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 7) || (x 5 && x 6) || (x 5 && x 9) || (x 4 && x 7) || (x 4 && x 10) || (x 4 && x 8) || (x 0 && x 6) || (x 0 && x 0) || (x 0 && x 8) || (x 0 && x 7) || (x 0 && x 11) || (x 0 && x 0) || (x 3 && x 9) || (x 3 && x 11) || (x 3 && x 8) || (x 2 && x 10) || (x 2 && x 9) || (x 2 && x 0) || (x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path18 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 18 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 9) || (x 5 && x 7) || (x 5 && x 6) || (x 2 && x 9) || (x 2 && x 10) || (x 2 && x 0) || (x 0 && x 7) || (x 0 && x 11) || (x 0 && x 0) || (x 3 && x 9) || (x 3 && x 8) || (x 3 && x 11) || (x 0 && x 6) || (x 0 && x 8) || (x 0 && x 0) || (x 1 && x 10) || (x 1 && x 6) || (x 1 && x 11) || (x 4 && x 7) || (x 4 && x 10) || (x 4 && x 8)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path19 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 19 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 9) || (x 5 && x 7) || (x 5 && x 6) || (x 3 && x 9) || (x 3 && x 8) || (x 3 && x 11) || (x 0 && x 7) || (x 0 && x 0) || (x 0 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 2 && x 0) || (x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 0 && x 8) || (x 0 && x 6) || (x 0 && x 0) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path20 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 20 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 2 && x 9) || (x 2 && x 0) || (x 2 && x 10) || (x 5 && x 9) || (x 5 && x 6) || (x 5 && x 7) || (x 0 && x 0) || (x 0 && x 11) || (x 0 && x 7) || (x 3 && x 9) || (x 3 && x 8) || (x 3 && x 11) || (x 4 && x 10) || (x 4 && x 8) || (x 4 && x 7) || (x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 0 && x 0) || (x 0 && x 6) || (x 0 && x 8)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path21 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 21 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 1) || (x 11 && x 0) || (x 11 && x 3) || (x 10 && x 1) || (x 10 && x 4) || (x 10 && x 2) || (x 0 && x 0) || (x 0 && x 0) || (x 0 && x 2) || (x 6 && x 1) || (x 6 && x 5) || (x 6 && x 0) || (x 9 && x 3) || (x 9 && x 5) || (x 9 && x 2) || (x 8 && x 4) || (x 8 && x 3) || (x 8 && x 0) || (x 7 && x 0) || (x 7 && x 4) || (x 7 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path22 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 22 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 3) || (x 11 && x 0) || (x 11 && x 1) || (x 8 && x 3) || (x 8 && x 4) || (x 8 && x 0) || (x 0 && x 0) || (x 0 && x 2) || (x 0 && x 0) || (x 9 && x 3) || (x 9 && x 5) || (x 9 && x 2) || (x 6 && x 1) || (x 6 && x 5) || (x 6 && x 0) || (x 10 && x 4) || (x 10 && x 1) || (x 10 && x 2) || (x 7 && x 0) || (x 7 && x 4) || (x 7 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path23 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 23 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 10 && x 1) || (x 10 && x 2) || (x 10 && x 4) || (x 11 && x 1) || (x 11 && x 3) || (x 11 && x 0) || (x 0 && x 2) || (x 0 && x 0) || (x 0 && x 0) || (x 6 && x 1) || (x 6 && x 5) || (x 6 && x 0) || (x 7 && x 4) || (x 7 && x 5) || (x 7 && x 0) || (x 8 && x 3) || (x 8 && x 4) || (x 8 && x 0) || (x 9 && x 2) || (x 9 && x 3) || (x 9 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path24 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 24 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 7) || (x 5 && x 9) || (x 5 && x 6) || (x 4 && x 7) || (x 4 && x 10) || (x 4 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 3 && x 8) || (x 0 && x 7) || (x 0 && x 0) || (x 0 && x 11) || (x 0 && x 6) || (x 0 && x 0) || (x 0 && x 8) || (x 1 && x 10) || (x 1 && x 6) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 2 && x 0)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path25 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 25 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 7) || (x 5 && x 9) || (x 5 && x 6) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 2 && x 9) || (x 2 && x 0) || (x 2 && x 10) || (x 0 && x 7) || (x 0 && x 11) || (x 0 && x 0) || (x 1 && x 6) || (x 1 && x 11) || (x 1 && x 10) || (x 0 && x 8) || (x 0 && x 6) || (x 0 && x 0) || (x 3 && x 9) || (x 3 && x 8) || (x 3 && x 11)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path26 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 26 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 7) || (x 5 && x 6) || (x 5 && x 9) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 1 && x 6) || (x 1 && x 11) || (x 1 && x 10) || (x 0 && x 7) || (x 0 && x 0) || (x 0 && x 11) || (x 2 && x 9) || (x 2 && x 0) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 0 && x 6) || (x 0 && x 8) || (x 0 && x 0)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path27 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 27 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 0) || (x 11 && x 1) || (x 11 && x 3) || (x 7 && x 0) || (x 7 && x 5) || (x 7 && x 4) || (x 10 && x 1) || (x 10 && x 2) || (x 10 && x 4) || (x 0 && x 0) || (x 0 && x 0) || (x 0 && x 2) || (x 8 && x 3) || (x 8 && x 0) || (x 8 && x 4) || (x 9 && x 5) || (x 9 && x 3) || (x 9 && x 2) || (x 6 && x 1) || (x 6 && x 5) || (x 6 && x 0)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path28 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 28 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 0) || (x 11 && x 3) || (x 11 && x 1) || (x 7 && x 0) || (x 7 && x 5) || (x 7 && x 4) || (x 8 && x 3) || (x 8 && x 0) || (x 8 && x 4) || (x 0 && x 0) || (x 0 && x 2) || (x 0 && x 0) || (x 10 && x 1) || (x 10 && x 2) || (x 10 && x 4) || (x 6 && x 5) || (x 6 && x 1) || (x 6 && x 0) || (x 9 && x 3) || (x 9 && x 5) || (x 9 && x 2)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path29 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 29 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 10 && x 2) || (x 10 && x 1) || (x 10 && x 4) || (x 9 && x 2) || (x 9 && x 5) || (x 9 && x 3) || (x 11 && x 1) || (x 11 && x 0) || (x 11 && x 3) || (x 0 && x 2) || (x 0 && x 0) || (x 0 && x 0) || (x 8 && x 4) || (x 8 && x 0) || (x 8 && x 3) || (x 7 && x 5) || (x 7 && x 4) || (x 7 && x 0) || (x 6 && x 1) || (x 6 && x 5) || (x 6 && x 0)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path30 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 30 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 2 && x 9) || (x 2 && x 10) || (x 2 && x 0) || (x 5 && x 9) || (x 5 && x 6) || (x 5 && x 7) || (x 4 && x 10) || (x 4 && x 8) || (x 4 && x 7) || (x 3 && x 9) || (x 3 && x 11) || (x 3 && x 8) || (x 0 && x 0) || (x 0 && x 11) || (x 0 && x 7) || (x 0 && x 6) || (x 0 && x 0) || (x 0 && x 8) || (x 1 && x 10) || (x 1 && x 6) || (x 1 && x 11)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path31 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 31 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 9) || (x 5 && x 7) || (x 5 && x 6) || (x 3 && x 9) || (x 3 && x 11) || (x 3 && x 8) || (x 4 && x 7) || (x 4 && x 10) || (x 4 && x 8) || (x 2 && x 9) || (x 2 && x 0) || (x 2 && x 10) || (x 0 && x 6) || (x 0 && x 0) || (x 0 && x 8) || (x 1 && x 11) || (x 1 && x 6) || (x 1 && x 10) || (x 0 && x 7) || (x 0 && x 11) || (x 0 && x 0)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path32 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 32 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 1) || (x 11 && x 3) || (x 11 && x 0) || (x 10 && x 1) || (x 10 && x 4) || (x 10 && x 2) || (x 9 && x 3) || (x 9 && x 5) || (x 9 && x 2) || (x 6 && x 1) || (x 6 && x 0) || (x 6 && x 5) || (x 0 && x 0) || (x 0 && x 0) || (x 0 && x 2) || (x 7 && x 4) || (x 7 && x 0) || (x 7 && x 5) || (x 8 && x 3) || (x 8 && x 4) || (x 8 && x 0)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path33 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 33 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 3) || (x 11 && x 1) || (x 11 && x 0) || (x 8 && x 3) || (x 8 && x 4) || (x 8 && x 0) || (x 6 && x 1) || (x 6 && x 5) || (x 6 && x 0) || (x 9 && x 3) || (x 9 && x 2) || (x 9 && x 5) || (x 0 && x 0) || (x 0 && x 2) || (x 0 && x 0) || (x 7 && x 4) || (x 7 && x 0) || (x 7 && x 5) || (x 10 && x 1) || (x 10 && x 4) || (x 10 && x 2)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path34 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 34 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 10 && x 1) || (x 10 && x 4) || (x 10 && x 2) || (x 11 && x 1) || (x 11 && x 3) || (x 11 && x 0) || (x 7 && x 4) || (x 7 && x 5) || (x 7 && x 0) || (x 6 && x 1) || (x 6 && x 0) || (x 6 && x 5) || (x 0 && x 2) || (x 0 && x 0) || (x 0 && x 0) || (x 9 && x 3) || (x 9 && x 2) || (x 9 && x 5) || (x 8 && x 4) || (x 8 && x 3) || (x 8 && x 0)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path35 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 35 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 9) || (x 5 && x 7) || (x 5 && x 6) || (x 2 && x 9) || (x 2 && x 0) || (x 2 && x 10) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 3 && x 9) || (x 3 && x 11) || (x 3 && x 8) || (x 1 && x 6) || (x 1 && x 11) || (x 1 && x 10) || (x 0 && x 0) || (x 0 && x 6) || (x 0 && x 8) || (x 0 && x 7) || (x 0 && x 0) || (x 0 && x 11)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path36 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 36 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 3) || (x 11 && x 1) || (x 11 && x 0) || (x 8 && x 3) || (x 8 && x 0) || (x 8 && x 4) || (x 10 && x 1) || (x 10 && x 2) || (x 10 && x 4) || (x 9 && x 3) || (x 9 && x 5) || (x 9 && x 2) || (x 7 && x 0) || (x 7 && x 5) || (x 7 && x 4) || (x 0 && x 0) || (x 0 && x 0) || (x 0 && x 2) || (x 6 && x 1) || (x 6 && x 0) || (x 6 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path37 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 37 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 10 && x 1) || (x 10 && x 4) || (x 10 && x 2) || (x 11 && x 1) || (x 11 && x 0) || (x 11 && x 3) || (x 8 && x 4) || (x 8 && x 0) || (x 8 && x 3) || (x 6 && x 1) || (x 6 && x 5) || (x 6 && x 0) || (x 9 && x 2) || (x 9 && x 5) || (x 9 && x 3) || (x 0 && x 0) || (x 0 && x 2) || (x 0 && x 0) || (x 7 && x 4) || (x 7 && x 0) || (x 7 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path38 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 38 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 1) || (x 11 && x 3) || (x 11 && x 0) || (x 10 && x 1) || (x 10 && x 2) || (x 10 && x 4) || (x 8 && x 3) || (x 8 && x 0) || (x 8 && x 4) || (x 6 && x 1) || (x 6 && x 5) || (x 6 && x 0) || (x 7 && x 0) || (x 7 && x 5) || (x 7 && x 4) || (x 0 && x 2) || (x 0 && x 0) || (x 0 && x 0) || (x 9 && x 3) || (x 9 && x 2) || (x 9 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path39 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 39 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 3) || (x 11 && x 0) || (x 11 && x 1) || (x 8 && x 3) || (x 8 && x 0) || (x 8 && x 4) || (x 7 && x 0) || (x 7 && x 5) || (x 7 && x 4) || (x 9 && x 3) || (x 9 && x 2) || (x 9 && x 5) || (x 10 && x 1) || (x 10 && x 2) || (x 10 && x 4) || (x 6 && x 0) || (x 6 && x 1) || (x 6 && x 5) || (x 0 && x 0) || (x 0 && x 0) || (x 0 && x 2)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path40 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 40 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 1) || (x 11 && x 0) || (x 11 && x 3) || (x 10 && x 1) || (x 10 && x 2) || (x 10 && x 4) || (x 7 && x 0) || (x 7 && x 5) || (x 7 && x 4) || (x 6 && x 1) || (x 6 && x 0) || (x 6 && x 5) || (x 8 && x 3) || (x 8 && x 0) || (x 8 && x 4) || (x 9 && x 2) || (x 9 && x 3) || (x 9 && x 5) || (x 0 && x 0) || (x 0 && x 2) || (x 0 && x 0)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path41 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 41 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 10 && x 1) || (x 10 && x 2) || (x 10 && x 4) || (x 11 && x 1) || (x 11 && x 0) || (x 11 && x 3) || (x 9 && x 2) || (x 9 && x 5) || (x 9 && x 3) || (x 6 && x 1) || (x 6 && x 0) || (x 6 && x 5) || (x 8 && x 4) || (x 8 && x 0) || (x 8 && x 3) || (x 7 && x 0) || (x 7 && x 4) || (x 7 && x 5) || (x 0 && x 2) || (x 0 && x 0) || (x 0 && x 0)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem all_paths (p : Fin 42) (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection p.val i)) = edge (fun j => x (j.val+1)) := by
  fin_cases p
  · exact path0 x z
  · exact path1 x z
  · exact path2 x z
  · exact path3 x z
  · exact path4 x z
  · exact path5 x z
  · exact path6 x z
  · exact path7 x z
  · exact path8 x z
  · exact path9 x z
  · exact path10 x z
  · exact path11 x z
  · exact path12 x z
  · exact path13 x z
  · exact path14 x z
  · exact path15 x z
  · exact path16 x z
  · exact path17 x z
  · exact path18 x z
  · exact path19 x z
  · exact path20 x z
  · exact path21 x z
  · exact path22 x z
  · exact path23 x z
  · exact path24 x z
  · exact path25 x z
  · exact path26 x z
  · exact path27 x z
  · exact path28 x z
  · exact path29 x z
  · exact path30 x z
  · exact path31 x z
  · exact path32 x z
  · exact path33 x z
  · exact path34 x z
  · exact path35 x z
  · exact path36 x z
  · exact path37 x z
  · exact path38 x z
  · exact path39 x z
  · exact path40 x z
  · exact path41 x z
def symmetry (k i : Nat) : Nat := (((#[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13],#[0,1,5,3,6,2,4,7,10,13,8,11,12,9],#[0,2,1,6,4,5,3,8,7,12,10,11,9,13],#[0,2,3,6,5,4,1,8,7,13,10,9,11,12],#[0,2,4,6,1,3,5,8,10,12,7,9,11,13],#[0,2,5,6,3,1,4,8,10,13,7,11,9,12],#[0,3,2,1,5,4,6,7,8,11,10,9,13,12],#[1,0,2,3,6,5,4,7,13,10,9,11,12,8],#[1,0,5,3,4,2,6,7,9,8,13,11,12,10],#[1,2,0,4,6,5,3,13,7,12,9,11,10,8],#[1,2,3,4,5,6,0,13,7,8,9,10,11,12],#[1,2,5,4,3,0,6,13,9,8,7,11,10,12],#[1,2,6,4,0,3,5,13,9,12,7,10,11,8],#[1,3,2,0,5,6,4,7,13,11,9,10,8,12],#[1,3,5,0,2,4,6,7,9,11,13,8,10,12],#[1,5,0,6,4,2,3,9,7,12,13,11,8,10],#[1,5,2,6,3,0,4,9,13,10,7,11,8,12],#[1,5,3,6,2,4,0,9,7,10,13,8,11,12],#[1,5,4,6,0,3,2,9,13,12,7,8,11,10],#[2,0,1,6,3,5,4,8,13,10,12,11,9,7],#[2,0,3,6,1,4,5,8,12,10,13,9,11,7],#[2,0,4,6,5,3,1,8,13,7,12,9,11,10],#[2,0,5,6,4,1,3,8,12,7,13,11,9,10],#[2,1,0,4,3,5,6,13,8,9,12,11,10,7],#[2,1,3,4,0,6,5,13,12,9,8,10,11,7],#[2,1,5,4,6,0,3,13,12,7,8,11,10,9],#[2,1,6,4,5,3,0,13,8,7,12,10,11,9],#[2,3,0,5,1,4,6,12,8,11,13,9,10,7],#[2,3,1,5,0,6,4,12,13,11,8,10,9,7],#[2,3,4,5,6,0,1,12,13,7,8,9,10,11],#[2,3,6,5,4,1,0,12,8,7,13,10,9,11],#[2,4,0,1,5,3,6,13,8,11,12,9,7,10],#[2,4,3,1,6,0,5,13,12,10,8,9,7,11],#[2,4,5,1,0,6,3,13,12,11,8,7,9,10],#[2,4,6,1,3,5,0,13,8,10,12,7,9,11],#[2,5,0,3,4,1,6,12,8,9,13,11,7,10],#[2,5,1,3,6,0,4,12,13,10,8,11,7,9],#[2,5,4,3,0,6,1,12,13,9,8,7,11,10],#[2,5,6,3,1,4,0,12,8,10,13,7,11,9],#[2,6,1,0,5,3,4,8,13,11,12,10,7,9],#[2,6,3,0,4,1,5,8,12,9,13,10,7,11],#[2,6,4,0,3,5,1,8,13,9,12,7,10,11],#[2,6,5,0,1,4,3,8,12,11,13,7,10,9],#[3,0,2,1,6,4,5,7,12,10,11,9,13,8],#[3,1,2,0,4,6,5,7,12,9,11,10,8,13],#[3,2,0,5,6,4,1,12,7,13,11,9,10,8],#[3,2,1,5,4,6,0,12,7,8,11,10,9,13],#[3,2,4,5,1,0,6,12,11,8,7,9,10,13],#[3,2,6,5,0,1,4,12,11,13,7,10,9,8],#[7,8,9,10,11,12,13,0,1,2,3,4,5,6],#[7,8,11,10,9,13,12,0,3,2,1,5,4,6],#[7,8,12,10,13,9,11,0,3,6,1,4,5,2],#[7,8,13,10,12,11,9,0,1,6,3,5,4,2],#[7,9,8,13,11,12,10,1,0,5,3,4,2,6],#[7,9,11,13,8,10,12,1,3,5,0,2,4,6],#[7,11,8,12,9,13,10,3,0,4,1,5,2,6],#[7,11,9,12,8,10,13,3,1,4,0,2,5,6],#[7,11,10,12,13,9,8,3,0,6,1,2,5,4],#[7,11,13,12,10,8,9,3,1,6,0,5,2,4],#[7,13,8,9,12,11,10,1,0,4,3,5,6,2],#[7,13,11,9,10,8,12,1,3,2,0,5,6,4],#[8,7,9,10,13,12,11,0,6,3,2,4,5,1],#[8,7,11,10,12,13,9,0,6,1,2,5,4,3],#[8,9,7,11,13,12,10,6,0,5,2,4,3,1],#[8,9,10,11,12,13,7,6,0,1,2,3,4,5],#[8,9,12,11,10,7,13,6,2,1,0,4,3,5],#[8,9,13,11,7,10,12,6,2,5,0,3,4,1],#[8,10,9,7,12,13,11,0,6,4,2,3,1,5],#[8,10,11,7,13,12,9,0,6,5,2,1,3,4],#[8,11,7,9,12,13,10,6,0,4,2,5,1,3],#[8,11,10,9,13,12,7,6,0,3,2,1,5,4],#[8,11,12,9,7,10,13,6,2,4,0,1,5,3],#[8,11,13,9,10,7,12,6,2,3,0,5,1,4],#[9,7,8,13,10,12,11,1,6,3,5,4,2,0],#[9,7,11,13,12,10,8,1,6,0,5,2,4,3],#[9,8,7,11,10,12,13,6,1,2,5,4,3,0],#[9,8,10,11,7,13,12,6,5,2,1,3,4,0],#[9,8,12,11,13,7,10,6,5,0,1,4,3,2],#[9,8,13,11,12,10,7,6,1,0,5,3,4,2],#[9,11,7,8,12,10,13,6,1,4,5,2,0,3],#[9,11,10,8,13,7,12,6,5,3,1,2,0,4],#[9,11,12,8,7,13,10,6,5,4,1,0,2,3],#[9,11,13,8,10,12,7,6,1,3,5,0,2,4],#[9,13,8,7,12,10,11,1,6,4,5,3,0,2],#[9,13,11,7,10,12,8,1,6,2,5,0,3,4],#[11,7,8,12,10,13,9,3,6,1,4,5,2,0],#[11,7,9,12,13,10,8,3,6,0,4,2,5,1],#[11,7,10,12,8,9,13,3,4,1,6,2,5,0],#[11,7,13,12,9,8,10,3,4,0,6,5,2,1],#[11,8,7,9,10,13,12,6,3,2,4,5,1,0],#[11,8,10,9,7,12,13,6,4,2,3,1,5,0],#[11,8,12,9,13,10,7,6,3,0,4,1,5,2],#[11,8,13,9,12,7,10,6,4,0,3,5,1,2],#[11,9,7,8,13,10,12,6,3,5,4,2,0,1],#[11,9,10,8,12,7,13,6,4,1,3,2,0,5],#[11,9,12,8,10,13,7,6,3,1,4,0,2,5],#[11,9,13,8,7,12,10,6,4,5,3,0,2,1],#[11,12,8,7,13,10,9,3,6,5,4,1,0,2],#[11,12,9,7,10,13,8,3,6,2,4,0,1,5],#[11,12,10,7,9,8,13,3,4,2,6,1,0,5],#[11,12,13,7,8,9,10,3,4,5,6,0,1,2]]) : Array (Array Nat)).getD k #[]).getD i 0
def representative (a b : Nat) : Nat := (((#[#[0,0,2,6,4,5,3,0,2,0,4,3,2,1],#[7,0,19,43,20,22,21,7,8,21,7,20,19,19],#[9,23,0,31,27,35,45,15,9,23,9,27,31,23],#[13,44,39,0,42,40,41,13,14,40,13,41,39,39],#[12,24,28,33,0,48,37,18,12,24,12,33,28,24],#[11,25,36,32,47,0,29,16,11,25,11,29,32,25],#[10,26,46,34,38,30,0,17,10,26,10,34,30,26],#[49,61,49,67,50,51,52,0,49,62,50,68,67,61],#[53,53,63,59,55,57,64,53,0,64,55,70,69,63],#[74,74,86,91,88,77,78,74,78,0,77,91,92,86],#[54,54,56,60,66,65,58,54,56,65,0,71,72,66],#[81,95,98,84,81,100,82,84,82,95,81,0,98,96],#[79,93,79,83,99,80,97,83,79,94,80,97,0,93],#[73,73,75,89,76,87,85,73,75,85,76,90,89,0]]) : Array (Array Nat)).getD a #[]).getD b 0
def incident (a b : Nat) : Bool := (a==0 && b==7) || (b==0 && a==7) || (a==0 && b==8) || (b==0 && a==8) || (a==0 && b==10) || (b==0 && a==10) || (a==1 && b==7) || (b==1 && a==7) || (a==1 && b==9) || (b==1 && a==9) || (a==1 && b==13) || (b==1 && a==13) || (a==2 && b==8) || (b==2 && a==8) || (a==2 && b==12) || (b==2 && a==12) || (a==2 && b==13) || (b==2 && a==13) || (a==3 && b==7) || (b==3 && a==7) || (a==3 && b==11) || (b==3 && a==11) || (a==3 && b==12) || (b==3 && a==12) || (a==4 && b==10) || (b==4 && a==10) || (a==4 && b==11) || (b==4 && a==11) || (a==4 && b==13) || (b==4 && a==13) || (a==5 && b==9) || (b==5 && a==9) || (a==5 && b==10) || (b==5 && a==10) || (a==5 && b==12) || (b==5 && a==12) || (a==6 && b==8) || (b==6 && a==8) || (a==6 && b==9) || (b==6 && a==9) || (a==6 && b==11) || (b==6 && a==11)
def validSymmetry (k : Nat) : Bool := (List.range 14).all fun i => symmetry k i < 14 && (List.range 14).all fun j => (i == j) == (symmetry k i == symmetry k j) && incident i j == incident (symmetry k i) (symmetry k j)
def canonical (a b : Nat) : Bool := let k := representative a b; a == b || (symmetry k a == 0 && [1,7,9].contains (symmetry k b))
theorem automorphisms0 : (#[0,1,2,3] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms4 : (#[4,5,6,7] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms8 : (#[8,9,10,11] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms12 : (#[12,13,14,15] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms16 : (#[16,17,18,19] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms20 : (#[20,21,22,23] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms24 : (#[24,25,26,27] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms28 : (#[28,29,30,31] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms32 : (#[32,33,34,35] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms36 : (#[36,37,38,39] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms40 : (#[40,41,42,43] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms44 : (#[44,45,46,47] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms48 : (#[48,49,50,51] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms52 : (#[52,53,54,55] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms56 : (#[56,57,58,59] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms60 : (#[60,61,62,63] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms64 : (#[64,65,66,67] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms68 : (#[68,69,70,71] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms72 : (#[72,73,74,75] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms76 : (#[76,77,78,79] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms80 : (#[80,81,82,83] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms84 : (#[84,85,86,87] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms88 : (#[88,89,90,91] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms92 : (#[92,93,94,95] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms96 : (#[96,97,98,99] : Array Nat).all validSymmetry = true := by decide +kernel
theorem automorphisms100 : (#[100] : Array Nat).all validSymmetry = true := by decide +kernel
theorem every_pair : (List.range 14).all (fun a => (List.range 14).all (canonical a)) = true := by decide +kernel
end PEqualNP.Outside.HeawoodPathGeometry
