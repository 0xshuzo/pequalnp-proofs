import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_10008.ThreeCuts

def distributions : Nat → Nat → List (List Nat)
  | 0, n => if n = 0 then [[]] else []
  | k+1,n => (List.range (n+1)).flatMap fun x =>
      (distributions k (n-x)).map (List.cons x)

theorem listed (xs : List Nat) : xs ∈ distributions xs.length xs.sum := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [List.length_cons, List.sum_cons, distributions, List.mem_flatMap, List.mem_map]
    refine ⟨x, List.mem_range.mpr (by omega), xs, ?_, rfl⟩
    simpa only [Nat.add_sub_cancel_left] using ih

def score (counts : List Nat) : Nat :=
  ((List.range 8).map fun i =>
    ((List.range 8).map fun j =>
      if i &&& j = i then 0 else counts.getD i 0 * counts.getD j 0).sum).sum

def stage (x : Nat) := (distributions 7 (6-x)).all fun s => decide (score (x::s) ≤ 24)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem s0 : stage 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem s1 : stage 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem s2 : stage 2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem s3 : stage 3 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem s4 : stage 4 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem s5 : stage 5 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem s6 : stage 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem six_directions (s : List Nat) (len : s.length = 8) (total : s.sum = 6) : score s ≤ 24 := by
  have member := listed s
  rw [len,total] at member
  change s ∈ (List.range 7).flatMap (fun x => (distributions 7 (6-x)).map (List.cons x)) at member
  obtain ⟨j,hj,hit⟩ := List.mem_flatMap.mp member
  obtain ⟨ys,hy,eq⟩ := List.mem_map.mp hit
  have bound : j < 7 := List.mem_range.mp hj
  have stage_row : stage j = true := by
    interval_cases j
    · exact s0
    · exact s1
    · exact s2
    · exact s3
    · exact s4
    · exact s5
    · exact s6
  have included : score (j::ys) ≤ 24 := of_decide_eq_true (List.all_eq_true.mp stage_row ys hy)
  rw [←eq]
  exact included
end PEqualNP.Outside.L_meta_10008.ThreeCuts
