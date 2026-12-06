import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26781

def neighbors : List (List Nat) := [[1,2,4,6], [2,3], [1,3], [1,2,4,5,7], [1,7], [0,1,2,3], [4,7], [1,2]]
def A (i j : Fin 8) : Prop := j.val ∈ neighbors.getD i.val []
instance (i j : Fin 8) : Decidable (A i j) := by unfold A; infer_instance
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_fact : ∀ a : Fin 8, A 0 a → ∀ b : Fin 8, A a b → ∀ c : Fin 8, A b c → ∀ d : Fin 8, A c d → ∀ u : Fin 8, A 7 u → ∀ v : Fin 8, A u v →
  ([0,a,b,c,d] : List (Fin 8)).any (fun x => ([7,u,v] : List (Fin 8)).contains x) := by decide +kernel

theorem bound_next (a b : Nat) (h : b ∈ neighbors.getD a []) : b < 8 := by
  by_cases ha : a < 8
  · interval_cases a <;> simp [neighbors] at h <;> omega
  · have hh : neighbors.getD a [] = [] := by apply List.getD_eq_default; simp [neighbors]; omega
    rw [hh] at h
    simp at h

theorem full (p q : Nat → Nat) (hp : p 0 = 0) (hq : q 0 = 7)
    (step : ∀ i, p (i+1) ∈ neighbors.getD (p i) [] ∧ q (i+1) ∈ neighbors.getD (q i) [])
    (disj : ∀ i j, p i ≠ q j) : False := by
  have p01 := (step 0).1
  have p12 := (step 1).1
  have p23 := (step 2).1
  have p34 := (step 3).1
  have q01 := (step 0).2
  have q12 := (step 1).2
  have ha := bound_next _ _ p01
  have hb := bound_next _ _ p12
  have hc := bound_next _ _ p23
  have hd := bound_next _ _ p34
  have hu := bound_next _ _ q01
  have hv := bound_next _ _ q12
  let a : Fin 8 := ⟨p 1, ha⟩
  let b : Fin 8 := ⟨p 2, hb⟩
  let c : Fin 8 := ⟨p 3, hc⟩
  let d : Fin 8 := ⟨p 4, hd⟩
  let u : Fin 8 := ⟨q 1, hu⟩
  let v : Fin 8 := ⟨q 2, hv⟩
  have aa : A 0 a := by simpa [A, a, hp] using p01
  have ab : A a b := by simpa [A, a, b] using p12
  have ac : A b c := by simpa [A, b, c] using p23
  have ad : A c d := by simpa [A, c, d] using p34
  have au : A 7 u := by simpa [A, u, hq] using q01
  have av : A u v := by simpa [A, u, v] using q12
  have hit := finite_fact a aa b ab c ac d ad u au v av
  have neq : ∀ (i : Fin 5) (j : Fin 3), p i.val ≠ q j.val := fun i j => disj i.val j.val
  simp [a,b,c,d,u,v,Fin.ext_iff] at hit
  simp [Fin.forall_fin_succ] at neq
  simp_all

end PEqualNP.Outside.L_lib_26781

theorem PEqualNP.Outside.L_lib_26781 : (let N : List (List ℕ) := [[1, 2, 4, 6], [2, 3], [1, 3], [1, 2, 4, 5, 7], [1, 7], [0, 1, 2, 3], [4, 7], [1, 2]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  dsimp only
  rintro ⟨p, q, hp, hq, step, disj⟩
  apply PEqualNP.Outside.L_lib_26781.full p q hp hq
  · simpa [PEqualNP.Outside.L_lib_26781.neighbors] using step
  · exact disj
