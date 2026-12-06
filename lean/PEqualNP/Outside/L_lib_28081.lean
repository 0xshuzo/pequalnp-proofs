import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28081_aux

def overlap (u v : ℕ) (left right : List ℕ) : Bool :=
  u == v || (left.contains v || right.contains u)

def mustMeet (N : List (List ℕ)) : ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, u, v, left, right => overlap u v left right
  | d+1, u, v, left, right => overlap u v left right ||
      (N.getD u []).all fun a => (N.getD v []).all fun b =>
        mustMeet N d a b (u :: left) (v :: right)

def history (p : ℕ → ℕ) (s : ℕ) (xs : List ℕ) : Prop :=
  ∀ v ∈ xs, ∃ t ≤ s, p t = v

theorem history_cons (p : ℕ → ℕ) (s : ℕ) (xs : List ℕ) (h : history p s xs) :
    history p (s+1) (p s :: xs) := by
  intro v hv
  rcases List.mem_cons.mp hv with he | hv
  · exact ⟨s,by omega,he.symm⟩
  · obtain ⟨t,ht,e⟩ := h v hv
    exact ⟨t,by omega,e⟩

theorem overlap_sound {p q : ℕ → ℕ} {s : ℕ} {xs ys : List ℕ}
    (hp : history p s xs) (hq : history q s ys) (h : overlap (p s) (q s) xs ys = true) :
    ∃ i ≤ s, ∃ j ≤ s, p i = q j := by
  simp only [overlap,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  rcases h with eq | pl | qr
  · exact ⟨s,le_rfl,s,le_rfl,eq⟩
  · obtain ⟨i,hi,eq⟩ := hp _ pl
    exact ⟨i,hi,s,le_rfl,eq⟩
  · obtain ⟨j,hj,eq⟩ := hq _ qr
    exact ⟨s,le_rfl,j,hj,eq.symm⟩

theorem mustMeet_sound {N : List (List ℕ)} (p q : ℕ → ℕ)
    (step : ∀ t, p (t+1) ∈ N.getD (p t) [] ∧ q (t+1) ∈ N.getD (q t) [])
    (d s : ℕ) (xs ys : List ℕ) (hp : history p s xs) (hq : history q s ys)
    (h : mustMeet N d (p s) (q s) xs ys = true) :
    ∃ i ≤ s+d, ∃ j ≤ s+d, p i = q j := by
  induction d generalizing s xs ys with
  | zero => exact overlap_sound hp hq h
  | succ d ih =>
    simp only [mustMeet,Bool.or_eq_true] at h
    rcases h with now | later
    · obtain ⟨i,hi,j,hj,e⟩ := overlap_sound hp hq now
      exact ⟨i,by omega,j,by omega,e⟩
    · have next := List.all_eq_true.mp (List.all_eq_true.mp later _ (step s).1) _ (step s).2
      obtain ⟨i,hi,j,hj,e⟩ := ih (s+1) (p s :: xs) (q s :: ys)
        (history_cons p s xs hp) (history_cons q s ys hq) next
      exact ⟨i,by omega,j,by omega,e⟩

end PEqualNP.Outside.L_lib_28081_aux

theorem PEqualNP.Outside.L_lib_28081 : (let N : List (List ℕ) := [[2, 6, 14], [2, 3, 5], [3, 6, 7], [4, 7, 8], [5, 8, 9], [0, 9], [7, 10, 11], [8, 11, 12], [9, 12, 13], [0, 13], [11, 14, 15], [12, 15, 16], [13, 16, 17], [0, 17], [1, 15], [1, 16], [1, 17], [0, 1]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p,q,hp,hq,step,avoid⟩
  have cert : L_lib_28081_aux.mustMeet N 7 0 1 [] [] = true := by decide +kernel
  obtain ⟨i,_,j,_,eq⟩ := L_lib_28081_aux.mustMeet_sound p q step 7 0 [] []
    (by simp [L_lib_28081_aux.history]) (by simp [L_lib_28081_aux.history])
    (by simpa only [hp,hq] using cert)
  exact avoid i j eq
