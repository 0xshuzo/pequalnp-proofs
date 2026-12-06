import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28339_aux

def forced (N : List (List ℕ)) (a b : ℕ) : ℕ → ℕ → Bool
  | 0, v => v == a || v == b
  | d+1, v => (v == a || v == b) || (N.getD v []).all (forced N a b d)

theorem forced_visit {N : List (List ℕ)} {a b : ℕ} (p : ℕ → ℕ)
    (step : ∀ i, p (i+1) ∈ N.getD (p i) []) (d s : ℕ)
    (h : forced N a b d (p s) = true) :
    ∃ t ≤ d, p (s+t) = a ∨ p (s+t) = b := by
  induction d generalizing s with
  | zero =>
    exact ⟨0,le_rfl,by simpa [forced] using h⟩
  | succ d ih =>
    simp only [forced,Bool.or_eq_true,beq_iff_eq,List.all_eq_true] at h
    rcases h with here | next
    · exact ⟨0,Nat.zero_le _,by simpa using here⟩
    · obtain ⟨t,ht,hit⟩ := ih (s+1) (next _ (step s))
      exact ⟨t+1,by omega,by rwa [show s+(t+1) = (s+1)+t by omega]⟩

theorem odd_cover (k : ℕ) (v : ℕ → ℕ) (closed : v (2*k+1) = v 0)
    (A B : ℕ → Prop)
    (ha : ∀ i < 2*k+1, A (v i) ∨ A (v (i+1)))
    (hb : ∀ i < 2*k+1, B (v i) ∨ B (v (i+1)))
    (apart : ∀ n, A n → B n → False) : False := by
  classical
  have alt (i : ℕ) (hi : i < 2*k+1) : A (v (i+1)) ↔ ¬ A (v i) := by
    constructor
    · intro after before
      rcases hb i hi with h | h
      · exact apart _ before h
      · exact apart _ after h
    · exact fun h => (ha i hi).resolve_left h
  have even (r : ℕ) (hr : r ≤ k) : A (v (2*r)) ↔ A (v 0) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show 2*(r+1) = 2*r+1+1 by omega,alt (2*r+1) (by omega),
        alt (2*r) (by omega),not_not,ih (by omega)]
  have h := alt (2*k) (by omega)
  rw [closed,even k le_rfl] at h
  tauto

end PEqualNP.Outside.L_lib_28339_aux

theorem PEqualNP.Outside.L_lib_28339 : (let N : List (List ℕ) := [[3, 4, 13], [6, 7, 16], [0, 13], [4, 14], [5, 15], [1, 16], [7, 8], [8, 9], [17, 18], [10, 19], [11, 12], [2, 12], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [9, 10, 18], [9, 10], [10, 11]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p,q,hp,hq,step,apart⟩
  let v (i : ℕ) := 2 + i % 11
  have cert : (List.range 11).all (fun i =>
      L_lib_28339_aux.forced N (v i) (v (i+1)) 18 0 &&
      L_lib_28339_aux.forced N (v i) (v (i+1)) 18 1) = true := by decide +kernel
  let seen (w : ℕ → ℕ) (x : ℕ) := ∃ t ≤ 18, w t = x
  have cover (w : ℕ → ℕ) (hs : ∀ i, w (i+1) ∈ N.getD (w i) [])
      (i : ℕ) (h : L_lib_28339_aux.forced N (v i) (v (i+1)) 18 (w 0) = true) :
      seen w (v i) ∨ seen w (v (i+1)) := by
    obtain ⟨t,ht,hit⟩ := L_lib_28339_aux.forced_visit w hs 18 0 h
    rw [Nat.zero_add] at hit
    exact hit.elim (fun e => Or.inl ⟨t,ht,e⟩) (fun e => Or.inr ⟨t,ht,e⟩)
  have both (i : ℕ) (hi : i < 11) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp cert i (List.mem_range.mpr hi))
  apply L_lib_28339_aux.odd_cover 5 v (by decide) (seen p) (seen q)
  · exact fun i hi => cover p (fun t => (step t).1) i (by rw [hp]; exact (both i hi).1)
  · exact fun i hi => cover q (fun t => (step t).2) i (by rw [hq]; exact (both i hi).2)
  · rintro _ ⟨t,_,he⟩ ⟨u,_,he'⟩
    exact apart t u (he.trans he'.symm)
