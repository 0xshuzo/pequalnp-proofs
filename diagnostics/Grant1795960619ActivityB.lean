import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33533.Activity

def eligible (H : Nat → Nat) (K g s : Nat) := 0 < H s ∧
  (H (s-1) ≤ K*H s ∨ ∃ lo hi : Nat, 0 < H lo ∧ 0 < H hi ∧
    (∀ j, 0 < H j → lo ≤ j ∧ j ≤ hi) ∧ lo ≤ s ∧ s ≤ hi ∧ hi-lo ≤ g*(hi-s))

theorem ratio_down (c : Nat → Nat) (K top : Nat)
    (pos : ∀ j, 0<c j ↔ j≤top) (lc : ∀ j, c j*c (j+2) ≤ (c (j+1))^2) :
    ∀ k, k+1≤top → c k≤K*c (k+1) → ∀ j≤k, c j≤K*c (j+1) := by
  intro k
  induction k with
  | zero =>
    intro _ bound j hj
    have : j=0 := by omega
    subst j
    exact bound
  | succ k ih =>
    intro hk bound j hj
    by_cases eq : j=k+1
    · subst j
      exact bound
    · have prod : c k*c (k+2) ≤ (K*c (k+1))*c (k+2) := calc
        _ ≤ c (k+1)*c (k+1) := by simpa only [pow_two] using lc k
        _ ≤ c (k+1)*(K*c (k+2)) := Nat.mul_le_mul_left _ bound
        _ = _ := by ac_rfl
      have ar := Nat.le_of_mul_le_mul_right prod ((pos (k+2)).mpr hk)
      exact ih (by omega) ar j (by omega)

theorem all_earlier (H c : Nat → Nat) (lo top g K mult s : Nat)
    (hm : 0<mult) (below : ∀ j, j<lo → H j=0)
    (atBin : ∀ j, H (lo+j)=mult*c j) (pos : ∀ j, 0<c j ↔ j≤top)
    (lc : ∀ j, c j*c (j+2) ≤ (c (j+1))^2)
    (he : eligible H K g s) (r : Nat) (hr : 1≤r) (hsr : r≤s-lo) :
    r≤top ∧ (top≤g*(top-r) ∨ c (r-1)≤K*c r) := by
  have support (j : Nat) : 0<H j ↔ lo≤j ∧ j≤lo+top := by
    by_cases low : j<lo
    · rw [below j low];omega
    · have step := atBin (j-lo)
      rw [show lo+(j-lo)=j by omega] at step
      rw [step,mul_pos_iff_of_pos_left hm,pos]
      omega
  obtain ⟨nonzero,good⟩:=he
  obtain ⟨slos,shis⟩ := (support s).mp nonzero
  refine ⟨by omega,?_⟩
  rcases good with ratio | ⟨first,last,hfirst,hlast,hcontain,_,_,gap⟩
  · right
    let k:=s-lo-1
    have k1 : lo+k+1=s := by dsimp [k];omega
    have first := atBin k
    have last := atBin (k+1)
    rw [show lo+k=s-1 by omega] at first
    rw [show lo+(k+1)=s by omega] at last
    rw [first,last,show K*(mult*c (k+1))=mult*(K*c (k+1)) by ac_rfl] at ratio
    have bound := Nat.le_of_mul_le_mul_left ratio hm
    have out := ratio_down c K top pos lc k (by omega) bound (r-1) (by omega)
    rwa [show r-1+1=r by omega] at out
  · left
    have low := hcontain lo ((support lo).mpr (by omega))
    have high := hcontain (lo+top) ((support (lo+top)).mpr (by omega))
    have f := (support first).mp hfirst
    have l := (support last).mp hlast
    have hgap : top≤g*((lo+top)-s) := by
      rw [show first=lo by omega,show last=lo+top by omega] at gap
      simpa using gap
    exact hgap.trans (Nat.mul_le_mul_left _ (by omega))

end PEqualNP.Outside.L_meta_33533.Activity
