import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace Probe60323.Q
variable {A : Type*} [AddCommGroup A]
abbrev F := ZMod 2
def diff (f : A → F) (v x : A) := f (x+v) - f x
def deg : Nat → (A → F) → Prop
  | 0, f => ∀ x y, f x=f y
  | n+1, f => ∀ v, deg n (diff f v)

theorem const (n : Nat) (c : F) : deg n (fun _ : A => c) := by
  induction n generalizing c with
  | zero => intro _ _; rfl
  | succ n ih => intro v; simpa [diff] using ih 0

theorem shift {f : A → F} (n : Nat) (h : deg n f) (u : A) : deg n (fun x => f (x+u)) := by
  induction n generalizing f with
  | zero => intro x y; exact h _ _
  | succ n ih =>
    intro v
    simpa [diff,add_right_comm] using ih (f:=diff f v) (h v)

theorem plus {f g : A → F} (n : Nat) (h : deg n f) (j : deg n g) :
    deg n (fun x => f x+g x) := by
  induction n generalizing f g with
  | zero => intro x y; rw [h x y,j x y]
  | succ n ih =>
    intro v
    convert ih (h v) (j v) using 1
    funext x
    dsimp only [diff]
    ring

theorem timesConst {f : A → F} (n : Nat) (c : F) (h : deg n f) : deg n (fun x => c*f x) := by
  induction n generalizing f with
  | zero => intro x y; rw [h x y]
  | succ n ih =>
    intro v
    convert ih (h v) using 1
    funext x
    dsimp only [diff]
    ring

theorem promote {f : A → F} (n : Nat) (h : deg n f) : deg (n+1) f := by
  induction n generalizing f with
  | zero =>
    intro v
    have ee : diff f v = fun _ => 0 := by funext x; simp [diff,h (x+v) x]
    rw [ee]
    exact const 0 0
  | succ n ih => exact fun v => ih (h v)

theorem mul {f g : A → F} (m n : Nat) (h : deg m f) (j : deg n g) :
    deg (m+n) (fun x => f x*g x) := by
  match m, n with
  | 0, n =>
    have hh (x : A) : f x = f 0 := h x 0
    simpa only [Nat.zero_add,hh] using timesConst n (f 0) j
  | m+1, 0 =>
    have jj (x : A) : g x = g 0 := j x 0
    simpa only [Nat.add_zero,jj,mul_comm (g 0)] using timesConst (m+1) (g 0) h
  | m+1, n+1 =>
    intro v
    have h₁ := mul m (n+1) (h v) (shift (n+1) j v)
    have h₂ := mul (m+1) n h (j v)
    have sum := plus (m+1+n) (by simpa only [Nat.add_succ,Nat.succ_add] using h₁) h₂
    convert sum using 1
    funext x
    dsimp only [diff]
    ring
termination_by m+n

theorem linear [Module F A] (l : A →ₗ[F] F) : deg 1 l := by
  intro v x y
  simp [diff,map_add]

theorem detector [Module F A] (a b c d : A →ₗ[F] F) :
    deg 2 (fun x => a x+d x+a x*d x+b x*c x) :=
  plus 2 (plus 2 (promote 1 (plus 1 (linear a) (linear d))) (mul 1 1 (linear a) (linear d)))
    (mul 1 1 (linear b) (linear c))

theorem diff_count [Fintype A] (f : A → F) (v : A) :
    (Finset.univ.filter (fun x => diff f v x ≠ 0)).card ≤ 2*(Finset.univ.filter (fun x => f x ≠ 0)).card := by
  classical
  let S := Finset.univ.filter (fun x => f x ≠ 0)
  have h : Finset.univ.filter (fun x => diff f v x ≠ 0) ⊆ S ∪ S.image (fun y => y-v) := by
    intro x hx
    by_cases hh : f x ≠ 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    · have ff : f (x+v) ≠ 0 := by
        intro hv
        exact (Finset.mem_filter.mp hx).2 (by simp [diff,hv,not_not.mp hh])
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x+v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ff⟩, by simp⟩)
  have h₁ := Finset.card_le_card h
  have h₂ := Finset.card_union_le S (S.image (fun y => y-v))
  have h₃ : (S.image (fun y => y-v)).card ≤ S.card := Finset.card_image_le
  change _ ≤ 2*S.card
  omega

theorem distance [Fintype A] {f : A → F} (d : Nat) (h : deg d f) (nz : ∃ x, f x ≠ 0) :
    Fintype.card A ≤ 2^d*(Finset.univ.filter (fun x => f x≠0)).card := by
  induction d generalizing f with
  | zero =>
    obtain ⟨x,hx⟩ := nz
    have on (y : A) : f y ≠ 0 := by rwa [h y x]
    simp [on]
  | succ d ih =>
    by_cases constant : ∀ x y, f x=f y
    · obtain ⟨x,hx⟩ := nz
      have on (y : A) : f y ≠ 0 := by rwa [constant y x]
      simp only [on,Finset.filter_true,Finset.card_univ]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    · push_neg at constant
      obtain ⟨x,y,hxy⟩ := constant
      have dn : diff f (y-x) x ≠ 0 := by
        simpa [diff,add_sub_cancel_left,sub_ne_zero] using Ne.symm hxy
      have b := ih (h (y-x)) ⟨x,dn⟩
      have c := Nat.mul_le_mul_left (2^d) (diff_count f (y-x))
      rw [pow_succ]
      simpa only [Nat.mul_assoc] using b.trans c

end Probe60323.Q
