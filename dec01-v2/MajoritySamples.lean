import Mathlib

namespace MatchingRectangleFloor.MajoritySamples
open Finset

def bit (b : Bool) : ℚ := if b then 1 else 0
def maj (a b c : Bool) := (a && b) || (a && c) || (b && c)

def mean {S : Type} [Fintype S] (f : S → ℚ) : ℚ := (∑ s, f s) / Fintype.card S

theorem one {S : Type} [Fintype S] [Nonempty S] : mean (fun _ : S => (1:ℚ)) = 1 := by
  have p : (Fintype.card S:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean,p]

theorem add {S : Type} [Fintype S] (f g : S → ℚ) :
    mean (fun s => f s+g s) = mean f+mean g := by simp [mean,sum_add_distrib,add_div]

theorem sub {S : Type} [Fintype S] (f g : S → ℚ) :
    mean (fun s => f s-g s) = mean f-mean g := by simp [mean,sum_sub_distrib,sub_div]

theorem prod {S T : Type} [Fintype S] [Fintype T] (f : S → ℚ) (g : T → ℚ) :
    mean (fun p : S×T => f p.1*g p.2) = mean f*mean g := by
  unfold mean
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp_rw [←mul_sum]
  rw [←sum_mul,div_mul_div_comm]

theorem triple {S : Type} [Fintype S] (f g h : S → ℚ) :
    mean (fun p : S×S×S => f p.1*(g p.2.1*h p.2.2)) = mean f*(mean g*mean h) := by
  rw [prod,prod]

def hit (qt : Bool) (x : Bool) := decide (x ≠ qt)

theorem step_error {S : Type} [Fintype S] [Nonempty S] (b : S → Bool) (t : Bool) :
    let q := mean (fun s => bit (hit t (b s)))
    mean (fun p : S×S×S => bit (hit t (maj (b p.1) (b p.2.1) (b p.2.2)))) = 3*q^2-2*q^3 := by
  let e := fun s => bit (hit t (b s))
  let u := fun _ : S => (1:ℚ)
  let term (f g h : S→ℚ) := fun p : S×S×S => f p.1*(g p.2.1*h p.2.2)
  have exact_bit (a b c t : Bool) : bit (hit t (maj a b c)) =
      (bit (hit t a)*(bit (hit t b)*1)+bit (hit t a)*(1*bit (hit t c))+1*(bit (hit t b)*bit (hit t c))) -
      (bit (hit t a)*(bit (hit t b)*bit (hit t c))+bit (hit t a)*(bit (hit t b)*bit (hit t c))) := by
    cases a <;> cases b <;> cases c <;> cases t <;> decide
  have eq : (fun p : S×S×S => bit (hit t (maj (b p.1) (b p.2.1) (b p.2.2)))) =
      fun p => (term e e u p+term e u e p+term u e e p)-(term e e e p+term e e e p) :=
    funext (fun p => exact_bit _ _ _ _)
  dsimp only
  rw [eq,sub,add,add,add]
  simp only [term,triple,u,one,mul_one,one_mul]
  change _ = 3*(mean e)^2-2*(mean e)^3
  ring

/-- A distribution on formulas whose error is strictly smaller than the
reciprocal of the board count at each board has one correct deterministic seed. -/
theorem fix_seed {S X : Type} [Fintype S] [Nonempty S] [Fintype X] [Nonempty X]
    (wrong : S → X → Bool)
    (small : ∀ x, (Fintype.card X:ℚ)*mean (fun s => bit (wrong s x))<1) :
    ∃ s, ∀ x, wrong s x=false := by
  classical
  have ns : 0 < (Fintype.card S:ℚ) := by exact_mod_cast Fintype.card_pos
  have count (x:X) : Fintype.card X*(univ.filter (fun s => wrong s x=true)).card < Fintype.card S := by
    have bound := small x
    rw [mean, ←mul_div_assoc] at bound
    have smaller := (div_lt_iff₀ ns).mp bound
    simp only [one_mul] at smaller
    have ex : (∑ s,bit (wrong s x)) = ((univ.filter (fun s => wrong s x=true)).card : ℚ) := by
      simp [bit,card_filter]
    rw [ex] at smaller
    exact_mod_cast smaller
  by_contra ng
  push_neg at ng
  have total : Fintype.card S ≤ ∑ s,(univ.filter (fun x => wrong s x=true)).card := by
    calc
      _ = ∑ _s : S,1 := by simp
      _ ≤ _ := sum_le_sum (fun s _ => by
        obtain ⟨x,hx⟩ := ng s
        exact card_pos.mpr ⟨x, by simpa [hx] using hx⟩)
  have tight := Finset.sum_lt_sum_of_nonempty (s:=(univ:Finset X)) univ_nonempty (fun x _ => count x)
  rw [←mul_sum] at tight
  have transpose : (∑ x,(univ.filter (fun s => wrong s x=true)).card) =
      ∑ s,(univ.filter (fun x => wrong s x=true)).card := by simp only [card_filter];rw [sum_comm]
  rw [transpose] at tight
  simp only [sum_const,card_univ,nsmul_eq_mul] at tight
  exact (not_lt_of_ge (Nat.mul_le_mul_left (Fintype.card X) total)) tight

end MatchingRectangleFloor.MajoritySamples
