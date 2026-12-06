import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_554_aux.RaiseStep
variable {V : Type} [DecidableEq V] [Fintype V]
abbrev Rule (V : Type) := Finset V → Bool
def valid (f H : Rule V) (u j : Nat) :=
  (∀ x,u<x.card+j → f x=true → H x=true) ∧
  (∀ x,x.card≤u → f x=false → H x=false)

def base (u : Nat) (x : Finset V) := decide (u<x.card)
theorem start (f : Rule V) (u : Nat) : valid f (base u) u 0 := by
  constructor
  · intro x w _
    exact decide_eq_true (by simpa using w)
  · intro x w _
    exact decide_eq_false (by omega)

def layer (D : Finset V→Finset V→Bool) (R : V→Rule V) (u j : Nat) (x : Finset V) :=
  decide (u<x.card) || (decide (u<x.card+j+1) && D x (Finset.univ.filter (fun i=>R i x=true)))

theorem grow {f H : Rule V} {D : Finset V→Finset V→Bool} {R : V→Rule V} {u j : Nat}
    (inc : ∀ {a b},a⊆b → f a=true → f b=true)
    (diag : ∀ a,D a aᶜ=f a)
    (mono : ∀ {a t v},t⊆v → D a t=true → D a v=true)
    (prior : valid f H u j)
    (port : ∀ x,u<x.card+j+1 → x.card≤u → ∀i,R i x=H (insert i x)) :
    valid f (layer D R u j) u (j+1) := by
  constructor
  · intro x w fx
    by_cases over : u<x.card
    · simp [layer,over]
    have w' : u<x.card+j+1 := by omega
    simp only [layer,decide_eq_false over,Bool.false_or,decide_eq_true w',Bool.true_and]
    apply mono (t:=xᶜ) _ ((diag x).trans fx)
    intro i hi
    have absent:=Finset.mem_compl.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [port x w' (by omega) i]
    exact prior.1 _ (by rw [Finset.card_insert_of_notMem absent];omega) (inc (Finset.subset_insert i x) fx)
  · intro y w fy
    have small : ¬u<y.card := by omega
    by_cases cutoff : u<y.card+j+1
    · simp only [layer,decide_eq_false small,Bool.false_or,decide_eq_true cutoff,Bool.true_and]
      cases eq : D y (Finset.univ.filter (fun i=>R i y=true)) with
      | false => rfl
      | true =>
        have sub : Finset.univ.filter (fun i=>R i y=true) ⊆ yᶜ := by
          intro i hi
          apply Finset.mem_compl.mpr
          intro iy
          have h:=(Finset.mem_filter.mp hi).2
          rw [port y cutoff w i,Finset.insert_eq_of_mem iy,prior.2 y w fy] at h
          contradiction
        have h:=mono sub eq
        rw [diag,fy] at h
        contradiction
    · simp [layer,small,cutoff]

theorem confined {u j W : Nat} (le : j+1≤W) (ok : j≤u) :
    ∀ r : Nat,u<r+j+1 → r≤u → u-j≤r ∧ r+1≤u-j+W := by omega

theorem close {f H : Rule V} {e W : Nat} (ready : valid f H (e+W) (W+1)) :
    ∀x,e≤x.card → x.card≤e+W → H x=f x := by
  intro x low high
  cases hf : f x with
  | false => exact ready.2 x high hf
  | true => exact ready.1 x (by omega) hf

theorem affine_cost (T : Nat→Nat) (a B j : Nat) (init : T 0≤B)
    (step : ∀k,k<j → T (k+1)≤a*T k+B) : T j≤(a+1)^j*B := by
  induction j with
  | zero => simpa using init
  | succ j ih =>
    have z:=ih (fun k hk=>step k (by omega))
    have pos : 1≤(a+1)^j := Nat.one_le_pow _ _ (by omega)
    have base : B≤(a+1)^j*B := by simpa using Nat.mul_le_mul_right B pos
    calc T (j+1) ≤ a*T j+B := step j (by omega)
         _ ≤ a*((a+1)^j*B)+(a+1)^j*B := Nat.add_le_add (Nat.mul_le_mul_left a z) base
         _ = (a+1)^(j+1)*B := by rw [pow_succ];ring

theorem poly_pow {a n W : Nat} (powbound : 2^W≤(n+2)^2) :
    (a+1)^W ≤ (n+2)^(2*a) := by
  have ha : a+1≤2^a := Nat.lt_two_pow_self
  calc (a+1)^W ≤ (2^a)^W := Nat.pow_le_pow_left ha _
       _ = (2^W)^a := by rw [←pow_mul,←pow_mul,Nat.mul_comm a W]
       _ ≤ ((n+2)^2)^a := Nat.pow_le_pow_left powbound _
       _ = (n+2)^(2*a) := (pow_mul _ _ _).symm

theorem clog_power (n : Nat) : 2^(Nat.clog 2 n) ≤ (n+2)^2 := by
  by_cases hn : n≤1
  · interval_cases n <;> decide
  by_cases w : Nat.clog 2 n=0
  · rw [w,pow_zero];exact Nat.one_le_pow _ _ (by omega)
  have small : 2^(Nat.clog 2 n-1)<n := by
    have pos : 1<n := by omega
    have lt : Nat.clog 2 n-1<Nat.clog 2 n := by omega
    exact Nat.pow_lt_of_lt_clog lt
  have eq : Nat.clog 2 n=(Nat.clog 2 n-1)+1 := by omega
  conv_lhs => rw [eq,pow_succ]
  nlinarith

end PEqualNP.Outside.L_clb_554_aux.RaiseStep
