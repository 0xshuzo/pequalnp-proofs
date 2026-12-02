import PEqualNP.Defs

namespace PEqualNP.Outside.Rational238
open Finset

def factor (e : Nat) : List Nat → Int
  | [] => 1
  | a::as => ((e : Int)-a)*factor e as

theorem factor_zero {e : Nat} {xs : List Nat} (h : e∈xs) : factor e xs=0 := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with eq|hm
    · simp [eq,factor]
    · simp [factor,ih hm]

theorem factor_ne {e : Nat} {xs : List Nat} (h : e∉xs) : factor e xs≠0 := by
  induction xs with
  | nil => simp [factor]
  | cons a xs ih =>
    have ne : e≠a := fun eq => h (List.mem_cons.mpr (Or.inl eq))
    have nt : e∉xs := fun hn => h (List.mem_cons.mpr (Or.inr hn))
    have nz : (e:Int)-(a:Int)≠0 := sub_ne_zero.mpr (by exact_mod_cast ne)
    exact mul_ne_zero nz (ih nt)

noncomputable def moment (S : Finset Nat) (w : Nat → ℝ) (n : Nat) :=
  ∑ e ∈ S,w e * (e:ℝ)^n

noncomputable def elim : List Nat → (Nat → ℝ) → Nat → ℝ
  | [],f,n => f n
  | a::as,f,n => elim as f (n+1) - a*elim as f n

theorem expansion (xs : List Nat) (S : Finset Nat) (w : Nat→ℝ) (n : Nat) :
    elim xs (moment S w) n = ∑ e ∈ S,w e*(e:ℝ)^n*(factor e xs:ℝ) := by
  induction xs generalizing n with
  | nil => simp [elim,moment,factor]
  | cons a xs ih =>
    rw [elim,ih,ih,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    simp only [factor,Int.cast_mul,Int.cast_sub,Int.cast_natCast,pow_succ]
    ring

theorem top (xs : List Nat) (f : Nat→ℝ) (n : Nat)
    (h : ∀j,n≤j → j<n+xs.length → f j=0) :
    elim xs f n = f (n+xs.length) := by
  induction xs generalizing n with
  | nil => simp [elim]
  | cons a xs ih =>
    simp only [List.length_cons] at h ⊢
    rw [elim,ih (n+1) (by intro j lo hi; exact h j (by omega) (by omega)),
        ih n (by intro j lo hi; exact h j lo (by omega)),h (n+xs.length) (by omega) (by omega)]
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- At maximal sparse contact the real amplitudes are one scalar times explicit rationals. -/
theorem ray (S : Finset Nat) (w : Nat→ℝ) (j : Nat) (hj : j∈S)
    (low : ∀n,n<S.card-1 → moment S w n=0) :
    w j = (((factor j (S.erase j).toList : ℚ)⁻¹ : ℚ):ℝ) * moment S w (S.card-1) := by
  let xs := (S.erase j).toList
  have len : xs.length=S.card-1 := by simp [xs,Finset.card_erase_of_mem hj]
  have z : ∀ n, 0≤n → n<0+xs.length → moment S w n=0 := by
    intro n _ hn
    exact low n (by simpa [len] using hn)
  have ex := expansion xs S w 0
  rw [top xs (moment S w) 0 z] at ex
  simp only [Nat.zero_add,len,pow_zero,mul_one] at ex
  rw [Finset.sum_eq_single j] at ex
  · have nt : j∉xs := by simp [xs]
    have hn : (factor j xs:ℝ)≠0 := by exact_mod_cast factor_ne nt
    change w j=(((factor j xs:ℚ)⁻¹:ℚ):ℝ)*moment S w (S.card-1)
    rw [ex]
    push_cast
    field_simp
  · intro k hk ne
    have mem : k∈xs := by simpa [xs] using Finset.mem_erase.mpr ⟨ne,hk⟩
    simp [factor_zero mem]
  · exact fun h => (h hj).elim


theorem nextTop (xs : List Nat) (f : Nat→ℝ) (n : Nat)
    (low : ∀j,n≤j → j+1<n+xs.length → f j=0) :
    elim xs f n=f (n+xs.length)-(xs.sum:ℝ)*f (n+xs.length-1) := by
  induction xs generalizing n with
  | nil => simp [elim]
  | cons a xs ih =>
    simp only [List.length_cons] at low ⊢
    rw [elim,ih (n+1) (by intro j lo hi; exact low j (by omega) (by omega)),
        top xs f n (by intro j lo hi; exact low j lo (by omega))]
    have h₁ : n+1+xs.length=n+(xs.length+1) := by omega
    have h₂ : n+1+xs.length-1=n+xs.length := by omega
    have h₃ : n+(xs.length+1)-1=n+xs.length := by omega
    rw [h₂,h₁,h₃,List.sum_cons,Nat.cast_add]
    ring

/-- At one below maximal contact, every atom weight is explicitly determined by
the last two moments. The seven-root deletion is the coefficient that multiplies m₆. -/
theorem rayEight (S : Finset Nat) (w : Nat→ℝ) (j : Nat) (mem : j∈S) (size : S.card=8)
    (low : ∀n<6,moment S w n=0) :
    w j*(factor j (S.erase j).toList:ℝ)=
    moment S w 7-((S.erase j).toList.sum:ℝ)*moment S w 6 := by
  let xs := (S.erase j).toList
  have n : xs.length=7 := by simp [xs,Finset.card_erase_of_mem mem,size]
  have van : ∀k,0≤k → k+1<0+xs.length → moment S w k=0 := by
    intro k _ h
    exact low k (by omega)
  have ex := expansion xs S w 0
  rw [nextTop xs (moment S w) 0 van] at ex
  simp only [Nat.zero_add,n,pow_zero,mul_one] at ex
  rw [Finset.sum_eq_single j] at ex
  · exact ex.symm
  · intro l hl neq
    have hx : l∈xs := by simpa [xs] using Finset.mem_erase.mpr ⟨neq,hl⟩
    simp [factor_zero hx]
  · exact fun h => (h mem).elim
end PEqualNP.Outside.Rational238
