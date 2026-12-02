import PEqualNP.Defs
namespace PEqualNP.Outside.Peel238
open Finset
variable {R F k I : Type*} [CommRing R] [Field F] [Field k]

def op : List (R×R) → (Nat→R) → Nat → R
  | [],f,n => f n
  | a::as,f,n => a.1*op as f n + a.2*op as f (n+1)

def symbol (ι : R →+* F) (x : F) : List (R×R) → F
  | [] => 1
  | a::as => (ι a.1+ι a.2*x)*symbol ι x as

theorem symbol_zero (ι : R →+* F) (x : F) (L : List (R×R)) (a : R×R)
    (ha : a∈L) (zero : ι a.1+ι a.2*x=0) : symbol ι x L=0 := by
  induction L with
  | nil => simp at ha
  | cons h t ih =>
    rcases List.mem_cons.mp ha with eq|lt
    · subst h
      simp [symbol,zero]
    · simp [symbol,ih lt]

theorem evaluate (ι : R →+* F) (S : Finset I) (w e : I→F)
    (f : Nat→R) (M : Nat)
    (mom : ∀n≤M,ι (f n)=∑i∈S,w i*(e i)^n) (L : List (R×R)) (n : Nat)
    (known : n+L.length≤M) :
    ι (op L f n)=∑i∈S,w i*(e i)^n*symbol ι (e i) L := by
  induction L generalizing n with
  | nil => simpa [op,symbol] using mom n (by simpa using known)
  | cons a t ih =>
    simp only [List.length_cons] at known
    rw [op,map_add,map_mul,map_mul,ih n (by omega),ih (n+1) (by omega)]
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pow_succ,symbol]
    ring

theorem residue (red : R →+* k) (poles : List R) (L : List (R×R))
    (f : Nat→R) (small : ∀c∈poles,red c=0) (n : Nat) :
    red (op (poles.map (fun c => ((1:R),-c)) ++ L) f n)=red (op L f n) := by
  induction poles generalizing n with
  | nil => simp
  | cons c cs ih =>
    have zero := small c (by simp)
    have rest : ∀d∈cs,red d=0 := fun d hd => small d (by simp [hd])
    simpa [List.map_cons,List.cons_append,op,zero] using ih rest n

/-- Finite integral moments retain precisely the bounded-node annihilator after reduction,
losing one usable top moment for each potential nonintegral node. -/
theorem peel (ι : R →+* F) (injective : Function.Injective ι) (red : R →+* k)
    (S : Finset I) (w e : I→F) (f : Nat→R) (M : Nat)
    (mom : ∀n≤M,ι (f n)=∑i∈S,w i*(e i)^n)
    (bounded poles : List R) (small : ∀c∈poles,red c=0)
    (covers : ∀i∈S,(∃ b∈bounded,e i=ι b) ∨ (∃ c∈poles,ι c*e i=1))
    (n : Nat) (known : n+bounded.length+poles.length≤M) :
    red (op (bounded.map (fun b => (-b,(1:R)))) f n)=0 := by
  classical
  let L : List (R×R) := poles.map (fun c => (1,-c)) ++ bounded.map (fun b => (-b,1))
  have len : n+L.length≤M := by simp [L] at *; omega
  have eq := evaluate ι S w e f M mom L n len
  have empty (i : I) (hi : i∈S) : symbol ι (e i) L=0 := by
    rcases covers i hi with ⟨b,hb,eb⟩|⟨c,hc,ec⟩
    · apply symbol_zero ι (e i) L (-b,1)
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨b,hb,rfl⟩))
      · simp [eb]
    · apply symbol_zero ι (e i) L (1,-c)
      · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨c,hc,rfl⟩))
      · simp [neg_mul,ec]
  have z : op L f n=0 := by
    apply injective
    rw [map_zero,eq]
    exact Finset.sum_eq_zero (fun i hi => by rw [empty i hi,mul_zero])
  have rr := residue red poles (bounded.map (fun b => (-b,(1:R)))) f small n
  change red (op L f n)=_ at rr
  simpa [z] using rr.symm


theorem topRed (red : R →+* k) (B : List R) (f : Nat→R) (n : Nat)
    (low : ∀j,n≤j → j<n+B.length → red (f j)=0) :
    red (op (B.map (fun b => (-b,(1:R)))) f n)=red (f (n+B.length)) := by
  induction B generalizing n with
  | nil => simp [op]
  | cons a B ih =>
    simp only [List.length_cons] at low ⊢
    rw [List.map_cons,op,map_add,map_mul,map_mul,
      ih n (by intro j lo hi; exact low j lo (by omega)),
      ih (n+1) (by intro j lo hi; exact low j (by omega) (by omega)),
      low (n+B.length) (by omega) (by omega)]
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem poleBudget (ι : R →+* F) (injective : Function.Injective ι) (red : R →+* k)
    (S : Finset I) (w e : I→F) (f : Nat→R) (M r : Nat)
    (mom : ∀n≤M,ι (f n)=∑i∈S,w i*(e i)^n)
    (bounded poles : List R) (small : ∀c∈poles,red c=0)
    (covers : ∀i∈S,(∃ b∈bounded,e i=ι b) ∨ (∃ c∈poles,ι c*e i=1))
    (window : r+poles.length≤M) (low : ∀j<r,red (f j)=0) (top : red (f r)≠0) :
    r < bounded.length := by
  by_contra! h
  let n := r-bounded.length
  have E : n+bounded.length=r := by dsimp [n]; omega
  have A := peel ι injective red S w e f M mom bounded poles small covers n (by omega)
  rw [topRed red bounded f n (by intro j _ hj; exact low j (by omega)),E] at A
  exact top A

end PEqualNP.Outside.Peel238
