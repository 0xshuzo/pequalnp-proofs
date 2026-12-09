import Mathlib

namespace ParityTree.HighRatio
def chooseSmall (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => chooseSmall n k*(n-k)/(k+1)

def fee (i : Nat) : Nat :=
  if i=3 then 1 else if i=5 then 3 else if i=6 then 4 else if i=7 then 3 else
  if i=9 then 2 else if i=10 then 1 else if i=11 then 2 else if i=12 then 1 else
  if i=13 then 2 else if i=14 then 1 else if i=15 then 2 else 0

def massNumer (n a q : Nat) : ℤ :=
  ∑ i∈Finset.range 42, (chooseSmall n i : ℤ)*(-(a:ℤ))^i*((a+q:Nat):ℤ)^(41-i)

def feeNumer (n a q : Nat) : Nat :=
  ∑ j : Fin 16,fee j*chooseSmall n j*a^j.val*q^(15-j.val)

def relation (n a q u v : Nat) : Prop :=
  let scale : ℤ := ((a+q:Nat):ℤ)^39*(q:ℤ)^15
  0 ≤ massNumer n a q ∧
    (u:ℤ)*(((a*n:Nat):ℤ)^2+((a+q:Nat):ℤ)^2)*scale <
      (v:ℤ)*(((a*n:Nat):ℤ)^2+((a*n*q:Nat):ℤ))*scale + (v:ℤ)*massNumer n a q*(feeNumer n a q:ℤ)

private instance (n a q u v : Nat) : Decidable (relation n a q u v) := by unfold relation;infer_instance

/-- The signed integer certificate clearing the 42-term Bonferroni bound and
    all parity fees up to width fifteen at the selected live probability. -/
theorem numerical : relation (2^40) 129321 (54975581388800000-129321) 1284004948892 1000000000000 := by decide +kernel
end ParityTree.HighRatio
