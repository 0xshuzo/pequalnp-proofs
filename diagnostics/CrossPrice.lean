import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_10008.CrossPrice
open Finset
open scoped BigOperators

def feasible (a b r c : Nat) : Prop :=
  a+b ≤ 6 ∧ (a+r)*(b+c) ≤ 60 ∧
  c ≤ 4*(6-a) ∧ r ≤ 4*(6-b) ∧
  (1 ≤ r → c+((if a+b=6 then 6 else 5)-a) ≤ 4*(6-a)) ∧
  (1 ≤ c → r+((if a+b=6 then 6 else 5)-b) ≤ 4*(6-b)) ∧
  (2 ≤ r → c+2*((if a+b=6 then 6 else 5)-a) ≤ 4*(6-a)+1) ∧
  (2 ≤ c → r+2*((if a+b=6 then 6 else 5)-b) ≤ 4*(6-b)+1)
instance (a b r c : Nat) : Decidable (feasible a b r c) := by unfold feasible; infer_instance

def armPrice (a b r c : Nat) : Prop :=
  a*c + b*r ≤ 36 ∧ 2*min (a*c) (b*r)+3*(a*c+b*r) ≤ 108
instance (a b r c : Nat) : Decidable (armPrice a b r c) := by unfold armPrice; infer_instance
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem row0 : ∀ (b : Fin 7) (r c : Fin 25), feasible 0 b r c → armPrice 0 b r c := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem row1 : ∀ (b : Fin 7) (r c : Fin 25), feasible 1 b r c → armPrice 1 b r c := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem row2 : ∀ (b : Fin 7) (r c : Fin 25), feasible 2 b r c → armPrice 2 b r c := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem row3 : ∀ (b : Fin 7) (r c : Fin 25), feasible 3 b r c → armPrice 3 b r c := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem row4 : ∀ (b : Fin 7) (r c : Fin 25), feasible 4 b r c → armPrice 4 b r c := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem row5 : ∀ (b : Fin 7) (r c : Fin 25), feasible 5 b r c → armPrice 5 b r c := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem row6 : ∀ (b : Fin 7) (r c : Fin 25), feasible 6 b r c → armPrice 6 b r c := by decide +kernel

theorem geometric_price (a b : Fin 7) (r c : Fin 25) (h : feasible a b r c) : armPrice a b r c := by
  fin_cases a
  · exact row0 b r c h
  · exact row1 b r c h
  · exact row2 b r c h
  · exact row3 b r c h
  · exact row4 b r c h
  · exact row5 b r c h
  · exact row6 b r c h

theorem seven_impossible (x y : Fin 7 → Nat)
    (perBox : ∀ i, 2*min (x i) (y i) + 3*(x i + y i) ≤ 108)
    (left : 120 ≤ ∑ i, x i) (right : 120 ≤ ∑ i, y i)
    (split : 24 ≤ ∑ i, min (x i) (y i)) : False := by
  classical
  have price := Finset.sum_le_sum (s:= (univ : Finset (Fin 7))) (fun i _ => perBox i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at price
  omega

theorem weak_arm (x y : Fin 7 → Nat) (B : Finset (Fin 7))
    (small : ∀ i∈B, x i ≤ y i) (need : 120 ≤ 96 + ∑ i∈B, x i) :
    24 ≤ ∑ i, min (x i) (y i) := by
  have price : (∑ i∈B, x i) = ∑ i∈B, min (x i) (y i) :=
    Finset.sum_congr rfl (fun i hi => (Nat.min_eq_left (small i hi)).symm)
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (B.subset_univ)
    (f:=fun i => min (x i) (y i)) (fun _ _ _ => Nat.zero_le _)
  omega
end PEqualNP.Outside.L_meta_10008.CrossPrice
