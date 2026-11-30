import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8528.Fees
abbrev T := Fin 3
def cls (n:Nat) : T := ⟨min 2 n, by omega⟩
def fee (a:T) : Nat := if a=1 then 1 else 0
def K (a b c d:T) := fee a+fee b+fee c+fee d
def bulk (a b c d:T) : Bool := (a==2 && d==2) || (c==2 && b==2)
def wide (a b:T) : Bool := (a==2 && b==0) || (b==2 && a==0)
def clean (a b c d:T) : Bool := (a==0 && b==0) || (c==0 && d==0) ||
  (!bulk a b c d && ((b==0 && c==0) || (a==0 && d==0)))
def pay (p:Bool) : Nat := if p then 1 else 0
def pairCap (a d:T) : Nat := if a=0 ∨ d=0 then 0 else if a=1 ∧ d=1 then 1 else 5
theorem ports : ∀a b c d:T, K a b c d + 2*pay (bulk a b c d) + pay (wide a b || wide c d) ≤
  2 + 2*pay (!clean a b c d) := by decide +kernel
theorem flags : ∀a b c d:T, bulk a b c d=false →
  pairCap a d + pairCap c b + 4*K a b c d ≤ 9 + 17*pay (!clean a b c d) := by decide +kernel
theorem ledger {n:Nat} (sz:n≤20) (A B C D: Fin n → T) (E:Fin n → Nat)
    (single : 42 ≤ ∑i,K (A i) (B i) (C i) (D i))
    (marked : ∃i, (wide (A i) (B i) || wide (C i) (D i))=true)
    (fl : 105 ≤ ∑i,E i)
    (thin : ∀i, bulk (A i) (B i) (C i) (D i)=false → E i ≤ pairCap (A i) (D i) + pairCap (C i) (B i)) :
    3≤∑i,pay (!clean (A i) (B i) (C i) (D i)) := by
  classical
  obtain ⟨j,hj⟩ := marked
  let w (i:Fin n) := pay (wide (A i) (B i) || wide (C i) (D i))
  let h (i:Fin n) := pay (bulk (A i) (B i) (C i) (D i))
  have wj : w j = 1 := by
    change pay (wide (A j) (B j) || wide (C j) (D j)) = 1
    rw [hj]
    rfl
  have wp := Finset.single_le_sum (fun (i:Fin n) (_:i∈Finset.univ) => Nat.zero_le (w i)) (Finset.mem_univ j)
  rw [wj] at wp
  have ps := Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin n) _ => ports (A i) (B i) (C i) (D i))
  change (∑i, (K (A i) (B i) (C i) (D i)+2*h i+w i)) ≤ _ at ps
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at ps
  by_contra! low
  have hh : ∑i,h i = 0 := by omega
  have nob (i:Fin n) : bulk (A i) (B i) (C i) (D i)=false := by
    have hi := Finset.single_le_sum (fun (k:Fin n) (_:k∈Finset.univ) => Nat.zero_le (h k)) (Finset.mem_univ i)
    rw [hh] at hi
    cases eq : bulk (A i) (B i) (C i) (D i)
    · rfl
    · simp [h,eq,pay] at hi
  have bound (i:Fin n) : E i + 4*K (A i) (B i) (C i) (D i) ≤ 9+17*pay (!clean (A i) (B i) (C i) (D i)) :=
    (Nat.add_le_add_right (thin i (nob i)) _).trans (flags _ _ _ _ (nob i))
  have ss := Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin n) _ => bound i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at ss
  omega
end PEqualNP.Outside.L_meta_8528.Fees
