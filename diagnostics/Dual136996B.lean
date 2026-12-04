import PEqualNP.Defs
namespace PEqualNP.Outside.Dual136996
abbrev V := Fin 10
abbrev R := Fin 14
abbrev C := Fin 18
abbrev M := Fin 16
def board : C → Nat := ![100,104,135,138,149,152,165,168,263,277,280,326,330,515,529,545,578,608]
def index : V → R → Fin 5 := ![![0,1,4,4,4,4,4,4,4,4,4,4,4,4],![4,4,0,1,4,4,4,4,4,4,4,4,4,4],![4,4,4,4,0,1,4,4,4,4,4,4,4,4],![0,4,4,4,1,4,2,4,4,4,4,4,4,4],![4,4,0,4,4,4,4,1,2,4,4,4,4,4],![4,4,4,0,4,4,4,1,4,2,4,4,4,4],![4,0,4,4,4,4,4,4,1,4,2,4,4,4],![4,4,4,4,4,4,4,4,4,4,0,1,2,4],![4,4,4,4,4,4,4,4,4,0,4,1,4,2],![4,4,4,4,4,0,1,4,4,4,4,4,2,3]]
def tag (v : V) (m : M) (r : R) : Bool := m.val.testBit ((index v r).val) && decide (index v r < 4)
def present (j : C) (v : V) : Bool := (board j).testBit v.val
structure Tile where
 v : V
 m : M
 used : C → Bool
def tileHit (q : Tile) (j : C) (r : R) := q.used j && tag q.v q.m r
structure Price where
 w : C → R → ℤ
 b : V → ℤ
 d : ℤ
 total : ℤ
 need : Finset V
def rowCost (p : Price) (v : V) (m : M) (j : C) := ∑ r, if tag v m r then p.w j r else 0
def cap (p : Price) (v : V) (m : M) :=
 ∑ j : C, if present j v then 0 else max 0 (rowCost p v m j)
def Local (p : Price) : Prop := 0 < p.d ∧ (∀ v, 0 ≤ p.b v) ∧
 p.total = (∑ j, ∑ r, p.w j r) ∧
 ∀ v m, (v ∉ p.need ∨ m=15) → cap p v m + p.b v ≤ p.d
def demand (S : Finset V) (v : V) : ℤ := if v ∈ S then 1 else 2
def ValidAt (p : Price) (S : Finset V) : Prop := p.need ⊆ S ∧
 19*p.d < p.total + ∑ v, p.b v * demand S v
def countTile {k} (Q : Fin k → Tile) (v : V) : ℤ := ∑ i, if (Q i).v=v then 1 else 0
theorem dualBound {k : ℕ} (Q : Fin k → Tile) (S : Finset V) (p : Price)
 (pos : ∀ i j,(Q i).used j = true → present j (Q i).v = false)
 (cover : ∀ j r, (∑ i, if tileHit (Q i) j r then (1:ℤ) else 0)=1)
 (counts : ∀ v,demand S v ≤ countTile Q v)
 (singles : ∀ i,(Q i).v ∈ S → (Q i).m=15)
 (localOk : Local p) (ok : ValidAt p S) : 20 ≤ k := by
 classical
 obtain ⟨pd,pb,pt,pl⟩ := localOk
 obtain ⟨ps,threshold⟩ := ok
 let w (i : Fin k) (j : C) (r : R) : ℤ := if tileHit (Q i) j r then p.w j r else 0
 have cell (j : C) (r : R) : ∑ i,w i j r = p.w j r := by
  calc
   _ = ∑ i : Fin k, p.w j r * (if tileHit (Q i) j r then (1:ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    cases t : tileHit (Q i) j r <;> simp [w,t]
   _ = _ := by rw [← Finset.mul_sum,cover]; simp
 have col (i : Fin k) (j : C) : (∑ r,w i j r) ≤ if present j (Q i).v then 0 else max 0 (rowCost p (Q i).v (Q i).m j) := by
  cases h : (Q i).used j with
  | false => simp [w,tileHit,h]; split <;> simp
  | true => simpa [w,tileHit,h,pos i j h,rowCost] using le_max_right (0:ℤ) (rowCost p (Q i).v (Q i).m j)
 have tile (i : Fin k) : (∑ j, ∑ r,w i j r) + p.b (Q i).v ≤ p.d := by
  have hh : (Q i).v ∉ p.need ∨ (Q i).m=15 := by
   by_cases hv : (Q i).v ∈ p.need
   · exact Or.inr (singles i (ps hv))
   · exact Or.inl hv
  exact (add_le_add_left (Finset.sum_le_sum (fun j _ => col i j)) _).trans (pl _ _ hh)
 have mass : (∑ i, ∑ j, ∑ r,w i j r) = p.total := by
  rw [pt,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun r _ => cell j r)
 have bonus : (∑ v, p.b v * countTile Q v) = ∑ i,p.b (Q i).v := by
  simp only [countTile, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [mul_ite]
 have price := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => tile i)
 rw [Finset.sum_add_distrib,mass,←bonus] at price
 have bd := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => mul_le_mul_of_nonneg_left (counts v) (pb v))
 have final : (19:ℤ)*p.d < (k:ℤ)*p.d := by
  have hh := threshold.trans_le ((add_le_add_right bd p.total).trans price)
  simpa [nsmul_eq_mul] using hh
 by_contra! hk
 have hb : (k:ℤ)≤19 := by omega
 exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hb (le_of_lt pd))) final
end PEqualNP.Outside.Dual136996
