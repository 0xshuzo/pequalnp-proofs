import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10025.ParityShore
open Finset
open scoped BigOperators
abbrev P := Fin 25
abbrev Q := Fin 30
abbrev F := ZMod 2
abbrev Box := Finset P × Finset Q

def rows : Array ℕ := #[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def N : Matrix P Q F := fun p l => if (rows[p.val]!).testBit l.val then 0 else 1
def A {k : ℕ} (R : Fin k → Box) : Matrix P (Fin k) F := fun p t => if p ∈ (R t).1 then 1 else 0
def B {k : ℕ} (R : Fin k → Box) : Matrix (Fin k) Q F := fun t l => if l ∈ (R t).2 then 1 else 0
def cls (l : Q) : ℕ := l.val/5
def hole (l : Q) : Fin 5 := ⟨l.val % 5, Nat.mod_lt _ (by decide)⟩
def pivot (c : Fin 5) (l : Q) : Q := ⟨5*cls l+c.val, by unfold cls; omega⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem rowDot : ∀ i j : P, (∑ l, N i l * N j l) = if i=j then 0 else 1 := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem colDot : ∀ i j : Q, (∑ p, N p i * N p j) =
    if i=j then 0 else if cls i=cls j then 1 else 0 := by
  intro i
  fin_cases i <;> decide +kernel

theorem rowDual (i j b : P) (h : i ≠ b) :
    (∑ l, N i l * (N j l + N b l)) = if i=j then 1 else 0 := by
  simp_rw [mul_add]
  rw [sum_add_distrib, rowDot, rowDot]
  by_cases e : i=j <;> simp [e,h] <;> decide

theorem colDual (i j : Q) (c : Fin 5) (h : hole i ≠ c) :
    (∑ p, (N p j + N p (pivot c j)) * N p i) = if j=i then 1 else 0 := by
  have hc : cls (pivot c j) = cls j := by unfold cls pivot; dsimp; omega
  have he : pivot c j ≠ i := by
    intro eq
    apply h
    rw [← eq]
    apply Fin.ext
    unfold hole pivot
    dsimp
    omega
  simp_rw [add_mul]
  rw [sum_add_distrib, colDot, colDot]
  by_cases e : j=i
  · subst j
    simp [hc,he]
  · by_cases d : cls j=cls i <;> simp [e,d,he,hc] <;> decide

private theorem dimFactor {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (X : Matrix I J F) (Y : Matrix J K F) : (X*Y).rank ≤ Fintype.card J := by
  calc (X*Y).rank ≤ X.rank := Matrix.rank_mul_le_left _ _
       _ = Module.finrank F (LinearMap.range X.mulVecLin) := rfl
       _ ≤ Module.finrank F (J → F) := LinearMap.finrank_range_le _
       _ = Fintype.card J := Module.finrank_pi F

theorem rowCapacity {k : ℕ} (R : Fin k → Box) (b : P) (S : Finset P)
    (avoids : b ∉ S) (clean : ∀ i ∈ S, ∀ l, (A R * B R) i l = N i l) : S.card ≤ k := by
  classical
  let X : Matrix S (Fin k) F := fun i t => A R i.val t
  let Y : Matrix Q S F := fun l j => N j.val l + N b l
  have eq : (X * B R) * Y = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have entry (l : Q) : (X * B R) i l = N i.val l := clean i.val i.property l
    simp_rw [entry]
    change (∑ l, N i.val l * (N j.val l + N b l)) = _
    have hi : i.val ≠ b := fun he => avoids (he ▸ i.property)
    rw [rowDual _ _ _ hi]
    simp
  rw [Matrix.mul_assoc] at eq
  have dim := dimFactor X (B R * Y)
  rw [eq, Matrix.rank_one] at dim
  simpa using dim

theorem colCapacity {k : ℕ} (R : Fin k → Box) (c : Fin 5) (S : Finset Q)
    (avoids : ∀ l ∈ S, hole l ≠ c) (clean : ∀ l ∈ S, ∀ p, (A R * B R) p l = N p l) :
    S.card ≤ k := by
  classical
  let X : Matrix S P F := fun j p => N p j.val + N p (pivot c j.val)
  let Y : Matrix (Fin k) S F := fun t i => B R t i.val
  have eq : X * (A R * Y) = 1 := by
    ext j i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have entry (p : P) : (A R * Y) p i = N p i.val := clean i.val i.property p
    simp_rw [entry]
    change (∑ p, (N p j.val + N p (pivot c j.val)) * N p i.val) = _
    rw [colDual _ _ _ (avoids i.val i.property)]
    simp
  rw [← Matrix.mul_assoc] at eq
  have dim := dimFactor (X * A R) Y
  rw [eq, Matrix.rank_one] at dim
  simpa using dim

end PEqualNP.Outside.L_meta_10025.ParityShore
