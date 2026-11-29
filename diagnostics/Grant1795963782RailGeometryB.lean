import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9838.FreeRail

open Finset
abbrev P := Fin 20
abbrev F := Fin 95
abbrev X := P → Bool
abbrev Signal := X → Bool
class Layout where
  hole : P
  row : F → P
  col : F → P
  has : P → P → Bool
  flags : ∀ i j,row i=row j → col i=col j → i=j
  edgeHere : ∀ i, has (row i) (col i) = true
  common : ∀ p q a b,has p a=true → has p b=true → has q a=true → has q b=true → a≠b → p=q
variable [Layout]
open Layout
def out (p : P) : X := fun j => (j != hole) && !(has p j)
def one (q : P) : X := fun j => decide (j=q)
def fires (v : Signal) (i : F) := v (one (col i)) = true ∧ v (out (row i)) = false
def mono (v : Signal) := ∀ x y : X, x hole=false → y hole=false → (∀ q,x q=true → y q=true) → v x=true → v y=true
def raw (q : P) : Signal := fun x => x q
def meet (u v : Signal) : Signal := fun x => u x && v x
def join (u v : Signal) : Signal := fun x => u x || v x




theorem forced {v : Signal} (m : mono v) {i : F} (hi : fires v i) {r : P}
    (off : v (out r)=false) (away : col i ≠ hole) : has r (col i)=true := by
  by_contra ne
  have no : has r (col i) = false := by
    cases h : has r (col i) with
    | false => rfl
    | true => exact False.elim (ne h)
  have ex : out r (col i)=true := by simp [out,away,no]
  have sub : ∀ q,one (col i) q=true → out r q=true := by
    intro q eq
    have qeq : q=col i := by simpa [one] using eq
    exact qeq ▸ ex
  have h1 : one (col i) hole=false := by simp [one,Ne.symm away]
  have h2 : out r hole=false := by simp [out]
  have yes := m _ _ h1 h2 sub hi.1
  rw [off] at yes
  contradiction

def uniform (c : F → F) (v : Signal) :=
  ∀ i j,row i=row j → fires v i → fires v j → c i=c j

theorem uniqueRow {v : Signal} (m : mono v) {i j a b : F}
    (ij : row i=row j) (ab : row a=row b) (hij : i≠j) (hab : a≠b)
    (fi : fires v i) (fj : fires v j) (fa : fires v a) (fb : fires v b) : row i=row a := by
  have dif : col i ≠ col j := fun e => hij (flags i j ij e)
  have dif2 : col a ≠ col b := fun e => hab (flags a b ab e)
  have ei := edgeHere i
  have ej : has (row i) (col j)=true := by simpa only [ij] using edgeHere j
  have ea := edgeHere a
  have eb : has (row a) (col b)=true := by simpa only [ab] using edgeHere b
  by_cases pi : col i=hole ∨ col j=hole
  · by_cases pa : col a=hole ∨ col b=hole
    · have atI : has (row i) hole=true := pi.elim (fun e => e ▸ ei) (fun e => e ▸ ej)
      have atA : has (row a) hole=true := pa.elim (fun e => e ▸ ea) (fun e => e ▸ eb)
      by_cases ip : col i=hole
      · have jp : col j ≠ hole := by intro h; exact dif (ip.trans h.symm)
        exact common _ _ _ _ ej atI (forced m fj fa.2 jp) atA jp
      · exact common _ _ _ _ ei atI (forced m fi fa.2 ip) atA ip
    · have na : col a≠hole := fun e => pa (Or.inl e)
      have nb : col b≠hole := fun e => pa (Or.inr e)
      exact common _ _ _ _ (forced m fa fi.2 na) (forced m fb fi.2 nb) ea eb dif2
  · have ni : col i≠hole := fun e => pi (Or.inl e)
    have nj : col j≠hole := fun e => pi (Or.inr e)
    exact common _ _ _ _ ei ej (forced m fi fa.2 ni) (forced m fj fa.2 nj) dif


end PEqualNP.Outside.L_meta_9838.FreeRail
