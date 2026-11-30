import PEqualNP.Defs
namespace LocalEdgeProfile
open PEqualNP.MetaComplexity.NestedCover
variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))

def hit (s : Finset (Fin n)) (x : Fin n) : Bool := decide (x ∈ s)

theorem positive {u v} (uv : G.Adj u v) {s : Finset (Fin n)} (hu : u ∈ s) (hv : v ∈ s) :
    graphFun G A (hit s) = true := by
  have h : ∃ p q, G.Adj p q ∧ hit s p = true ∧ hit s q = true :=
    ⟨u,v,uv,decide_eq_true hu,decide_eq_true hv⟩
  simp [graphFun,h]

theorem low {i j : Fin n} (un : i ∉ A) (vn : j ∉ A) (no : ¬G.Adj i j)
    {s : Finset (Fin n)} (members : ∀ x ∈ s, x = i ∨ x = j) : graphFun G A (hit s) = false := by
  have hm : ¬∃ x ∈ A, hit s x = true := by
    rintro ⟨x,xa,hx⟩
    rcases members x (of_decide_eq_true hx) with rfl | rfl
    · exact un xa
    · exact vn xa
  have he : ¬∃ p q, G.Adj p q ∧ hit s p = true ∧ hit s q = true := by
    rintro ⟨p,q,hp,ps,qs⟩
    rcases members p (of_decide_eq_true ps) with rfl | rfl <;>
      rcases members q (of_decide_eq_true qs) with rfl | rfl
    · exact hp.ne rfl
    · exact no hp
    · exact no hp.symm
    · exact hp.ne rfl
  simp [graphFun,hm,he]

def board {n} (u v a b : Fin n) (context xu xv : Bool) : Finset (Fin n) :=
  (if context then {a,b} else ∅) ∪ (if xu then {u} else ∅) ∪ (if xv then {v} else ∅)

-- A private neighbor at each endpoint suffices. Other cross edges to the switching
-- endpoints may even be present; only the two permanently high arms must be nonadjacent.
theorem selector (u v a b : Fin n) (uv : G.Adj u v) (ua : G.Adj u a) (vb : G.Adj v b)
    (ha : a ∉ A) (hb : b ∉ A) (hu : u ∉ A) (hv : v ∉ A) (ab : ¬G.Adj a b)
    (c x y : Bool) : graphFun G A (hit (board u v a b c x y)) =
      (if c then x || y else x && y) := by
  cases c <;> cases x <;> cases y
  · apply low G A hu hu (G.loopless.irrefl u)
    simp [board]
  · apply low G A hv hv (G.loopless.irrefl v)
    simp [board]
  · apply low G A hu hu (G.loopless.irrefl u)
    simp [board]
  · apply positive G A uv <;> simp [board]
  · apply low G A ha hb ab
    simp [board]
  · apply positive G A vb <;> simp [board]
  · apply positive G A ua <;> simp [board]
  · apply positive G A uv <;> simp [board]
end LocalEdgeProfile
