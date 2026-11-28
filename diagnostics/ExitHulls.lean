import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_166.ExitHulls
variable {V : Type}
inductive Tree (V : Type) where
  | leaf
  | node (v : V) (left right : Tree V)

def path (t : Tree V) (x : V → Bool) : List Bool :=
  match t with
  | .leaf => []
  | .node v l r => x v :: (if x v then path r x else path l x)

def inHull (A : Set (V → Bool)) (x : V → Bool) := ∀ v, ∃ a ∈ A, x v = a v

theorem path_hull (t : Tree V) (A : Set (V → Bool)) (x r : V → Bool)
    (h : inHull A x) (same : ∀ a ∈ A, path t a = path t r) : path t x = path t r := by
  induction t with
  | leaf => rfl
  | node v l rtree il ir =>
    have side (a) (ha : a ∈ A) : a v = r v := (List.cons.inj (same a ha)).1
    obtain ⟨a,ha,eq⟩ := h v
    have xeq := eq.trans (side a ha)
    cases b : r v with
    | false =>
      have rest (w) (hw : w ∈ A) : path l w = path l r := by
        simpa [path,side w hw,b] using (same w hw)
      simpa [path,xeq,b] using il rest
    | true =>
      have rest (w) (hw : w ∈ A) : path rtree w = path rtree r := by
        simpa [path,side w hw,b] using (same w hw)
      simpa [path,xeq,b] using ir rest

theorem two_exits (t : Tree V) (A : Set (V → Bool)) (r x y b : V → Bool)
    (hr : ∀ a ∈ A, path t a = path t r)
    (bridge : inHull A b) (mix : ∀ v, b v = x v ∨ b v = y v)
    (diff : path t x ≠ path t r) : path t x ≠ path t y := by
  intro eq
  have pair : inHull ({x,y} : Set (V → Bool)) b := by
    intro v
    rcases mix v with q|q
    · exact ⟨x,by simp,q⟩
    · exact ⟨y,by simp,q⟩
  have join : ∀ a ∈ ({x,y} : Set (V → Bool)), path t a = path t x := by
    intro a member
    rcases (show a=x ∨ a=y by simpa using member) with h|h
    · rw [h]
    · rw [h,eq]
  exact diff ((path_hull t _ b x pair join).symm.trans (path_hull t _ b r bridge hr))
end PEqualNP.Outside.L_pcx_166.ExitHulls
