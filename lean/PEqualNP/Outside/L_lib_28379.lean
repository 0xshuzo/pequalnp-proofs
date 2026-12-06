import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28379_aux

def turn (x y : Fin 3) : ℤ := if x + 1 = y then 1 else -1

theorem turn_flip : ∀ x y : Fin 3, x ≠ y → turn y x = -turn x y := by decide

theorem turn_square : ∀ a b c f : Fin 3,
    a ≠ b → b ≠ c → c ≠ f → f ≠ a →
    turn a b + turn b c + turn c f + turn f a = 0 := by decide

def signed (col : ℕ → Fin 3) (x y : ℕ) : ℤ :=
  if col x = col y then (if x < y then 1 else -1) else turn (col x) (col y)

theorem signed_unit (col : ℕ → Fin 3) (x y : ℕ) :
    signed col x y = 1 ∨ signed col x y = -1 := by
  unfold signed turn
  split_ifs <;> simp

theorem signed_flip (col : ℕ → Fin 3) {x y : ℕ} (h : x ≠ y) :
    signed col y x = -signed col x y := by
  by_cases eq : col x = col y
  · rcases lt_or_gt_of_ne h with lt | gt
    · simp [signed,eq,lt,Nat.not_lt_of_gt lt]
    · simp [signed,eq,gt,Nat.not_lt_of_gt gt]
  · simpa [signed,eq,Ne.symm eq] using turn_flip (col x) (col y) eq

def Adj (G : List (ℕ × ℕ)) (x y : ℕ) : Prop := (x,y) ∈ G ∨ (y,x) ∈ G

def Added (u v x y : ℕ) : Prop := (x = u ∧ y = v) ∨ (x = v ∧ y = u)

def Joined (E : ℕ → ℕ → Prop) (u v x y : ℕ) : Prop := E x y ∨ Added u v x y

theorem joined_ne {E : ℕ → ℕ → Prop} {u v x y : ℕ}
    (ne : ∀ x y, E x y → x ≠ y) (uv : u ≠ v) (h : Joined E u v x y) : x ≠ y := by
  rcases h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ne _ _ h
  · exact uv
  · exact Ne.symm uv

theorem old_at_outside {E : ℕ → ℕ → Prop} {u v x y : ℕ} (h : Joined E u v x y)
    (outside : (x ≠ u ∧ x ≠ v) ∨ (y ≠ u ∧ y ≠ v)) : E x y := by
  rcases h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h
  · simp at outside
  · simp at outside

theorem first_old {E : ℕ → ℕ → Prop} {u v a b c f : ℕ}
    (sym : ∀ {x y}, E x y → E y x) (ne : ∀ x y, E x y → x ≠ y) (uv : u ≠ v)
    (noPath : ∀ x y, E u x → E x y → E y v → False)
    (ab : Joined E u v a b) (bc : Joined E u v b c)
    (cf : Joined E u v c f) (fa : Joined E u v f a) (ac : a ≠ c) (bf : b ≠ f) : E a b := by
  rcases ab with old | added
  · exact old
  · have cb := Ne.symm (joined_ne ne uv bc)
    have fna := joined_ne ne uv fa
    have cout : c ≠ u ∧ c ≠ v := by
      rcases added with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨Ne.symm ac,cb⟩
      · exact ⟨cb,Ne.symm ac⟩
    have fout : f ≠ u ∧ f ≠ v := by
      rcases added with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨fna,Ne.symm bf⟩
      · exact ⟨Ne.symm bf,fna⟩
    have bc' := old_at_outside bc (Or.inr cout)
    have cf' := old_at_outside cf (Or.inl cout)
    have fa' := old_at_outside fa (Or.inl fout)
    rcases added with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (noPath f c (sym fa') (sym cf') (sym bc')).elim
    · exact (noPath c f bc' cf' fa').elim

theorem joined_square {E : ℕ → ℕ → Prop} {u v a b c f : ℕ}
    (col : ℕ → Fin 3) (sym : ∀ {x y}, E x y → E y x)
    (proper : ∀ x y, E x y → col x ≠ col y) (uv : u ≠ v)
    (noPath : ∀ x y, E u x → E x y → E y v → False)
    (ab : Joined E u v a b) (bc : Joined E u v b c)
    (cf : Joined E u v c f) (fa : Joined E u v f a) :
    signed col a b + signed col b c + signed col c f + signed col f a = 0 := by
  have ne (x y) (h : E x y) : x ≠ y := fun eq => proper x y h (congrArg col eq)
  by_cases ac : a = c
  · subst c
    have e₁ := signed_flip col (joined_ne ne uv ab)
    have e₂ := signed_flip col (joined_ne ne uv cf)
    omega
  by_cases bf : b = f
  · subst f
    have e₁ := signed_flip col (joined_ne ne uv ab)
    have e₂ := signed_flip col (joined_ne ne uv bc)
    omega
  have e₁ := proper _ _ (first_old sym ne uv noPath ab bc cf fa ac bf)
  have e₂ := proper _ _ (first_old sym ne uv noPath bc cf fa ab bf (Ne.symm ac))
  have e₃ := proper _ _ (first_old sym ne uv noPath cf fa ab bc (Ne.symm ac) (Ne.symm bf))
  have e₄ := proper _ _ (first_old sym ne uv noPath fa ab bc cf (Ne.symm bf) ac)
  simpa only [signed,ite_eq_right e₁,ite_eq_right e₂,ite_eq_right e₃,ite_eq_right e₄] using
    turn_square _ _ _ _ e₁ e₂ e₃ e₄

end PEqualNP.Outside.L_lib_28379_aux

theorem PEqualNP.Outside.L_lib_28379 : (∀ (A B : List (ℕ × ℕ)) (n a1 b1 a2 b2 : ℕ) (colA colB : ℕ → Fin 3),
  (∀ e ∈ A, e.1 < n ∧ e.2 < n ∧ colA e.1 ≠ colA e.2) →
  (∀ e ∈ B, colB e.1 ≠ colB e.2) →
  a1 < n → b1 < n → a1 ≠ b1 → a2 ≠ b2 →
  (a1, b1) ∉ A → (b1, a1) ∉ A → (a2, b2) ∉ B → (b2, a2) ∉ B →
  let sh : ℕ → ℕ := fun v => if v = a2 then a1 else n + v
  let H : List (ℕ × ℕ) := A ++ B.map (fun e => (sh e.1, sh e.2)) ++ [(b1, n + b2)]
  ∃ d : ℕ → ℕ → ℤ,
    (∀ e ∈ H, (d e.1 e.2 = 1 ∨ d e.1 e.2 = -1) ∧ d e.2 e.1 = - d e.1 e.2) ∧
    ∀ a b c f : ℕ,
      ((a, b) ∈ H ∨ (b, a) ∈ H) → ((b, c) ∈ H ∨ (c, b) ∈ H) →
      ((c, f) ∈ H ∨ (f, c) ∈ H) → ((f, a) ∈ H ∨ (a, f) ∈ H) →
      d a b + d b c + d c f + d f a = 0) := by
  intro A B n a1 b1 a2 b2 colA colB hA hB ha1 hb1 ab1 ab2 missA revA missB revB sh H
  let E (x y : ℕ) := L_lib_28379_aux.Adj A x y ∨
    ∃ i j, L_lib_28379_aux.Adj B i j ∧ sh i = x ∧ sh j = y
  have sym {x y} (e : E x y) : E y x := by
    rcases e with h | ⟨i,j,h,hi,hj⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨j,i,h.symm,hj,hi⟩
  have infoA {x y} (e : L_lib_28379_aux.Adj A x y) :
      x < n ∧ y < n ∧ colA x ≠ colA y := by
    rcases e with h | h
    · exact hA (x,y) h
    · obtain ⟨hy,hx,ne⟩ := hA (y,x) h
      exact ⟨hx,hy,Ne.symm ne⟩
  have infoB {i j} (e : L_lib_28379_aux.Adj B i j) : colB i ≠ colB j := by
    rcases e with h | h
    · exact hB (i,j) h
    · exact Ne.symm (hB (j,i) h)
  let perm := Equiv.swap (colB a2) (colA a1)
  let col (x : ℕ) := if x < n then colA x else perm (colB (x-n))
  have moved (i : ℕ) : col (sh i) = perm (colB i) := by
    by_cases hi : i = a2
    · subst i
      simp [col,sh,ha1,perm]
    · simp [col,sh,hi]
  have proper (x y) (e : E x y) : col x ≠ col y := by
    rcases e with h | ⟨i,j,h,rfl,rfl⟩
    · obtain ⟨hx,hy,ne⟩ := infoA h
      simpa [col,hx,hy] using ne
    · rw [moved,moved]
      exact perm.injective.ne (infoB h)
  have low {i} (h : sh i < n) : i = a2 := by
    by_contra hi
    simp [sh,hi] at h
  have inj : Function.Injective sh := by
    intro i j he
    by_cases hi : i = a2 <;> by_cases hj : j = a2 <;> simp [sh,hi,hj] at he <;> omega
  have sb : sh b2 = n+b2 := by simp [sh,Ne.symm ab2]
  have leftNeighbor {x} (e : E b1 x) : x < n ∧ x ≠ a1 := by
    rcases e with h | ⟨i,_,_,hi,_⟩
    · refine ⟨(infoA h).2.1,?_⟩
      rintro rfl
      exact h.elim revA missA
    · have hi' := low (by rw [hi]; exact hb1 : sh i < n)
      have eq : a1 = b1 := by simpa [sh,hi'] using hi
      exact (ab1 eq).elim
  have rightNeighbor {y} (e : E y (n+b2)) : n ≤ y := by
    rcases e with h | ⟨i,j,h,hi,hj⟩
    · have hy := (infoA h).2.1
      omega
    · have ej := inj (hj.trans sb.symm)
      subst j
      have hia : i ≠ a2 := by
        rintro rfl
        exact h.elim missB revB
      rw [← hi]
      simp [sh,hia]
  have noPath (x y) (ux : E b1 x) (xy : E x y) (yv : E y (n+b2)) : False := by
    obtain ⟨hx,hxa⟩ := leftNeighbor ux
    have hy := rightNeighbor yv
    rcases xy with h | ⟨i,_,_,hi,_⟩
    · exact (Nat.not_lt.mpr hy) (infoA h).2.1
    · have hi' := low (by rw [hi]; exact hx : sh i < n)
      exact hxa (by simpa [sh,hi'] using hi.symm)
  have forward {x y} (h : (x,y) ∈ H) : L_lib_28379_aux.Joined E b1 (n+b2) x y := by
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · obtain ⟨⟨i,j⟩,hij,eq⟩ := List.mem_map.mp h
        exact Or.inl (Or.inr ⟨i,j,Or.inl hij,(Prod.mk.inj eq).1,(Prod.mk.inj eq).2⟩)
    · exact Or.inr (Or.inl (Prod.mk.inj (List.mem_singleton.mp h)))
  have joined {x y} (h : L_lib_28379_aux.Adj H x y) : L_lib_28379_aux.Joined E b1 (n+b2) x y := by
    rcases h with h | h
    · exact forward h
    · rcases forward h with e | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Or.inl (sym e)
      · exact Or.inr (Or.inr ⟨h₂,h₁⟩)
      · exact Or.inr (Or.inl ⟨h₂,h₁⟩)
  have uv : b1 ≠ n+b2 := by omega
  refine ⟨L_lib_28379_aux.signed col,?_,?_⟩
  · rintro ⟨x,y⟩ h
    have ne (i j) (he : E i j) : i ≠ j := fun eq => proper i j he (congrArg col eq)
    exact ⟨L_lib_28379_aux.signed_unit col x y,
      L_lib_28379_aux.signed_flip col (L_lib_28379_aux.joined_ne ne uv (forward h))⟩
  · intro a b c f ab bc cf fa
    exact L_lib_28379_aux.joined_square col sym proper uv noPath
      (joined ab) (joined bc) (joined cf) (joined fa)
