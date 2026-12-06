import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30708_aux

def Robust {n : ℕ} (G : Fin n → Fin n → Bool) : Prop :=
  ∀ x y : Fin n, ∃ t : Fin 3 → Fin n, Function.Injective t ∧
    ∀ i j, i < j → G (t i) (t j) = true ∧ s(t i,t j) ≠ s(x,y)

theorem complete {n : ℕ} (G : Fin n → Fin n → Bool) (hn : n = 4)
    (h : ∀ a b, G a b = decide (a ≠ b)) : Robust G := by
  subst n
  intro x y
  let S : Finset (Fin 4) := Finset.univ.erase x
  have hS : S.card = 3 := by simp [S,Finset.card_erase_of_mem]
  let e := (Finset.equivFinOfCardEq hS).symm
  let t : Fin 3 → Fin 4 := fun i => (e i).val
  have ht : Function.Injective t := fun _ _ he => e.injective (Subtype.ext he)
  have hx (i : Fin 3) : t i ≠ x := (Finset.mem_erase.mp (e i).property).1
  refine ⟨t,ht,fun i j hij => ⟨?_,?_⟩⟩
  · simp [h,ht.ne (ne_of_lt hij)]
  · intro h'
    rcases Sym2.eq_iff.mp h' with ⟨he,_⟩ | ⟨_,he⟩
    · exact hx i he
    · exact hx j he

theorem transfer {n m : ℕ} {G : Fin n → Fin n → Bool} {H : Fin m → Fin m → Bool}
    (f : Fin n → Fin m) (a b : Fin n)
    (hit : ∀ u v, G u v = true → f u ≠ f v)
    (keep : ∀ u v, G u v = true → s(u,v) ≠ s(a,b) → H (f u) (f v) = true)
    (h : Robust G) :
    ∃ t : Fin 3 → Fin n, Function.Injective (f ∘ t) ∧ ∀ i j, i < j → H (f (t i)) (f (t j)) = true := by
  obtain ⟨t,_,ht⟩ := h a b
  refine ⟨t,?_,fun i j hij => keep _ _ (ht i j hij).1 (ht i j hij).2⟩
  intro i j he
  by_contra hn
  rcases lt_or_gt_of_ne hn with hh | hh
  · exact hit _ _ (ht i j hh).1 he
  · exact hit _ _ (ht j i hh).1 he.symm

theorem endpoints {α β : Type} (g : α → β) {u v : α} {x y : β}
    (hne : g u ≠ g v) (h : s(g u,g v) = s(x,y)) :
    (∃ p, g p = x) ∧ (∃ q, g q = y) ∧ x ≠ y := by
  rcases Sym2.eq_iff.mp h with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact ⟨⟨u,hu⟩,⟨v,hv⟩,fun he => hne (hu.trans (he.trans hv.symm))⟩
  · exact ⟨⟨v,hv⟩,⟨u,hu⟩,fun he => hne (hu.trans (he.symm.trans hv.symm))⟩

theorem joined {n₁ n₂ n : ℕ} {A : Fin n₁ → Fin n₁ → Bool} {B : Fin n₂ → Fin n₂ → Bool}
    {G : Fin n → Fin n → Bool} {f : Fin n₁ → Fin n} {g : Fin n₂ → Fin n}
    {o : Fin n} (apart : ∀ u v, f u = g v → f u = o)
    {a b : Fin n₁} {c d : Fin n₂}
    (hf : ∀ u v, A u v = true → f u ≠ f v) (hg : ∀ u v, B u v = true → g u ≠ g v)
    (kf : ∀ u v, A u v = true → s(u,v) ≠ s(a,b) → G (f u) (f v) = true)
    (kg : ∀ u v, B u v = true → s(u,v) ≠ s(c,d) → G (g u) (g v) = true)
    (hA : Robust A) (hB : Robust B) : Robust G := by
  obtain ⟨t,hi,ht⟩ := transfer f a b hf kf hA
  obtain ⟨r,hj,hr⟩ := transfer g c d hg kg hB
  intro x y
  by_cases h : (∃ u, f u = x) ∧ (∃ v, f v = y) ∧ x ≠ y
  · obtain ⟨⟨u,hu⟩,⟨v,hv⟩,hne⟩ := h
    refine ⟨g ∘ r,hj,fun i j hij => ⟨hr i j hij,?_⟩⟩
    intro hpair
    obtain ⟨⟨u',hu'⟩,⟨v',hv'⟩,_⟩ := endpoints g (hj.ne (ne_of_lt hij)) hpair
    have hx := apart u u' (hu.trans hu'.symm)
    have hy := apart v v' (hv.trans hv'.symm)
    exact hne (hu.symm.trans (hx.trans (hy.symm.trans hv)))
  · refine ⟨f ∘ t,hi,fun i j hij => ⟨ht i j hij,?_⟩⟩
    intro hpair
    exact h (endpoints f (hi.ne (ne_of_lt hij)) hpair)

def target (u v : Fin 11) : Bool :=
  if (u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)) ∨
    (u.val < 5 ∧ 5 ≤ v.val ∧ v.val < 2 * 5 ∧ ((u.val + 1) % 5 = v.val - 5 ∨ (v.val - 5 + 1) % 5 = u.val)) ∨
    (v.val < 5 ∧ 5 ≤ u.val ∧ u.val < 2 * 5 ∧ ((v.val + 1) % 5 = u.val - 5 ∨ (u.val - 5 + 1) % 5 = v.val)) ∨
    (u.val = 2 * 5 ∧ 5 ≤ v.val ∧ v.val < 2 * 5) ∨ (v.val = 2 * 5 ∧ 5 ≤ u.val ∧ u.val < 2 * 5)
    then true else false

theorem no_triangle : ∀ u v w : Fin 11, target u v = true → target u w = true → target v w = true → False := by
  decide +kernel

end PEqualNP.Outside.L_lib_30708_aux

theorem PEqualNP.Outside.L_lib_30708 :
    ¬ (let n : ℕ := 5
  let M : Fin (2 * n + 1) → Fin (2 * n + 1) → Bool := fun (u v : Fin (2 * n + 1)) =>
      if (u.val < n ∧ v.val < n ∧ ((u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val)) ∨
        (u.val < n ∧ n ≤ v.val ∧ v.val < 2 * n ∧ ((u.val + 1) % n = v.val - n ∨ (v.val - n + 1) % n = u.val)) ∨
        (v.val < n ∧ n ≤ u.val ∧ u.val < 2 * n ∧ ((v.val + 1) % n = u.val - n ∨ (u.val - n + 1) % n = v.val)) ∨
        (u.val = 2 * n ∧ n ≤ v.val ∧ v.val < 2 * n) ∨ (v.val = 2 * n ∧ n ≤ u.val ∧ u.val < 2 * n) then true else false
∃ (len : ℕ) (sz : ℕ → ℕ) (G : (i : ℕ) → Fin (sz i) → Fin (sz i) → Bool),
  0 < len ∧ len ≤ 6 ∧
  sz 0 = 4 ∧ (∀ a b : Fin (sz 0), G 0 a b = decide (a ≠ b)) ∧
  (∀ i, 0 < i → i < len → ∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧
    ∃ (f1 : Fin (sz i1) → Fin (sz i)) (f2 : Fin (sz i2) → Fin (sz i)) (x1 y1 : Fin (sz i1)) (x2 y2 : Fin (sz i2)),
      G i1 x1 y1 = true ∧ G i2 x2 y2 = true ∧ f1 x1 = f2 x2 ∧
      (∀ p q, f1 p = f2 q → f1 p = f1 x1) ∧
      (∀ p q, G i1 p q = true → f1 p ≠ f1 q) ∧ (∀ p q, G i2 p q = true → f2 p ≠ f2 q) ∧
      (∀ w, (∃ p, f1 p = w) ∨ (∃ q, f2 q = w)) ∧
      (∀ w w', G i w w' = true ↔
        ((∃ p q, G i1 p q = true ∧ ¬ (p = x1 ∧ q = y1) ∧ ¬ (p = y1 ∧ q = x1) ∧ f1 p = w ∧ f1 q = w') ∨
         (∃ p q, G i2 p q = true ∧ ¬ (p = x2 ∧ q = y2) ∧ ¬ (p = y2 ∧ q = x2) ∧ f2 p = w ∧ f2 q = w') ∨
         (w = f1 y1 ∧ w' = f2 y2) ∨ (w = f2 y2 ∧ w' = f1 y1)))) ∧
  ∃ g : Fin (sz (len - 1)) → Fin (2 * n + 1), ∀ u v, G (len - 1) u v = true → M (g u) (g v) = true) := by
  rintro ⟨len,sz,G,hlen,_,hn,h0,hstep,g,hg⟩
  have h (i : ℕ) : i < len → Nonempty (Fin (sz i)) ∧ L_lib_30708_aux.Robust (G i) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      by_cases hz : i = 0
      · subst i
        exact ⟨⟨⟨0,by omega⟩⟩,L_lib_30708_aux.complete _ hn h0⟩
      · obtain ⟨i1,i2,h1,h2,f1,f2,x1,y1,x2,y2,_,_,_,hsep,hf1,hf2,_,hE⟩ :=
          hstep i (by omega) hi
        have keep1 (u v : Fin (sz i1)) (huv : G i1 u v = true) (hn : s(u,v) ≠ s(x1,y1)) :
            G i (f1 u) (f1 v) = true :=
          (hE _ _).mpr (Or.inl ⟨u,v,huv,fun e => hn (Sym2.eq_iff.mpr (Or.inl e)),
            fun e => hn (Sym2.eq_iff.mpr (Or.inr e)),rfl,rfl⟩)
        have keep2 (u v : Fin (sz i2)) (huv : G i2 u v = true) (hn : s(u,v) ≠ s(x2,y2)) :
            G i (f2 u) (f2 v) = true :=
          (hE _ _).mpr (Or.inr (Or.inl ⟨u,v,huv,fun e => hn (Sym2.eq_iff.mpr (Or.inl e)),
            fun e => hn (Sym2.eq_iff.mpr (Or.inr e)),rfl,rfl⟩))
        exact ⟨⟨f1 x1⟩,L_lib_30708_aux.joined hsep hf1 hf2 keep1 keep2
          (ih i1 h1 (by omega)).2 (ih i2 h2 (by omega)).2⟩
  obtain ⟨⟨v⟩,hv⟩ := h (len - 1) (by omega)
  obtain ⟨t,_,ht⟩ := hv v v
  exact L_lib_30708_aux.no_triangle (g (t 0)) (g (t 1)) (g (t 2))
    (hg _ _ (ht 0 1 (by decide)).1) (hg _ _ (ht 0 2 (by decide)).1) (hg _ _ (ht 1 2 (by decide)).1)
