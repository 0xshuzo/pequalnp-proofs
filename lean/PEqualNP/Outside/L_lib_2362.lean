import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2362_aux

open Finset

private def src : Fin 9 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6, 7, 0]
private def dst : Fin 9 → Fin 8 := ![1, 2, 3, 0, 5, 6, 7, 4, 4]

private abbrev Lift (N : ℕ) := Fin 9 → Equiv.Perm (Fin N)

private def Adj {N : ℕ} (p : Lift N) (x y : Fin 8 × Fin N) : Prop :=
  ∃ e, (x.1 = src e ∧ y.1 = dst e ∧ p e x.2 = y.2) ∨
      (y.1 = src e ∧ x.1 = dst e ∧ p e y.2 = x.2)

private abbrev Path {N : ℕ} (p : Lift N) := Relation.ReflTransGen (Adj p)

private def Permit {q : ℕ} (e : Fin 9) (i j : Fin q) :=
  i = j ∨ (e.val = 8 ∧ (i.val = 0 ∨ j.val = 0))

private theorem jump {N : ℕ} (p : Lift N) (e : Fin 9) (i : Fin N) :
    Path p (src e,i) (dst e,p e i) := .single ⟨e,Or.inl ⟨rfl,rfl,rfl⟩⟩

private theorem back {N : ℕ} {p : Lift N} {x y : Fin 8 × Fin N} (h : Path p x y) :
    Path p y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,he⟩ := h
    exact ih.head ⟨e,he.symm⟩

private theorem sameSide : ∀ e : Fin 9, e ≠ 8 → ((src e).val < 4 ↔ (dst e).val < 4) := by
  decide +kernel

private noncomputable def colorFiber {q N : ℕ} (f : Fin 8 → Fin N → Fin q) (v : Fin 8) (c : Fin q) :
    Finset (Fin N) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  univ.filter (fun i => f v i = c)

private theorem memFiber {q N : ℕ} {f : Fin 8 → Fin N → Fin q} {v : Fin 8} {c : Fin q}
    {i : Fin N} : i ∈ colorFiber f v c ↔ f v i = c := by simp [colorFiber]

private theorem isolate {q N : ℕ} (p : Lift N) (f : Fin 8 → Fin N → Fin q)
    (hInt : ∀ e : Fin 9, e ≠ 8 → ∀ i, f (src e) i = f (dst e) (p e i))
    (a b : Fin q) (hb : ∀ i, f 0 i = a ↔ f 4 (p 8 i) = b)
    (i j : Fin N) (hi : f 0 i = a) (hj : f 0 j ≠ a) (hp : Path p (0,i) (0,j)) : False := by
  let Q (x : Fin 8 × Fin N) : Prop :=
    f x.1 x.2 = if x.1.val < 4 then a else b
  have hStep (e : Fin 9) (i : Fin N) : Q (src e,i) ↔ Q (dst e,p e i) := by
    by_cases he : e = 8
    · subst e
      simpa [Q,src,dst] using hb i
    · unfold Q
      simp only [hInt e he i, (sameSide e he)]
  have hAdj : ∀ ⦃x y⦄, Adj p x y → (Q x ↔ Q y) := by
    rintro ⟨x,i⟩ ⟨y,j⟩ ⟨e,he | he⟩
    · rcases he with ⟨rfl,rfl,rfl⟩
      exact hStep e i
    · rcases he with ⟨rfl,rfl,rfl⟩
      exact (hStep e j).symm
  have hWalk : ∀ ⦃x y⦄, Path p x y → Q x → Q y := by
    intro x y h
    induction h with
    | refl => exact id
    | tail _ h ih => exact fun h₀ => (hAdj h).mp (ih h₀)
  exact hj (hWalk hp hi)

private theorem lower {q r : ℕ} (hq : 2 ≤ q) (hr : 0 < r)
    (p : Lift (r*q)) (f : Fin 8 → Fin (r*q) → Fin q)
    (conn : ∀ x y, Path p x y)
    (law : ∀ e i, Permit e (f (src e) i) (f (dst e) (p e i)))
    (pop : ∀ v c, (colorFiber f v c).card = r) : max 2 (q-1) ≤ r := by
  classical
  letI : NeZero q := ⟨by omega⟩
  have hInt (e : Fin 9) (he : e ≠ 8) (i : Fin (r*q)) :
      f (src e) i = f (dst e) (p e i) := by
    rcases law e i with hh | ⟨he',_⟩
    · exact hh
    · exact (he (Fin.ext he')).elim
  have existsColor (v : Fin 8) (c : Fin q) : ∃ t, f v t = c := by
    have h : 0 < (colorFiber f v c).card := by rw [pop]; exact hr
    obtain ⟨t,ht⟩ := card_pos.mp h
    exact ⟨t,memFiber.mp ht⟩
  have h01 : (0 : Fin q) ≠ (1 : Fin q) := by
    intro he
    have hh := congrArg Fin.val he
    simp [Nat.mod_eq_of_lt (show 1 < q by omega)] at hh
  apply max_le
  · by_contra! h
    have h₁ : r = 1 := by omega
    have same (v : Fin 8) (c : Fin q) (i j : Fin (r*q))
        (hi : f v i = c) (hj : f v j = c) : i = j := by
      obtain ⟨s,hs⟩ := card_eq_one.mp ((pop v c).trans h₁)
      have si : i = s := by
        have hh := memFiber.mpr hi
        rwa [hs,mem_singleton] at hh
      have sj : j = s := by
        have hh := memFiber.mpr hj
        rwa [hs,mem_singleton] at hh
      exact si.trans sj.symm
    obtain ⟨i,hi⟩ := existsColor 0 0
    obtain ⟨j,hj⟩ := existsColor 0 1
    let b := f 4 (p 8 i)
    have hb (s) : f 0 s = 0 ↔ f 4 (p 8 s) = b := by
      constructor
      · intro hs
        rw [same 0 0 s i hs hi]
      · intro hs
        have he := same 4 b (p 8 s) (p 8 i) hs rfl
        rw [(p 8).injective he]
        exact hi
    exact isolate p f hInt 0 b hb i j hi (fun e => h01 (e.symm.trans hj)) (conn _ _)
  · have target (c : Fin q) (hc : c ≠ 0) : ∃ i, f 0 i = 0 ∧ f 4 (p 8 i) = c := by
      by_contra! h
      have h0 (i : Fin (r*q)) (hi : f 4 (p 8 i) = c) : f 0 i = c := by
        have he := law 8 i
        change f 0 i = f 4 (p 8 i) ∨ ((8 : Fin 9).val = 8 ∧
          ((f 0 i).val = 0 ∨ (f 4 (p 8 i)).val = 0)) at he
        rw [hi] at he
        rcases he with he | ⟨_,he | he⟩
        · exact he
        · exact (h i (Fin.ext he) hi).elim
        · exact (hc (Fin.ext he)).elim
      let P := (colorFiber f 4 c).map (p 8).symm.toEmbedding
      have hSub : P ⊆ colorFiber f 0 c := by
        intro i hi
        obtain ⟨s,hs,he⟩ := mem_map.mp hi
        change (p 8).symm s = i at he
        subst i
        exact memFiber.mpr (h0 _ (by simpa using memFiber.mp hs))
      have hEq : P = colorFiber f 0 c := by
        apply eq_of_subset_of_card_le hSub
        simp [P,pop]
      have hb (s) : f 0 s = c ↔ f 4 (p 8 s) = c := by
        constructor
        · intro hs
          have hmem : s ∈ P := hEq.symm ▸ memFiber.mpr hs
          obtain ⟨t,ht,he⟩ := mem_map.mp hmem
          change (p 8).symm t = s at he
          rw [← he,Equiv.apply_symm_apply]
          exact memFiber.mp ht
        · exact h0 s
      obtain ⟨i,hi⟩ := existsColor 0 c
      obtain ⟨j,hj⟩ := existsColor 0 0
      exact isolate p f hInt c c hb i j hi (fun h => hc (h.symm.trans hj)) (conn _ _)
    let c (j : Fin (q-1)) : Fin q := ⟨j.val+1,by omega⟩
    have hc (j : Fin (q-1)) : c j ≠ 0 := by intro h; have e := congrArg Fin.val h; simp [c] at e
    choose i hi hi' using fun j => target (c j) (hc j)
    let F (j : Fin (q-1)) : ↥(colorFiber f 0 0) := ⟨i j,memFiber.mpr (hi j)⟩
    have hF : Function.Injective F := by
      intro j k h
      have hh : i j = i k := congrArg Subtype.val h
      have he : c j = c k := (hi' j).symm.trans ((congrArg (fun t => f 4 (p 8 t)) hh).trans (hi' k))
      exact Fin.ext (by have hh := congrArg Fin.val he; change j.val+1=k.val+1 at hh; omega)
    simpa only [Fintype.card_fin,Fintype.card_coe,pop] using Fintype.card_le_of_injective F hF

private def pack {q r : ℕ} : Fin q × Fin r ≃ Fin (r*q) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm q r))

private def sw {q r : ℕ} [NeZero q] [NeZero r] (hr : q-1 ≤ r) (x : Fin q × Fin r) :
    Fin q × Fin r :=
  if hc : x.1 = 0 then
    if hi : x.2.val < q-1 then (⟨x.2.val+1,by omega⟩,0) else x
  else if hi : x.2 = 0 then (0,⟨x.1.val-1,by have := x.1.isLt; omega⟩) else x

private theorem sw_invol {q r : ℕ} [NeZero q] [NeZero r] (hr : q-1 ≤ r) :
    Function.Involutive (sw hr) := by
  rintro ⟨c,i⟩
  by_cases hc : c = 0
  · subst c
    by_cases hi : i.val < q-1
    · have he : (⟨i.val+1,by omega⟩ : Fin q) ≠ 0 := by
        intro h
        have h' := congrArg Fin.val h
        simp at h'
      simp [sw,hi,he]
    · simp [sw,hi]
  · by_cases hi : i=0
    · subst i
      have h0 : c.val ≠ 0 := fun h => hc (Fin.ext h)
      have hl : c.val-1 < q-1 := by omega
      simp [sw,hc,hl]
      apply Fin.ext
      simp
      omega
    · simp [sw,hc,hi]

private def vertex (b : Bool) (i : Fin 4) : Fin 8 := ⟨4*b.toNat+i.val,by cases b <;> simp <;> omega⟩

private theorem upper {q r : ℕ} (hq : 2 ≤ q) (hr : max 2 (q-1) ≤ r) :
    ∃ (p : Lift (r*q)) (f : Fin 8 → Fin (r*q) → Fin q),
      (∀ x y, Path p x y) ∧
      (∀ e t, Permit e (f (src e) t) (f (dst e) (p e t))) ∧
      ∀ v c, (colorFiber f v c).card = r := by
  classical
  have hr₂ : 2 ≤ r := le_trans (le_max_left _ _) hr
  have hrq : q-1 ≤ r := le_trans (le_max_right _ _) hr
  letI : NeZero r := ⟨by omega⟩
  letI : NeZero q := ⟨by omega⟩
  let B : Equiv.Perm (Fin q × Fin r) := (sw_invol hrq).toPerm _
  let R : Equiv.Perm (Fin q × Fin r) := Equiv.prodCongr (Equiv.refl _) (finRotate r)
  let p (e : Fin 9) : Equiv.Perm (Fin (r*q)) :=
    if e=3 ∨ e=7 then (pack.symm.trans R).trans pack
    else if e=8 then (pack.symm.trans B).trans pack else Equiv.refl _
  let f (_v : Fin 8) (i : Fin (r*q)) := (pack.symm i).1
  have wrap (e : Fin 9) (x : Fin q × Fin r) (h : e=3 ∨ e=7) :
      p e (pack x) = pack (x.1,finRotate r x.2) := by simp [p,h,R,Prod.map]
  have jumpB (x : Fin q × Fin r) : p 8 (pack x) = pack (sw hrq x) := by
    simp [p,B,Function.Involutive.toPerm]
  have toColumn (b : Bool) (k : Fin 4) (i : Fin (r*q)) :
      Path p (vertex b 0,i) (vertex b k,i) := by
    have j₀ : Path p (0,i) (1,i) := by simpa [src,dst,p] using jump p 0 i
    have j₁ : Path p (1,i) (2,i) := by simpa [src,dst,p] using jump p 1 i
    have j₂ : Path p (2,i) (3,i) := by simpa [src,dst,p] using jump p 2 i
    have j₄ : Path p (4,i) (5,i) := by simpa [src,dst,p] using jump p 4 i
    have j₅ : Path p (5,i) (6,i) := by simpa [src,dst,p] using jump p 5 i
    have j₆ : Path p (6,i) (7,i) := by simpa [src,dst,p] using jump p 6 i
    cases b <;> fin_cases k
    · exact .refl
    · exact j₀
    · exact j₀.trans j₁
    · exact (j₀.trans j₁).trans j₂
    · exact .refl
    · exact j₄
    · exact j₄.trans j₅
    · exact (j₄.trans j₅).trans j₆
  have turn (b : Bool) (c : Fin q) (i : Fin r) :
      Path p (vertex b 0,pack (c,i)) (vertex b 0,pack (c,finRotate r i)) := by
    apply (toColumn b 3 (pack (c,i))).trans
    cases b
    · have j := jump p 3 (pack (c,i))
      rw [wrap _ _ (Or.inl rfl)] at j
      exact j
    · have j := jump p 7 (pack (c,i))
      rw [wrap _ _ (Or.inr rfl)] at j
      exact j
  let rep (b : Bool) (c : Fin q) := (vertex b 0,pack (c,(0 : Fin r)))
  have shift (b : Bool) (c : Fin q) (i : ℕ) (hi : i < r) :
      Path p (rep b c) (vertex b 0,pack (c,⟨i,hi⟩)) := by
    induction i with
    | zero => exact .refl
    | succ i ih =>
      have e : finRotate r ⟨i,by omega⟩ = ⟨i+1,hi⟩ := by
        rw [finRotate_apply]
        apply Fin.ext
        simp [Fin.val_add,Nat.mod_eq_of_lt (show 1 < r by omega),Nat.mod_eq_of_lt hi]
      simpa only [e] using (ih (by omega)).trans (turn b c ⟨i,by omega⟩)
  have within (b : Bool) (i : Fin 4) (c : Fin q) (t : Fin r) :
      Path p (rep b c) (vertex b i,pack (c,t)) :=
    (shift b c t.val t.isLt).trans (toColumn b i (pack (c,t)))
  have link (c : Fin q) (t : Fin r) : Path p (rep false c) (rep true (sw hrq (c,t)).1) := by
    have walk := jump p 8 (pack (c,t))
    rw [jumpB] at walk
    exact ((within false 0 c t).trans walk).trans
      (back (within true 0 (sw hrq (c,t)).1 (sw hrq (c,t)).2))
  have near (c : Fin q) (hc : c ≠ 0) : Path p (rep false 0) (rep true c) := by
    let j : Fin r := ⟨c.val-1,by have := c.isLt; omega⟩
    have hj : j.val < q-1 := by
      have hn : c.val ≠ 0 := fun h => hc (Fin.ext h)
      change c.val-1 < q-1
      omega
    have he : (sw hrq ((0 : Fin q),j)).1 = c := by
      simp [sw,hj]
      apply Fin.ext
      have hn : c.val ≠ 0 := fun h => hc (Fin.ext h)
      change c.val-1+1 = c.val
      omega
    simpa only [he] using link 0 j
  have diag (c : Fin q) (hc : c ≠ 0) : Path p (rep false c) (rep true c) := by
    have h1 : (1 : Fin r) ≠ 0 := by intro h; have h' := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (show 1 < r by omega)] at h'
    simpa [sw,hc,h1] using link c (1 : Fin r)
  have zeroRight (c : Fin q) (hc : c ≠ 0) : Path p (rep false c) (rep true 0) := by
    simpa [sw,hc] using link c (0 : Fin r)
  have reachRep (b : Bool) (c : Fin q) : Path p (rep false 0) (rep b c) := by
    have h1 : (1 : Fin q) ≠ 0 := by intro h; have h' := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (show 1 < q by omega)] at h'
    cases b
    · by_cases hc : c=0
      · subst c; exact .refl
      · exact (near c hc).trans (back (diag c hc))
    · by_cases hc : c=0
      · subst c
        exact ((near 1 h1).trans (back (diag 1 h1))).trans (zeroRight 1 h1)
      · exact near c hc
  have all (x : Fin 8 × Fin (r*q)) : Path p (rep false 0) x := by
    obtain ⟨v,t⟩ := x
    obtain ⟨⟨c,j⟩,rfl⟩ := pack.surjective t
    by_cases hv : v.val < 4
    · let i : Fin 4 := ⟨v.val,hv⟩
      have he : vertex false i = v := Fin.ext (by simp [vertex,i])
      exact he ▸ (reachRep false c).trans (within false i c j)
    · let i : Fin 4 := ⟨v.val-4,by omega⟩
      have he : vertex true i = v := Fin.ext (by change 4+(v.val-4)=v.val; omega)
      exact he ▸ (reachRep true c).trans (within true i c j)
  refine ⟨p,f,fun x y => (back (all x)).trans (all y),?_,?_⟩
  · intro e t
    obtain ⟨⟨c,i⟩,rfl⟩ := pack.surjective t
    by_cases hw : e=3 ∨ e=7
    · rw [wrap _ _ hw]
      left
      simp [f]
    · by_cases h8 : e=8
      · subst e
        rw [jumpB]
        simp only [Permit,f,Equiv.symm_apply_apply]
        unfold sw
        split_ifs <;> simp_all
      · left
        simp [p,hw,h8,f]
  · intro v c
    let e : ↥(colorFiber f v c) ≃ Fin r :=
      { toFun := fun t => (pack.symm t.val).2
        invFun := fun i => ⟨pack (c,i),memFiber.mpr (by simp [f])⟩
        left_inv := by
          intro t
          apply Subtype.ext
          have hh : (pack.symm t.val).1 = c := memFiber.mp t.property
          change pack (c,(pack.symm t.val).2) = t.val
          refine (congrArg (fun a => pack (a,(pack.symm t.val).2)) hh.symm).trans ?_
          exact pack.apply_symm_apply _
        right_inv := by intro i; simp }
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_congr e

end PEqualNP.Outside.L_lib_2362_aux

theorem PEqualNP.Outside.L_lib_2362 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q r : Nat, 2 ≤ q → 0 < r →
  let src : Fin 9 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6, 7, 0]
  let dst : Fin 9 → Fin 8 := ![1, 2, 3, 0, 5, 6, 7, 4, 4]
  let allowed := fun (e : Fin 9) (i j : Fin q) =>
    i = j ∨ (e.val = 8 ∧ (i.val = 0 ∨ j.val = 0))
  let joined := fun (π : Fin 9 → Equiv.Perm (Fin (r*q)))
      (x y : Fin 8 × Fin (r*q)) => ∃ e,
    (x.1 = src e ∧ y.1 = dst e ∧ π e x.2 = y.2) ∨
    (y.1 = src e ∧ x.1 = dst e ∧ π e y.2 = x.2)
  (∃ (π : Fin 9 → Equiv.Perm (Fin (r*q))) (f : Fin 8 → Fin (r*q) → Fin q),
    (∀ x y, Relation.ReflTransGen (joined π) x y) ∧
    (∀ e t, allowed e (f (src e) t) (f (dst e) (π e t))) ∧
    ∀ v c, (Finset.univ.filter (fun t => f v t = c)).card = r) ↔
    max 2 (q-1) ≤ r := by
  open PEqualNP.Outside.L_lib_2362_aux in
  intro q r hq hr
  exact ⟨fun ⟨p,f,hc,hl,hp⟩ => lower hq hr p f hc hl hp, upper hq⟩
