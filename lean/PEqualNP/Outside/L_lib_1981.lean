import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1981_aux

open Finset

private abbrev Perm (S : Type) := Equiv.Perm S

private def paint (b : Bool) : Fin 3 := if b then 1 else 0

private theorem paint_inj : Function.Injective paint := by
  intro a b h
  cases a <;> cases b <;> simp [paint] at h ⊢

private theorem paint_not_two (b : Bool) : paint b ≠ 2 := by cases b <;> decide +kernel

private theorem is_paint (c : Fin 3) (h : c ≠ 2) : ∃ b, c = paint b := by
  fin_cases c
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩
  · exact (h rfl).elim

private theorem paint_opposite : ∀ a b : Bool, paint a ≠ paint b → b = !a := by decide +kernel
private theorem paint_neg_ne : ∀ a : Bool, paint a ≠ paint (!a) := by decide +kernel

private def NAE (a b c : Bool) : Prop := a ≠ b ∨ b ≠ c

private theorem nae_triangle :
    ∀ (b : Fin 3 → Bool), (∃ x : Fin 3 → Fin 3, ∀ i, x i ≠ x (i+1) ∧ x i ≠ paint (b i)) ↔
      NAE (b 0) (b 1) (b 2) := by unfold NAE; decide +kernel

private theorem nae_clause : ∀ a b c : Bool,
    (∃ h : Bool, NAE a b h ∧ NAE (!h) c false) ↔ (a = true ∨ b = true ∨ c = true) := by
  unfold NAE
  decide +kernel

private abbrev Lit (W : Type) := Bool ⊕ (W × Bool)

private def litEval {W : Type} (f : W → Bool) : Lit W → Bool
  | .inl b => b
  | .inr (x,s) => if s then f x else !f x

private def Sat3 {W : Type} (f : W → Bool) (t : Fin 3 → Lit W) : Prop :=
  litEval f (t 0) = true ∨ litEval f (t 1) = true ∨ litEval f (t 2) = true

private abbrev Vars (P A K : Type) := P ⊕ (A ⊕ K)
private abbrev Hidden (P A K : Type) :=
  Fin 3 ⊕ ((A ⊕ K) ⊕ (Vars P A K ⊕ (K × Bool × Fin 3)))
private abbrev Raw (P A K : Type) := P ⊕ Hidden P A K

private def palRaw {P A K : Type} (i : Fin 3) : Raw P A K := .inr (.inl i)
private def posRaw {P A K : Type} : Vars P A K → Raw P A K
  | .inl p => .inl p
  | .inr a => .inr (.inr (.inl a))
private def negRaw {P A K : Type} (v : Vars P A K) : Raw P A K :=
  .inr (.inr (.inr (.inl v)))
private def triRaw {P A K : Type} (k : K) (j : Bool) (i : Fin 3) : Raw P A K :=
  .inr (.inr (.inr (.inr (k,j,i))))

private def letter {P A K : Type} : P ⊕ A → Vars P A K
  | .inl p => .inl p
  | .inr a => .inr (.inl a)

private def literal {P A K : Type} : Lit (P ⊕ A) → Raw P A K
  | .inl b => palRaw (paint b)
  | .inr (w,s) => if s then posRaw (letter w) else negRaw (letter w)

private def bans {P A K : Type} (t : K → Fin 3 → Lit (P ⊕ A)) (k : K) :
    Bool → Fin 3 → Raw P A K
  | false => ![literal (t k 0),literal (t k 1),posRaw (.inr (.inr k))]
  | true => ![negRaw (.inr (.inr k)),literal (t k 2),palRaw 0]

private abbrev Index (P A K : Type) := (Vars P A K × Fin 3) ⊕ (K × Bool × Fin 3 × Bool)

private def edgeAt {P A K : Type} (t : K → Fin 3 → Lit (P ⊕ A)) :
    Index P A K → Raw P A K × Raw P A K
  | .inl (w,i) => ![(posRaw w,palRaw 2),(negRaw w,palRaw 2),(posRaw w,negRaw w)] i
  | .inr (k,j,i,s) => (triRaw k j i,if s then bans t k j i else triRaw k j (i+1))

private theorem edgeAt_ne {P A K : Type} (t : K → Fin 3 → Lit (P ⊕ A)) (i : Index P A K) :
    (edgeAt t i).1 ≠ (edgeAt t i).2 := by
  rcases i with ⟨w,i⟩ | ⟨k,j,i,s⟩
  · fin_cases i <;> cases w <;> simp [edgeAt,posRaw,negRaw,palRaw]
  · cases s
    · intro h
      have hn : ∀ l : Fin 3, l ≠ l+1 := by decide +kernel
      simp [edgeAt,triRaw,hn] at h
    · cases j <;> fin_cases i
      · change triRaw k false 0 ≠ literal (t k 0)
        generalize t k 0 = z
        rcases z with u | ⟨u,s⟩
        · simp [triRaw,literal,palRaw]
        · cases s <;> cases u <;> simp [triRaw,literal,letter,posRaw,negRaw]
      · change triRaw k false 1 ≠ literal (t k 1)
        generalize t k 1 = z
        rcases z with u | ⟨u,s⟩
        · simp [triRaw,literal,palRaw]
        · cases s <;> cases u <;> simp [triRaw,literal,letter,posRaw,negRaw]
      · simp [edgeAt,bans,triRaw,posRaw]
      · simp [edgeAt,bans,triRaw,negRaw]
      · change triRaw k true 1 ≠ literal (t k 2)
        generalize t k 2 = z
        rcases z with u | ⟨u,s⟩
        · simp [triRaw,literal,palRaw]
        · cases s <;> cases u <;> simp [triRaw,literal,letter,posRaw,negRaw]
      · simp [edgeAt,bans,triRaw,palRaw]

private def CorrectRaw {P A K : Type} (t : K → Fin 3 → Lit (P ⊕ A)) (v : P → Bool)
    (c : Raw P A K → Fin 3) : Prop :=
  (∀ h, c (palRaw h) = h) ∧ (∀ j, c (edgeAt t j).1 ≠ c (edgeAt t j).2) ∧
    ∀ p, c (.inl p) = paint (v p)

private theorem correctRaw_iff {P A K : Type} (t : K → Fin 3 → Lit (P ⊕ A)) (v : P → Bool) :
    (∃ c, CorrectRaw t v c) ↔ ∃ u : A → Bool, ∀ k, Sat3 (Sum.elim v u) (t k) := by
  classical
  constructor
  · rintro ⟨c,hpal,he,hport⟩
    have pf (w : Vars P A K) : ∃ b, c (posRaw w) = paint b :=
      is_paint _ (by have H := he (.inl (w,0)); exact fun h => H (h.trans (hpal 2).symm))
    choose f hf using pf
    have hneg (w : Vars P A K) : c (negRaw w) = paint (!(f w)) := by
      have H := he (.inl (w,1))
      obtain ⟨b,hb⟩ := is_paint (c (negRaw w)) (fun h => H (h.trans (hpal 2).symm))
      have H' : c (posRaw w) ≠ c (negRaw w) := he (.inl (w,2))
      rw [hf,hb] at H'
      rw [hb,paint_opposite _ _ H']
    have hv (p : P) : f (.inl p) = v p := by
      apply paint_inj
      rw [← hf]
      exact hport p
    let u (a : A) := f (.inr (.inl a))
    have eqLit (l : Lit (P ⊕ A)) : c (literal (K := K) l) = paint (litEval (Sum.elim v u) l) := by
      rcases l with b | ⟨w,s⟩
      · exact hpal _
      · cases w <;> cases s <;> simp [literal,litEval,letter,hf,hneg,hv,u]
    refine ⟨u,fun k => ?_⟩
    let b₀ : Fin 3 → Bool := ![litEval (Sum.elim v u) (t k 0),
      litEval (Sum.elim v u) (t k 1),f (.inr (.inr k))]
    let b₁ : Fin 3 → Bool := ![!(f (.inr (.inr k))),litEval (Sum.elim v u) (t k 2),false]
    have H (j : Bool) (i : Fin 3) :
        c (bans t k j i) = paint ((if j then b₁ else b₀) i) := by
      cases j <;> fin_cases i
      · exact eqLit _
      · exact eqLit _
      · exact hf (.inr (.inr k))
      · exact hneg _
      · exact eqLit _
      · exact hpal 0
    have orig (j : Bool) :
        NAE ((if j then b₁ else b₀) 0) ((if j then b₁ else b₀) 1) ((if j then b₁ else b₀) 2) := by
      apply (nae_triangle _).mp
      refine ⟨fun i => c (triRaw k j i),fun i => ⟨he (.inr (k,j,i,false)),?_⟩⟩
      rw [← H]
      exact he (.inr (k,j,i,true))
    exact (nae_clause _ _ _).mp ⟨f (.inr (.inr k)),orig false,orig true⟩
  · rintro ⟨u,hu⟩
    have hs (k : K) := (nae_clause _ _ _).mpr (hu k)
    choose h hh using hs
    let f : Vars P A K → Bool := Sum.elim v (Sum.elim u h)
    let b (k : K) : Bool → Fin 3 → Bool
      | false => ![litEval (Sum.elim v u) (t k 0),litEval (Sum.elim v u) (t k 1),h k]
      | true => ![!(h k),litEval (Sum.elim v u) (t k 2),false]
    have hx (k : K) (j : Bool) : ∃ x : Fin 3 → Fin 3, ∀ i,
        x i ≠ x (i+1) ∧ x i ≠ paint (b k j i) := by
      apply (nae_triangle _).mpr
      cases j
      · exact (hh k).1
      · exact (hh k).2
    choose x hx using hx
    let c : Raw P A K → Fin 3
      | .inl p => paint (v p)
      | .inr (.inl i) => i
      | .inr (.inr (.inl a)) => paint (f (.inr a))
      | .inr (.inr (.inr (.inl w))) => paint (!(f w))
      | .inr (.inr (.inr (.inr (k,j,i)))) => x k j i
    have hp (w : Vars P A K) : c (posRaw w) = paint (f w) := by cases w <;> rfl
    have hn (w : Vars P A K) : c (negRaw w) = paint (!(f w)) := rfl
    have eqLit (l : Lit (P ⊕ A)) : c (literal (K := K) l) = paint (litEval (Sum.elim v u) l) := by
      rcases l with a | ⟨w,s⟩
      · rfl
      · cases w <;> cases s <;> simp [literal,litEval,letter,hp,hn,f]
    have eqBan (k : K) (j : Bool) (i : Fin 3) : c (bans t k j i) = paint (b k j i) := by
      cases j <;> fin_cases i
      · exact eqLit _
      · exact eqLit _
      · exact hp (.inr (.inr k))
      · exact hn _
      · exact eqLit _
      · rfl
    refine ⟨c,fun _ => rfl,?_,fun _ => rfl⟩
    rintro (⟨w,i⟩ | ⟨k,j,i,s⟩)
    · fin_cases i
      · change c (posRaw w) ≠ 2
        rw [hp]
        exact paint_not_two _
      · change c (negRaw w) ≠ 2
        rw [hn]
        exact paint_not_two _
      · change c (posRaw w) ≠ c (negRaw w)
        rw [hp,hn]
        exact paint_neg_ne _
    · cases s
      · exact (hx k j i).1
      · change x k j i ≠ c (bans t k j i)
        rw [eqBan]
        exact (hx k j i).2

private theorem compile {P A K : Type} [Fintype P] [Fintype A] [Fintype K]
    (t : K → Fin 3 → Lit (P ⊕ A)) :
    ∃ (n : ℕ) (E : Finset ((P ⊕ Fin n) × (P ⊕ Fin n))) (pal : Fin 3 ↪ Fin n),
      n + Fintype.card P = 3 + 2*Fintype.card P + 2*Fintype.card A + 8*Fintype.card K ∧
      E.card ≤ 3*(Fintype.card P+Fintype.card A+Fintype.card K)+12*Fintype.card K ∧
      (∀ e ∈ E, e.1 ≠ e.2) ∧
      ∀ v : P → Bool,
        (∃ c : P ⊕ Fin n → Fin 3, (∀ h, c (.inr (pal h)) = h) ∧
          (∀ e ∈ E, c e.1 ≠ c e.2) ∧ ∀ p, c (.inl p) = paint (v p)) ↔
        ∃ u : A → Bool, ∀ k, Sat3 (Sum.elim v u) (t k) := by
  classical
  let n := Fintype.card (Hidden P A K)
  let a : Hidden P A K ≃ Fin n := Fintype.equivFin _
  let full : Raw P A K ≃ P ⊕ Fin n := Equiv.sumCongr (Equiv.refl P) a
  let E := univ.image (fun j : Index P A K => (full (edgeAt t j).1,full (edgeAt t j).2))
  let pal : Fin 3 ↪ Fin n := ⟨fun h => a (.inl h),fun _ _ he => Sum.inl.inj (a.injective he)⟩
  refine ⟨n,E,pal,?_,?_,?_,?_⟩
  · dsimp only [n,Hidden,Vars]
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    ring
  · have h : E.card ≤ Fintype.card (Index P A K) := card_image_le.trans (by rw [card_univ])
    apply h.trans
    dsimp only [Index,Vars]
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  · intro e he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact fun h => edgeAt_ne t j (full.injective h)
  · intro v
    rw [← correctRaw_iff t v]
    constructor
    · rintro ⟨c,hp,he,hv⟩
      refine ⟨c ∘ full,fun h => hp h,fun j => he _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩),hv⟩
    · rintro ⟨c,hp,he,hv⟩
      refine ⟨c ∘ full.symm,?_ ,?_,?_⟩
      · intro h
        change c (full.symm (full (palRaw h))) = h
        rw [full.symm_apply_apply,hp]
      · intro e hm
        obtain ⟨j,_,rfl⟩ := mem_image.mp hm
        change c (full.symm (full (edgeAt t j).1)) ≠ c (full.symm (full (edgeAt t j).2))
        rw [full.symm_apply_apply,full.symm_apply_apply]
        exact he j
      · exact hv

private def flip (s x : Bool) := if s then !x else x
private theorem flip_cancel : ∀ a b x y : Bool, flip a x = flip b y →
    flip (Bool.xor a b) x = y := by decide +kernel
private theorem flip_diff_sym : ∀ a x y : Bool, flip a x ≠ y ↔ flip a y ≠ x := by decide +kernel

private abbrev Port (m : ℕ) (q : Bool → ℕ) :=
  Sigma (fun b : Bool => Bool × Fin m × Fin (q b))
private abbrev Code (m : ℕ) (q : Bool → ℕ) := (b : Bool) → Fin m → Fin (q b) → Bool

private noncomputable def diff {k : ℕ} (s : Bool) (u v : Fin k → Bool) : Finset (Fin k) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun i => flip s (u i) ≠ v i)

private theorem mem_diff {k : ℕ} {s : Bool} {u v : Fin k → Bool} {i : Fin k} :
    i ∈ diff s u v ↔ flip s (u i) ≠ v i := by simp [diff]

private def Sep {m : ℕ} (q e : Bool → ℕ) (b : Bool) : Prop :=
  ∃ w : Fin m → Fin (q b) → Bool, ∀ i j : Fin m, i ≠ j →
    ∀ s : Bool, e b < (diff s (w i) (w j)).card

private abbrev Aux (m : ℕ) := (Fin m × Fin m) ⊕ ((Fin m × Fin (m+1)) ⊕ (Bool × Fin m))
private def sel {m : ℕ} (j i : Fin m) : Aux m := .inl (j,i)
private def chain {m : ℕ} (j : Fin m) (i : Fin (m+1)) : Aux m := .inr (.inl (j,i))
private def sign {m : ℕ} (b : Bool) (j : Fin m) : Aux m := .inr (.inr (b,j))

private abbrev Clause (m : ℕ) (q : Bool → ℕ) :=
  (Sigma fun b : Bool => Fin m × Fin (q b)) ⊕ ((Bool × Fin m) ⊕
    ((Fin m × Fin m) ⊕ (Sigma fun b : Bool => Fin m × Fin m × Fin (q b) × Bool)))

private def vl {W : Type} (x : W) (s : Bool) : Lit W := .inr (x,s)
private def unitClause {W : Type} (l : Lit W) : Fin 3 → Lit W := ![l,.inl false,.inl false]

private def table {m : ℕ} {q : Bool → ℕ} (w : Code m q) :
    Clause m q → Fin 3 → Lit (Port m q ⊕ Aux m)
  | .inl ⟨b,i,k⟩ => unitClause (vl (.inl ⟨b,false,i,k⟩) (w b i k))
  | .inr (.inl (s,j)) => unitClause (vl (.inr (chain j (if s then Fin.last m else 0))) s)
  | .inr (.inr (.inl (j,i))) =>
    ![vl (.inr (chain j i.succ)) false,vl (.inr (chain j i.castSucc)) true,vl (.inr (sel j i)) true]
  | .inr (.inr (.inr ⟨b,j,i,k,s⟩)) =>
    ![vl (.inr (sel j i)) false,vl (.inl ⟨b,true,j,k⟩) (Bool.xor s (w b i k)),vl (.inr (sign b j)) (!s)]

private theorem unit_eq : ∀ a s : Bool, ((if s then a else !a) = true) ↔ a = s := by
  decide +kernel

private theorem unit_eval {W : Type} (f : W → Bool) (x : W) (s : Bool) :
    Sat3 f (unitClause (vl x s)) ↔ f x = s := by
  change ((if s then f x else !(f x)) = true ∨ false = true ∨ false = true) ↔ f x = s
  simp only [Bool.false_eq_true,or_false]
  exact unit_eq _ _

private def guards (selected right code tau s : Bool) : Prop :=
  (!selected) = true ∨ (if Bool.xor s code then right else !right) = true ∨
    (if !s then tau else !tau) = true

private theorem guards_iff : ∀ selected right code tau : Bool,
    (∀ s, guards selected right code tau s) ↔ selected = true → right = flip tau code := by
  unfold guards
  decide +kernel

private def Coupled {m : ℕ} {q : Bool → ℕ} (w : Code m q) (v : Port m q → Bool) : Prop :=
  (∀ b i k, v ⟨b,false,i,k⟩ = w b i k) ∧
  ∃ f : Fin m → Fin m, ∃ t : Bool → Fin m → Bool,
    ∀ b j k, v ⟨b,true,j,k⟩ = flip (t b j) (w b (f j) k)

private theorem table_ok {m : ℕ} {q : Bool → ℕ} (w : Code m q) (v : Port m q → Bool) :
    (∃ u : Aux m → Bool, ∀ k, Sat3 (Sum.elim v u) (table w k)) ↔ Coupled w v := by
  classical
  constructor
  · rintro ⟨u,hu⟩
    have hL (b i k) : v ⟨b,false,i,k⟩ = w b i k := (unit_eval _ _ _).mp (hu (.inl ⟨b,i,k⟩))
    have hstart (j : Fin m) : u (chain j 0) = false := (unit_eval _ _ _).mp (hu (.inr (.inl (false,j))))
    have hend (j : Fin m) : u (chain j (Fin.last m)) = true :=
      (unit_eval _ _ _).mp (hu (.inr (.inl (true,j))))
    have hstep (j i : Fin m) : (!(u (chain j i.succ))) = true ∨
        u (chain j i.castSucc) = true ∨ u (sel j i) = true := hu (.inr (.inr (.inl (j,i))))
    have hs (j : Fin m) : ∃ i : Fin m, u (sel j i) = true := by
      by_contra H
      push Not at H
      have he (r : ℕ) (h : r ≤ m) : u (chain j (⟨r,by omega⟩ : Fin (m+1))) = false := by
        induction r with
        | zero => exact hstart j
        | succ r ih =>
          let i : Fin m := ⟨r,by omega⟩
          have hp : u (chain j i.castSucc) = false := ih (by omega)
          have hh := hstep j i
          simp only [hp,Bool.false_eq_true,H i,or_false] at hh
          change u (chain j i.succ) = false
          cases hz : u (chain j i.succ)
          · rfl
          · simp [hz] at hh
      have hh := (he m le_rfl).symm.trans (hend j)
      cases hh
    choose f hf using hs
    refine ⟨hL,f,fun b j => u (sign b j),?_⟩
    intro b j k
    apply (guards_iff _ _ _ _).mp ?_ (hf j)
    exact fun s => hu (.inr (.inr (.inr ⟨b,j,f j,k,s⟩)))
  · rintro ⟨hL,f,t,hr⟩
    let u : Aux m → Bool
      | .inl (j,i) => decide (i = f j)
      | .inr (.inl (j,k)) => decide ((f j).val < k.val)
      | .inr (.inr (b,j)) => t b j
    refine ⟨u,?_⟩
    rintro (⟨b,i,k⟩ | ⟨s,j⟩ | ⟨j,i⟩ | ⟨b,j,i,k,s⟩)
    · exact (unit_eval _ _ _).mpr (hL b i k)
    · cases s
      · apply (unit_eval _ _ _).mpr
        change decide ((f j).val < 0) = false
        simp
      · apply (unit_eval _ _ _).mpr
        change decide ((f j).val < m) = true
        exact decide_eq_true (f j).isLt
    · change (!(decide ((f j).val < i.val+1))) = true ∨
        decide ((f j).val < i.val) = true ∨ decide (i = f j) = true
      rcases lt_trichotomy (f j).val i.val with h | h | h
      · exact Or.inr (Or.inl (decide_eq_true h))
      · exact Or.inr (Or.inr (decide_eq_true (Fin.ext h.symm)))
      · exact Or.inl (by simp [show ¬ (f j).val < i.val+1 by omega])
    · change guards (decide (i = f j)) (v ⟨b,true,j,k⟩) (w b i k) (t b j) s
      apply (guards_iff _ _ _ _).mpr
      intro he
      have hi : i = f j := of_decide_eq_true he
      subst i
      exact hr b j k

private theorem port_card (m : ℕ) (q : Bool → ℕ) :
    Fintype.card (Port m q) = 2*m*(q false+q true) := by
  simp only [Port,Fintype.card_sigma,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.sum_bool]
  ring

private theorem aux_card (m : ℕ) : Fintype.card (Aux m) = 2*m*m+3*m := by
  simp only [Aux,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

private theorem clause_card (m : ℕ) (q : Bool → ℕ) :
    Fintype.card (Clause m q) = m*(q false+q true)+2*m+m*m+2*m*m*(q false+q true) := by
  simp only [Clause,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_sigma,Fintype.sum_bool]
  ring

private def allowed {m : ℕ} {q : Bool → ℕ} (v : Port m q → Bool)
    (π : Bool → Perm (Fin m)) (s : Bool → Fin m → Bool) (D : (b : Bool) → Fin m → Finset (Fin (q b))) :
    Prop := ∀ b i k, k ∉ D b i → v ⟨b,true,π b i,k⟩ = flip (s b i) (v ⟨b,false,i,k⟩)

private theorem coupled_iff {m : ℕ} {q e : Bool → ℕ} (w : Code m q)
    (hw : ∀ b i j, i ≠ j → ∀ t : Bool, e b < (diff t (w b i) (w b j)).card)
    (π : Bool → Perm (Fin m)) (s : Bool → Fin m → Bool)
    (D : (b : Bool) → Fin m → Finset (Fin (q b))) (hD : ∀ b i, (D b i).card ≤ e b) :
    (∃ v : Port m q → Bool, Coupled w v ∧ allowed v π s D) ↔ π false = π true := by
  classical
  constructor
  · rintro ⟨v,⟨hl,f,t,hr⟩,ha⟩
    have hs (b : Bool) (i : Fin m) : f (π b i) = i := by
      by_contra hn
      let st := Bool.xor (t b (π b i)) (s b i)
      have hsub : diff st (w b (f (π b i))) (w b i) ⊆ D b i := by
        intro k hk
        by_contra h
        have eq := ha b i k h
        rw [hr,hl] at eq
        exact (mem_diff.mp hk) (flip_cancel _ _ _ _ eq)
      have h := (card_le_card hsub).trans (hD b i)
      exact (not_lt_of_ge h) (hw b (f (π b i)) i hn st)
    apply Equiv.ext
    intro i
    have h : f (π true i) = i := hs true i
    have h' := hs false ((π false).symm (π true i))
    rw [(π false).apply_symm_apply,h] at h'
    have := congrArg (π false) h'
    simpa only [(π false).apply_symm_apply] using this
  · intro h
    let f := (π false).symm
    let t (b : Bool) (j : Fin m) := s b (f j)
    let v : Port m q → Bool := fun ⟨b,s,i,k⟩ => if s then flip (t b i) (w b (f i) k) else w b i k
    refine ⟨v,⟨fun _ _ _ => rfl,f,t,fun _ _ _ => rfl⟩,?_⟩
    intro b i k _
    have hh : f (π b i) = i := by
      cases b
      · exact (π false).symm_apply_apply i
      · dsimp only [f]
        rw [h,(π true).symm_apply_apply]
    change flip (s b (f (π b i))) (w b (f (π b i)) k) = flip (s b i) (w b i k)
    rw [hh]

private def budget (m : ℕ) (q : Bool → ℕ) := 200*(m+1)^2*(q false+q true+1)

private def Works {m n : ℕ} (q e : Bool → ℕ)
    (edges : Finset ((Port m q ⊕ Fin n) × (Port m q ⊕ Fin n))) (pal : Fin 3 ↪ Fin n) : Prop :=
  ∀ (π : Bool → Perm (Fin m)) (s : Bool → Fin m → Bool)
    (D : (b : Bool) → Fin m → Finset (Fin (q b))),
    (∀ b i, (D b i).card ≤ e b) →
    ((∃ (v : Port m q → Bool) (c : Port m q ⊕ Fin n → Fin 3),
      (∀ h, c (Sum.inr (pal h)) = h) ∧
      (∀ p ∈ edges, c p.1 ≠ c p.2) ∧
      (∀ p, c (Sum.inl p) = paint (v p)) ∧ allowed v π s D) ↔ π false = π true)

private def Good (m : ℕ) (q e : Bool → ℕ) : Prop :=
  ∃ (n : ℕ) (edges : Finset ((Port m q ⊕ Fin n) × (Port m q ⊕ Fin n))) (pal : Fin 3 ↪ Fin n),
    n + 2*m*(q false+q true) ≤ budget m q ∧ edges.card ≤ budget m q ∧
    (∀ p ∈ edges, p.1 ≠ p.2) ∧ Works q e edges pal

private theorem construct {m : ℕ} {q e : Bool → ℕ} (h : ∀ b, Sep (m := m) q e b) :
    Good m q e := by
  classical
  choose w hw using h
  obtain ⟨n,E,pal,hV,hE,hloop,hC⟩ := compile (table w)
  refine ⟨n,E,pal,?_,?_,hloop,?_⟩
  · rw [port_card,aux_card,clause_card] at hV
    rw [hV]
    unfold budget
    let Q := q false+q true
    change 3 + 2*(2*m*Q) + 2*(2*m*m+3*m) + 8*(m*Q+2*m+m*m+2*m*m*Q) ≤ 200*(m+1)^2*(Q+1)
    nlinarith only [Nat.zero_le Q,Nat.zero_le m,Nat.zero_le (m*Q),Nat.zero_le (m*m),Nat.zero_le (m*m*Q)]
  · rw [port_card,aux_card,clause_card] at hE
    apply hE.trans
    unfold budget
    let Q := q false+q true
    change 3*(2*m*Q+(2*m*m+3*m)+(m*Q+2*m+m*m+2*m*m*Q)) +
      12*(m*Q+2*m+m*m+2*m*m*Q) ≤ 200*(m+1)^2*(Q+1)
    nlinarith only [Nat.zero_le Q,Nat.zero_le m,Nat.zero_le (m*Q),Nat.zero_le (m*m),Nat.zero_le (m*m*Q)]
  · intro π s D hD
    have equiv (v : Port m q → Bool) := (hC v).trans (table_ok w v)
    refine Iff.trans ?_ (coupled_iff w hw π s D hD)
    constructor
    · rintro ⟨v,c,hp,he,hv,ha⟩
      exact ⟨v,(equiv v).mp ⟨c,hp,he,hv⟩,ha⟩
    · rintro ⟨v,hv,ha⟩
      obtain ⟨c,hp,he,hcol⟩ := (equiv v).mpr hv
      exact ⟨v,c,hp,he,hcol,ha⟩

private theorem necessary {m : ℕ} {q e : Bool → ℕ} (h : Good m q e) :
    ∀ b, Sep (m := m) q e b := by
  classical
  obtain ⟨n,E,pal,_,_,_,hW⟩ := h
  let I := Fin m
  let idp (_ : Bool) := Equiv.refl I
  let z (_ : Bool) (_ : I) := false
  let emptyD (b : Bool) (_ : I) : Finset (Fin (q b)) := ∅
  obtain ⟨v,c,hp,he,hv,hA⟩ := (hW idp z emptyD (by intro b i; simp [emptyD])).mpr rfl
  let w (b : Bool) (i : I) (k : Fin (q b)) := v ⟨b,false,i,k⟩
  have hs (b : Bool) (i : I) (k : Fin (q b)) : v ⟨b,true,i,k⟩ = w b i k := by
    exact hA b i k (by simp [emptyD])
  intro b
  refine ⟨w b,?_⟩
  intro i j hij a
  by_contra hb
  have hb' : (diff a (w b i) (w b j)).card ≤ e b := Nat.le_of_not_gt hb
  let π (t : Bool) : Perm I := if t=b then Equiv.swap i j else Equiv.refl I
  let s (t : Bool) (u : I) := if t=b ∧ (u=i ∨ u=j) then a else false
  let D (t : Bool) (u : I) : Finset (Fin (q t)) := univ.filter fun k =>
    flip (s t u) (w t u k) ≠ v ⟨t,true,π t u,k⟩
  have hD (t : Bool) (u : I) : (D t u).card ≤ e t := by
    by_cases ht : t=b
    · subst t
      by_cases hu : u=i
      · subst u
        have hh : D b i = diff a (w b i) (w b j) := by
          ext k
          simp [D,π,s,hs,mem_diff]
        rwa [hh]
      · by_cases hj : u=j
        · subst u
          have hh : D b j = diff a (w b i) (w b j) := by
            ext k
            simpa [D,π,s,hs,mem_diff] using flip_diff_sym a (w b j k) (w b i k)
          rwa [hh]
        · have hh : D b u = ∅ := by
            ext k
            simp [D,π,s,hu,hj,Equiv.swap_apply_of_ne_of_ne,hs,flip]
          simp [hh]
    · have hX : D t u = ∅ := by ext k; simp [D,π,s,ht,hs,flip]
      simp [hX]
  have hA' : allowed v π s D := by
    intro t u k hk
    by_contra hh
    exact hk (mem_filter.mpr ⟨mem_univ _,Ne.symm hh⟩)
  have heq := (hW π s D hD).mp ⟨v,c,hp,he,hv,hA'⟩
  have h₁ : π b i = j := by simp [π]
  have h₂ : π (!b) i = i := by cases b <;> simp [π]
  have h₃ : π b i = π (!b) i := by
    cases b
    · exact congrArg (fun p : Perm I => p i) heq
    · exact congrArg (fun p : Perm I => p i) heq.symm
  exact hij (h₂.symm.trans (h₃.symm.trans h₁))

private theorem sep_eq {m : ℕ} (q e : Bool → ℕ) (b : Bool)
    (d : ∀ P : Prop, Decidable P) (f : Bool → Bool → Bool) (hf : f = flip) :
    (letI : ∀ P : Prop, Decidable P := d
     ∃ w : Fin m → Fin (q b) → Bool, ∀ i j : Fin m, i ≠ j →
       ∀ s : Bool, e b < (Finset.univ.filter (fun k => f s (w i k) ≠ w j k)).card) ↔
    Sep (m := m) q e b := by
  subst f
  have h (w : Fin m → Fin (q b) → Bool) (i j : Fin m) (s : Bool) :
      (@Finset.filter _ (fun k => flip s (w i k) ≠ w j k) (fun _ => d _) univ).card =
        (diff s (w i) (w j)).card := by
    apply congrArg Finset.card
    ext k
    rw [mem_diff,mem_filter]
    simp
  constructor <;> rintro ⟨w,hw⟩ <;> refine ⟨w,fun i j hij s => ?_⟩
  · exact (h w i j s) ▸ hw i j hij s
  · exact (h w i j s).symm ▸ hw i j hij s

private theorem good_eq (m : ℕ) (q e : Bool → ℕ) (f : Bool → Bool → Bool)
    (g : Bool → Fin 3) (hf : f = flip) (hg : g = paint) :
    (∃ n : Nat,
      let V := Port m q ⊕ Fin n
      ∃ (edges : Finset (V × V)) (pal : Fin 3 ↪ Fin n),
        n + 2*m*(q false+q true) ≤ budget m q ∧ edges.card ≤ budget m q ∧
        (∀ p ∈ edges, p.1 ≠ p.2) ∧
        ∀ (π : Bool → Perm (Fin m)) (s : Bool → Fin m → Bool)
          (D : (b : Bool) → Fin m → Finset (Fin (q b))),
          (∀ b i, (D b i).card ≤ e b) →
          ((∃ (v : Port m q → Bool) (c : V → Fin 3),
            (∀ h, c (Sum.inr (pal h)) = h) ∧
            (∀ p ∈ edges, c p.1 ≠ c p.2) ∧
            (∀ p, c (Sum.inl p) = g (v p)) ∧
            ∀ b i k, k ∉ D b i →
              v ⟨b, true, π b i, k⟩ = f (s b i) (v ⟨b, false, i, k⟩)) ↔
            π false = π true)) ↔ Good m q e := by
  subst f; subst g
  rfl

end PEqualNP.Outside.L_lib_1981_aux

theorem PEqualNP.Outside.L_lib_1981 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m : Nat) (q e : Bool → Nat), 2 ≤ m →
  let I := Fin m
  let J := fun b : Bool => Fin (q b)
  let Port := Sigma (fun b : Bool => Bool × I × J b)
  let flip := fun (s x : Bool) => if s then !x else x
  let sep := fun b => ∃ w : I → J b → Bool, ∀ i j : I, i ≠ j →
    ∀ s : Bool, e b < (Finset.univ.filter (fun k => flip s (w i k) ≠ w j k)).card
  let bound := 200*(m+1)^2*(q false+q true+1)
  (∀ b, sep b) ↔
    ∃ n : Nat,
      let V := Port ⊕ Fin n
      ∃ (edges : Finset (V × V)) (pal : Fin 3 ↪ Fin n),
        n + 2*m*(q false+q true) ≤ bound ∧ edges.card ≤ bound ∧
        (∀ p ∈ edges, p.1 ≠ p.2) ∧
        ∀ (π : Bool → Equiv.Perm I) (s : Bool → I → Bool)
          (D : (b : Bool) → I → Finset (J b)),
          (∀ b i, (D b i).card ≤ e b) →
          ((∃ (v : Port → Bool) (c : V → Fin 3),
            (∀ h, c (Sum.inr (pal h)) = h) ∧
            (∀ p ∈ edges, c p.1 ≠ c p.2) ∧
            (∀ p, c (Sum.inl p) = if v p then (1 : Fin 3) else 0) ∧
            ∀ (b : Bool) (i : I) (k : J b), k ∉ D b i →
              v ⟨b, true, π b i, k⟩ = flip (s b i) (v ⟨b, false, i, k⟩)) ↔
            π false = π true) := by
  intro m q e _
  intro I J Port flip sep bound
  have hf : flip = L_lib_1981_aux.flip := by funext s x; cases s <;> simp [flip,L_lib_1981_aux.flip]
  let g (b : Bool) : Fin 3 := @ite _ (b=true) (Classical.propDecidable _) 1 0
  have hg : g = L_lib_1981_aux.paint := by funext b; cases b <;> simp [g,L_lib_1981_aux.paint]
  have H (b : Bool) : sep b ↔ L_lib_1981_aux.Sep (m := m) q e b :=
    L_lib_1981_aux.sep_eq q e b Classical.propDecidable flip hf
  have P := L_lib_1981_aux.good_eq m q e flip g hf hg
  constructor
  · intro hb
    exact P.mpr (L_lib_1981_aux.construct (fun b => (H b).mp (hb b)))
  · intro h b
    exact (H b).mpr (L_lib_1981_aux.necessary (P.mp h) b)
