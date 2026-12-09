import Mathlib

namespace MatchingRectangleFloor.PositiveThreshold
open Finset

inductive Tree (i : Type) where
  | var (v : i)
  | lit (b : Bool)
  | and (l r : Tree i)
  | or (l r : Tree i)

namespace Tree
variable {i : Type}

def val (x : i → Bool) : Tree i → Bool
  | .var v => x v
  | .lit b => b
  | .and l r => val x l && val x r
  | .or l r => val x l || val x r

def depth : Tree i → ℕ
  | .var _ | .lit _ => 0
  | .and l r | .or l r => max (depth l) (depth r)+1

def vote (a b c : Tree i) := or (or (and a b) (and a c)) (and b c)

theorem depth_vote {a b c : Tree i} {h:ℕ} (a0 : depth a ≤ h) (b0 : depth b ≤ h) (c0 : depth c ≤ h) :
    depth (vote a b c) ≤ h+3 := by simp only [vote,depth];omega

end Tree

end MatchingRectangleFloor.PositiveThreshold

namespace MatchingRectangleFloor.PositiveThreshold.Tree
variable {i : Type}

/-- Padded deterministic transcript. True selects the right subtree. -/
def tape : (n : ℕ) → Tree i → (i→Bool) → (i→Bool) → Fin n → Bool
  | 0, _, _, _ => Fin.elim0
  | _+1,.lit _,_,_ | _+1,.var _,_,_ => fun _ => false
  | n+1,.and a b,x,y => Fin.cons (a.val y) (tape n (if a.val y then b else a) x y)
  | n+1,.or a b,x,y => Fin.cons (!(a.val x)) (tape n (if a.val x then a else b) x y)

def read : (n : ℕ) → Tree i → (Fin n→Bool) → Option i
  | _,.var j,_ => some j
  | _,.lit _,_ => none
  | 0,_,_ => none
  | n+1,.and a b,w | n+1,.or a b,w => read n (if w 0 then b else a) (fun j => w j.succ)

private theorem equal_head {n:ℕ} {a b:Bool} {x y:Fin n→Bool} (h : (Fin.cons a x : Fin (n+1)→Bool) = (Fin.cons b y : Fin (n+1)→Bool)) : a=b := by
  simpa using congrFun h 0

private theorem equal_tail {n:ℕ} {a b:Bool} {x y:Fin n→Bool} (h : (Fin.cons a x : Fin (n+1)→Bool) = (Fin.cons b y : Fin (n+1)→Bool)) : x=y := by
  funext j
  simpa using congrFun h j.succ

theorem tape_cross (n:ℕ) (f : Tree i) (x₁ x₂ y₁ y₂ : i→Bool)
    (eq : tape n f x₁ y₁=tape n f x₂ y₂) : tape n f x₁ y₂=tape n f x₁ y₁ := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    cases f with
    | var j => rfl
    | lit v => rfl
    | and a b =>
      have same : a.val y₁ = a.val y₂ := equal_head eq
      have tail := equal_tail eq
      change tape n (if a.val y₁ then b else a) x₁ y₁=tape n (if a.val y₂ then b else a) x₂ y₂ at tail
      unfold tape
      rw [←same] at tail ⊢
      rw [ih _ tail]
    | or a b =>
      have rev : (!(a.val x₁))=(!(a.val x₂)) := equal_head eq
      have same : a.val x₁ = a.val x₂ := by simpa using congrArg (!·) rev
      have tail := equal_tail eq
      change tape n (if a.val x₁ then a else b) x₁ y₁=tape n (if a.val x₂ then a else b) x₂ y₂ at tail
      rw [←same] at tail
      unfold tape
      rw [ih _ tail]

theorem tape_answer (n : ℕ) (f : Tree i) (x y : i→Bool) (h : f.depth≤n)
    (hx : f.val x=true) (hy : f.val y=false) :
    ∃ j, read n f (tape n f x y)=some j ∧ x j=true ∧ y j=false := by
  induction n generalizing f with
  | zero =>
    cases f with
    | var j => exact ⟨j,rfl,hx,hy⟩
    | lit b => change b=true at hx; change b=false at hy; simp_all
    | and a b => simp [depth] at h
    | or a b => simp [depth] at h
  | succ n ih =>
    cases f with
    | var j => exact ⟨j,rfl,hx,hy⟩
    | lit b => change b=true at hx; change b=false at hy; simp_all
    | and a b =>
      have width : max a.depth b.depth ≤ n := Nat.le_of_succ_le_succ h
      have tx := Bool.and_eq_true_iff.mp hx
      cases row : a.val y with
      | false => simpa [tape,read,row] using ih a ((le_max_left _ _).trans width) tx.1 row
      | true =>
        have rb : b.val y=false := by simpa [val,row] using hy
        simpa [tape,read,row] using ih b ((le_max_right _ _).trans width) tx.2 rb
    | or a b =>
      have width : max a.depth b.depth ≤ n := Nat.le_of_succ_le_succ h
      have ty := Bool.or_eq_false_iff.mp hy
      cases row : a.val x with
      | false =>
        have rb : b.val x=true := by simpa [val,row] using hx
        simpa [tape,read,row] using ih b ((le_max_right _ _).trans width) rb ty.2
      | true => simpa [tape,read,row] using ih a ((le_max_left _ _).trans width) row ty.1

end MatchingRectangleFloor.PositiveThreshold.Tree

namespace MatchingRectangleFloor.PositiveThreshold
open Finset

/-- The mask, padded threshold-formula transcript, and Alice's preimage suffice
as a public label. The answer is the third component of the label. -/
theorem masked_game {m H : ℕ} (hm : 0 < m)
    (F : Finset (Fin m) → Tree (Fin m)) (budget : ∀ A,(F A).depth ≤ H)
    (rep : ∀ A X : Finset (Fin m), (F A).val (fun i => decide (i∈X)) = decide (A.card≤X.card)) :
    ∃ key : Equiv.Perm (Fin m) → Finset (Fin m) × Finset (Fin m) →
        Finset (Fin m) × (Fin H → Bool) × Fin m,
    (∀ π₁ π₂ p₁ p₂,key π₁ p₁=key π₂ p₂ → key π₁ p₂=key π₁ p₁) ∧
    (∀ π p,p.1.card+p.2.card=m+1 → (key π p).2.2∈p.1 ∧ π (key π p).2.2∈p.2) := by
  classical
  let defaultVertex : Fin m := ⟨0,hm⟩
  let image := fun (π : Equiv.Perm (Fin m)) (A : Finset (Fin m)) => A.map π.toEmbedding
  let XX := fun π A (v : Fin m) => decide (v∈image π A)
  let YY := fun (B : Finset (Fin m)) (v:Fin m) => decide (v∈Bᶜ)
  let word := fun (π : Equiv.Perm (Fin m)) (p : Finset (Fin m) × Finset (Fin m)) =>
    Tree.tape H (F p.1) (XX π p.1) (YY p.2)
  let key := fun (π : Equiv.Perm (Fin m)) (p : Finset (Fin m)×Finset (Fin m)) => (p.1, word π p, π.symm ((Tree.read H (F p.1) (word π p)).getD defaultVertex))
  refine ⟨key,?_,?_⟩
  · intro π₁ π₂ p₁ p₂ hk
    have same : p₁.1=p₂.1 := congrArg Prod.fst hk
    have code : word π₁ p₁=word π₂ p₂ := congrArg (fun z => z.2.1) hk
    have cross : word π₁ p₂=word π₁ p₁ := by
      dsimp only [word] at code ⊢
      rw [←same] at code ⊢
      exact Tree.tape_cross H (F p₁.1) (XX π₁ p₁.1) (XX π₂ p₁.1) (YY p₁.2) (YY p₂.2) code
    simp only [key,cross,←same]
  · intro π p legal
    have hx : (F p.1).val (XX π p.1)=true := by simpa [XX,image] using rep p.1 (image π p.1)
    have fewer : ¬ p.1.card≤p.2ᶜ.card := by
      rw [card_compl,Fintype.card_fin];omega
    have hy : (F p.1).val (YY p.2)=false := by simpa [YY,fewer] using rep p.1 p.2ᶜ
    obtain ⟨v,out,xv,yv⟩ := Tree.tape_answer H (F p.1) _ _ (budget _) hx hy
    change Tree.read H (F p.1) (word π p)=some v at out
    have inside : v ∈ image π p.1 := of_decide_eq_true xv
    obtain ⟨i,hi,hiv⟩ := mem_map.mp inside
    have eqiv : π i = v := hiv
    have r : v∈p.2 := by simpa [YY] using yv
    simpa [key,out,←eqiv] using And.intro hi (show π i∈p.2 from eqiv.symm ▸ r)

/-- `m+13h+6` is a deterministic rectangle depth upper bound whenever `m≤2^h`. -/
theorem matching_kw_upper_given_formulas (m h : ℕ) (hm : 0 < m) (hh : m ≤ 2^h)
    (cutoffs : ∀ k : ℕ, 1 ≤ k → k ≤ m → ∃ t : Tree (Fin m),t.depth ≤ 12*h+6 ∧
      ∀ X : Finset (Fin m),t.val (fun i => decide (i∈X))=decide (k≤X.card)) :
    ∃ (leaf : Equiv.Perm (Fin m) → Finset (Fin m) × Finset (Fin m) → Fin (2^(m+13*h+6)))
      (ans : Fin (2^(m+13*h+6)) → Fin m),
    (∀ π₁ π₂ p₁ p₂,leaf π₁ p₁=leaf π₂ p₂ → leaf π₁ p₂=leaf π₁ p₁) ∧
    (∀ π p,p.1.card+p.2.card=m+1 → ans (leaf π p)∈p.1 ∧ π (ans (leaf π p))∈p.2) := by
  classical
  let H := 12*h+6
  have supply (A : Finset (Fin m)) : ∃ T : Tree (Fin m), T.depth ≤ H ∧
      ∀ X : Finset (Fin m),T.val (fun i => decide (i∈X))=decide (A.card≤X.card) := by
    by_cases empty : A.card=0
    · refine ⟨.lit true, by simp [Tree.depth], ?_⟩
      intro X; simp [Tree.val,empty]
    · apply cutoffs A.card (by omega)
      simpa using card_le_univ A
  choose F depth good using supply
  obtain ⟨keys,cross,correct⟩ := masked_game hm F depth good
  let L := Finset (Fin m) × (Fin H → Bool) × Fin m
  have fits : Fintype.card L ≤ 2^(m+13*h+6) := by
    simp only [L,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool]
    calc
      _ ≤ 2^m*(2^H*2^h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)
      _ = _ := by rw [←pow_add,←pow_add];congr 1;dsimp [H];omega
  let cast : Fin (Fintype.card L) ↪ Fin (2^(m+13*h+6)) :=
    ⟨Fin.castLE fits,fun a b eq => Fin.ext (congrArg Fin.val eq)⟩
  let e := (Fintype.equivFin L).toEmbedding.trans cast
  let ans := fun j : Fin (2^(m+13*h+6)) => if hit : ∃ z:L,e z=j then hit.choose.2.2 else ⟨0,hm⟩
  have get (z : L) : ans (e z)=z.2.2 := by
    have hit : ∃ a:L,e a=e z := ⟨z,rfl⟩
    simp only [ans,dif_pos hit]
    rw [e.injective hit.choose_spec]
  refine ⟨fun π p => e (keys π p),ans,?_,?_⟩
  · intro π₁ π₂ p₁ p₂ eq
    exact congrArg e (cross _ _ _ _ (e.injective eq))
  · intro π p legal
    simpa only [get] using correct π p legal

end MatchingRectangleFloor.PositiveThreshold
