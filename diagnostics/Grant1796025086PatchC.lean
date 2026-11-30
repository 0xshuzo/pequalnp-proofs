import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33669.Diamonds

def bit (w : Fin 64) (i : Nat) := (w.val.testBit i).toNat
def pairCap (w : Fin 64) (left right : Bool) : Prop :=
  bit w 0 + bit w 3 = left.toNat ∧ bit w 2 + bit w 5 = right.toNat ∧
  bit w 0 + bit w 1 = 1 ∧ bit w 1 + bit w 2 = 1 ∧
  bit w 3 + bit w 4 = 1 ∧ bit w 4 + bit w 5 = 1
instance (w : Fin 64) (l r : Bool) : Decidable (pairCap w l r) := by unfold pairCap; infer_instance

def diamond (l r : Bool) := (Finset.univ.filter (fun w : Fin 64 => pairCap w l r)).card
def diagonal (z : Nat) (l r : Bool) : Nat := if l=r then if l then z else 1 else 0

theorem base : ∀ l r, diamond l r = diagonal 2 l r := by decide +kernel

def combine (f g : Bool → Bool → Nat) (l r : Bool) : Nat :=
    f l false * g false r + f l true * g true r

theorem tensor (x y : Nat) : combine (diagonal x) (diagonal y) = diagonal (x*y) := by
  funext l r
  cases l <;> cases r <;> simp [combine,diagonal]

def ways : Nat → Bool → Bool → Nat
  | 0 => diagonal 1
  | q+1 => combine (ways q) diamond

theorem chain (q : Nat) : ways q = diagonal (2^q) := by
  induction q with
  | zero => simp [ways]
  | succ q ih =>
    rw [ways,ih,show diamond=diagonal 2 from funext fun l => funext (base l), tensor,pow_succ]

def internalVertices : Nat → Nat
  | 0 => 0
  | q+1 => 6*q + 4
def edgeCount : Nat → Nat
  | 0 => 1
  | q+1 => 7*q + 6

theorem growth (q : Nat) : internalVertices q ≤ 6*q ∧ edgeCount q ≤ 1+7*q := by
  cases q <;> simp [internalVertices,edgeCount] <;> omega
end PEqualNP.Outside.L_meta_33669.Diamonds

namespace PEqualNP.Outside.L_meta_33669.Patch
open PEqualNP.Outside.L_meta_33669.Diamonds
inductive Network where
  | link | cell | series (a b : Network)

def bits : Network → Type
  | .link => Bool
  | .cell => Fin 64
  | .series a b => bits a × Bool × bits b

instance bitsFinite : (g : Network) → Finite (bits g)
  | .link => inferInstanceAs (Finite Bool)
  | .cell => inferInstanceAs (Finite (Fin 64))
  | .series a b => by
    haveI := bitsFinite a
    haveI := bitsFinite b
    exact inferInstanceAs (Finite (bits a × Bool × bits b))

def left : (g : Network) → bits g → Nat
  | .link, x => x.toNat
  | .cell, x => bit x 0 + bit x 3
  | .series a _, x => left a x.1

def right : (g : Network) → bits g → Nat
  | .link, x => x.toNat
  | .cell, x => bit x 2 + bit x 5
  | .series _ b, x => right b x.2.2

def covers : (g : Network) → bits g → Prop
  | .link, _ => True
  | .cell, x => bit x 0 + bit x 1 = 1 ∧ bit x 1 + bit x 2 = 1 ∧
                  bit x 3 + bit x 4 = 1 ∧ bit x 4 + bit x 5 = 1
  | .series a b, x => covers a x.1 ∧ covers b x.2.2 ∧
      right a x.1 + x.2.1.toNat = 1 ∧ left b x.2.2 + x.2.1.toNat = 1

abbrev Fiber (g : Network) (l r : Bool) :=
  {x : bits g // covers g x ∧ left g x=l.toNat ∧ right g x=r.toNat}

def serial (a b : Network) (l r : Bool) :
    Fiber (.series a b) l r ≃ (s : Bool) × (Fiber a l s × Fiber b s r) where
  toFun z := by
    rcases z with ⟨⟨x,c,y⟩,h⟩
    change (covers a x ∧ covers b y ∧ right a x + c.toNat=1 ∧ left b y + c.toNat=1) ∧
      left a x=l.toNat ∧ right b y=r.toNat at h
    refine ⟨!c, ⟨x,h.1.1,h.2.1,?_⟩,⟨y,h.1.2.1,?_,h.2.2⟩⟩
    · have bound := h.1.2.2.1
      cases c <;> simp_all
    · have bound := h.1.2.2.2
      cases c <;> simp_all
  invFun z := by
    rcases z with ⟨s,⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨⟨x,!s,y⟩,⟨hx.1,hy.1,?_,?_⟩,hx.2.1,hy.2.2⟩
    · rw [hx.2.2]; cases s <;> rfl
    · rw [hy.2.1]; cases s <;> rfl
  left_inv z := by
    rcases z with ⟨⟨x,c,y⟩,h⟩
    apply Subtype.ext
    cases c <;> rfl
  right_inv z := by
    rcases z with ⟨s,⟨x,hx⟩,⟨y,hy⟩⟩
    cases s <;> rfl

def linkEquiv (l r : Bool) : Fiber .link l r ≃ {x : Bool // x=l ∧ x=r} where
  toFun x := ⟨x.val,by
    obtain ⟨v,_,a,b⟩ := x
    change v.toNat=l.toNat at a
    change v.toNat=r.toNat at b
    change v=l ∧ v=r
    cases v <;> cases l <;> cases r <;> simp_all [Bool.toNat] <;> rfl⟩
  invFun x := ⟨x.val, trivial,congrArg Bool.toNat x.property.1,congrArg Bool.toNat x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def cellEquiv (l r : Bool) : Fiber .cell l r ≃ {x : Fin 64 // pairCap x l r} where
  toFun z := ⟨z.val,z.property.2.1,z.property.2.2,z.property.1⟩
  invFun z := ⟨z.val,z.property.2.2,z.property.1,z.property.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem count_link (l r : Bool) : Nat.card (Fiber .link l r) = diagonal 1 l r := by
  rw [Nat.card_congr (linkEquiv l r),Nat.card_eq_fintype_card]
  cases l <;> cases r <;> decide

theorem count_cell (l r : Bool) : Nat.card (Fiber .cell l r) = diagonal 2 l r := by
  rw [Nat.card_congr (cellEquiv l r),Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype _).trans (base l r)

theorem count_series (a b : Network) (l r : Bool) :
    Nat.card (Fiber (.series a b) l r) =
      combine (fun s t => Nat.card (Fiber a s t)) (fun s t => Nat.card (Fiber b s t)) l r := by
  classical
  letI (s t : Bool) : Fintype (Fiber a s t) := Fintype.ofFinite _
  letI (s t : Bool) : Fintype (Fiber b s t) := Fintype.ofFinite _
  rw [Nat.card_congr (serial a b l r),Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp [combine,Fintype.card_prod,Nat.card_eq_fintype_card,add_comm]

def chain : Nat → Network
  | 0 => .cell
  | q+1 => .series (chain q) .cell

def expand : Nat → Network
  | 0 => .link
  | q+1 => chain q

theorem count_chain (q : Nat) (l r : Bool) :
    Nat.card (Fiber (chain q) l r) = diagonal (2^(q+1)) l r := by
  induction q generalizing l r with
  | zero => exact count_cell l r
  | succ q ih =>
    rw [chain,count_series]
    simp only [ih,count_cell,tensor,pow_succ (2:Nat) (q+1)]

theorem count_expand (q : Nat) (l r : Bool) :
    Nat.card (Fiber (expand q) l r) = diagonal (2^q) l r := by
  cases q with
  | zero => exact count_link l r
  | succ q => exact count_chain q l r
end PEqualNP.Outside.L_meta_33669.Patch
