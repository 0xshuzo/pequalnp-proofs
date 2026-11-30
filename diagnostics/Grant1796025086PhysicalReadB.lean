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
namespace PEqualNP.Outside.L_meta_33669.Graft
open PEqualNP.Outside.L_meta_33669.Patch PEqualNP.Outside.L_meta_33669.Diamonds Finset

abbrev Marks (d : Nat) := Fin d → Bool
abbrev Outer {d : Nat} (legal : Marks d → Marks d → Prop) :=
  {m : Marks d × Marks d // legal m.1 m.2}
abbrev Accept {d : Nat} (legal : Marks d → Marks d → Prop) :=
  {m : Marks d // legal m m}
abbrev Wide {d : Nat} (legal : Marks d → Marks d → Prop) (q : Fin d → Nat) :=
  (m : Outer legal) × ((i : Fin d) → Fiber (expand (q i)) (m.val.1 i) (m.val.2 i))
abbrev Thin {d : Nat} (legal : Marks d → Marks d → Prop) (q : Fin d → Nat) :=
  (m : Accept legal) × ((i : Fin d) → Fiber (expand (q i)) (m.val i) (m.val i))

def agree {q : Nat} {a b : Bool} (x : Fiber (expand q) a b) : a=b := by
  by_contra h
  have e := count_expand q a b
  simp [diagonal,h] at e
  have nz : 0 < Nat.card (Fiber (expand q) a b) := by
    letI : Nonempty (Fiber (expand q) a b) := ⟨x⟩
    exact Nat.card_pos
  omega

noncomputable def trim {d : Nat} (legal : Marks d → Marks d → Prop) (q : Fin d → Nat) :
    Wide legal q ≃ Thin legal q where
  toFun z := by
    obtain ⟨⟨⟨l,r⟩,hl⟩,atoms⟩ := z
    have e : l=r := funext (fun i => agree (atoms i))
    subst r
    exact ⟨⟨l,hl⟩,atoms⟩
  invFun z := ⟨⟨(z.1.val,z.1.val),z.1.property⟩,z.2⟩
  left_inv z := by
    obtain ⟨⟨⟨l,r⟩,hl⟩,atoms⟩ := z
    have e : l=r := funext (fun i => agree (atoms i))
    subst r
    rfl
  right_inv z := by rcases z with ⟨⟨l,h⟩,atoms⟩; rfl

noncomputable def total {d : Nat} (legal : Marks d → Marks d → Prop) (q : Fin d → Nat) :=
  Nat.card (Wide legal q)

theorem partition {d : Nat} (legal : Marks d → Marks d → Prop) (q : Fin d → Nat)
    [Fintype (Accept legal)] :
    total legal q = ∑ m : Accept legal, 2^(∑ i : Fin d, if m.val i then q i else 0) := by
  classical
  letI (i : Fin d) (v : Bool) : Fintype (Fiber (expand (q i)) v v) := Fintype.ofFinite _
  unfold total
  rw [Nat.card_congr (trim legal q),Nat.card_eq_fintype_card,Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro m _
  rw [Fintype.card_pi,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  change Fintype.card (Fiber (expand (q i)) (m.val i) (m.val i)) = _
  rw [← Nat.card_eq_fintype_card,count_expand]
  cases h : m.val i <;> simp [diagonal]

def atEnds {n d : Nat} (u v : Fin d → Fin n) (l r : Marks d) : Prop :=
    ∀ j : Fin n, (∑ i : Fin d, (if u i=j then (l i).toNat else 0) +
                                  (if v i=j then (r i).toNat else 0))=1

theorem physicalPartition {n d : Nat} (u v : Fin d → Fin n) (q : Fin d→Nat)
    [Fintype (Accept (atEnds u v))] :
    total (atEnds u v) q = ∑ m : Accept (atEnds u v),
        2^(∑ i : Fin d, if m.val i then q i else 0) :=
  partition _ _
end PEqualNP.Outside.L_meta_33669.Graft


namespace PEqualNP.Outside.L_meta_33669.Amplify
open Finset
variable {α : Type*}

def mass (A : Finset α) (score : α → Nat) (width : Nat) : Nat :=
  A.sum (fun x => 2^(width * score x))

theorem sandwich (A : Finset α) (score : α → Nat) {x : α} (hx : x∈A)
    (best : ∀ y∈A, score y ≤ score x) (d : Nat) (many : A.card ≤ 2^d) (width : Nat) :
    2^(width*score x) ≤ mass A score width ∧ mass A score width ≤ 2^(width*score x+d) := by
  constructor
  · exact Finset.single_le_sum (f:=fun t => 2^(width*score t)) (fun _ _ => Nat.zero_le _) hx
  · calc
      mass A score width ≤ ∑ _y ∈ A, 2^(width*score x) := by
        apply Finset.sum_le_sum
        intro y hy
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (best y hy))
      _ = A.card * 2^(width*score x) := by simp
      _ ≤ 2^d * 2^(width*score x) := Nat.mul_le_mul_right _ many
      _ = 2^(width*score x+d) := by rw [pow_add,Nat.mul_comm]

theorem decode (A : Finset α) (score : α → Nat) {x : α} (hx : x∈A)
    (best : ∀ y∈A, score y ≤ score x) (d ε width approx : Nat)
    (many : A.card ≤ 2^d) (gap : d+2*ε < width)
    (below : mass A score width ≤ 2^ε * approx) (above : approx ≤ 2^ε * mass A score width) :
    (2^ε * approx).log2 / width = score x := by
  obtain ⟨lo,hi⟩ := sandwich A score hx best d many width
  have low := lo.trans below
  have high : 2^ε * approx < 2^(width*(score x+1)) := by
    calc
      2^ε * approx ≤ 2^ε * (2^ε * 2^(width * score x + d)) :=
        Nat.mul_le_mul_left _ (above.trans (Nat.mul_le_mul_left _ hi))
      _ = 2^(ε+(ε+(width * score x+d))) := by simp only [pow_add]
      _ < 2^(width*(score x+1)) := by
        apply Nat.pow_lt_pow_right (by decide)
        rw [Nat.mul_add,Nat.mul_one]
        omega
  have nz : 2^ε * approx ≠ 0 := by
    have pos : 0 < 2^(width*score x) := by positivity
    omega
  have l := (Nat.le_log2 nz).mpr low
  have h := (Nat.log2_lt nz).mpr high
  have w : 0<width := by omega
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul w).mpr
    simpa only [Nat.mul_comm width (score x + 1)] using h
  · apply (Nat.le_div_iff_mul_le w).mpr
    rwa [Nat.mul_comm]

theorem noMass (A : Finset α) (score : α→Nat) (width ε approx : Nat)
    (below : mass A score width ≤ 2^ε * approx) (above : approx ≤ 2^ε * mass A score width) :
    approx=0 ↔ A=∅ := by
  constructor
  · intro ha
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have pos : 0 < 2^(width*score y) := by positivity
    have le : 2^(width*score y) ≤ mass A score width :=
      Finset.single_le_sum (f:=fun t => 2^(width*score t)) (fun _ _ => Nat.zero_le _) hy
    simp [ha] at below
    omega
  · rintro rfl
    simpa [mass] using above
end PEqualNP.Outside.L_meta_33669.Amplify

namespace PEqualNP.Outside.L_meta_33669.Graft
open Finset PEqualNP.Outside.L_meta_33669.Amplify

def slotCost {d : Nat} (w : Fin d→Nat) (x : Marks d) :=
  ∑ i : Fin d, if x i then w i else 0

theorem exactCountMass {d : Nat} (legal : Marks d→Marks d→Prop) (w : Fin d→Nat)
    (width : Nat) [Fintype (Accept legal)] :
    total legal (fun i => width*w i) =
      mass (univ : Finset (Accept legal)) (fun x => slotCost w x.val) width := by
  classical
  rw [partition]
  unfold mass
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  unfold slotCost
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases b : x.val i <;> simp

theorem marks_bound {d : Nat} (legal : Marks d→Marks d→Prop) [Fintype (Accept legal)] :
    Fintype.card (Accept legal) ≤ 2^d := by
  classical
  have le := Fintype.card_le_of_injective (Subtype.val : Accept legal → Marks d) Subtype.val_injective
  simpa [Marks,Fintype.card_fun] using le

theorem decodePhysical {n d : Nat} (u v : Fin d → Fin n) (w : Fin d→Nat)
    (sample : Nat) [Fintype (Accept (atEnds u v))]
    (under : total (atEnds u v) (fun i => (d+3)*w i) ≤ 2*sample)
    (over : sample ≤ 2*total (atEnds u v) (fun i => (d+3)*w i))
    (opt : Accept (atEnds u v)) (best : ∀ y : Accept (atEnds u v), slotCost w y.val ≤ slotCost w opt.val) :
    (2*sample).log2 / (d+3) = slotCost w opt.val := by
  classical
  rw [exactCountMass] at under over
  apply decode univ (fun x : Accept (atEnds u v) => slotCost w x.val) (mem_univ opt)
    (fun y _ => best y) d 1 (d+3) sample
  · simpa using marks_bound (atEnds u v)
  · omega
  · simpa using under
  · simpa using over

end PEqualNP.Outside.L_meta_33669.Graft
