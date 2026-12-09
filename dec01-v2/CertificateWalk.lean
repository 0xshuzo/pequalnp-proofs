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

namespace MatchingRectangleFloor.PositiveThreshold.Tree
open Finset
variable {i : Type} [DecidableEq i]

def bits (X : Finset i) : i → Bool := fun j => decide (j∈X)

theorem grow {X Y : Finset i} (sub : X⊆Y) (F : Tree i) (hx : F.val (bits X)=true) :
    F.val (bits Y)=true := by
  induction F with
  | var j => exact decide_eq_true (sub (of_decide_eq_true hx))
  | lit b => exact hx
  | and a b ha hb =>
    obtain ⟨ta,tb⟩ := Bool.and_eq_true_iff.mp hx
    exact Bool.and_eq_true_iff.mpr ⟨ha ta,hb tb⟩
  | or a b ha hb =>
    cases va : a.val (bits X) with
    | true => simp [val,ha va]
    | false =>
      have tb : b.val (bits X)=true := by simpa [val,va] using hx
      simp [val,hb tb]

/-- Largest size allowed by the syntactic union of two positive certificates. -/
def price : Tree i → ℕ
  | .lit _ => 0
  | .var _ => 1
  | .and a b => price a + price b
  | .or a b => max (price a) (price b)

theorem small_true (F : Tree i) (X : Finset i) (yes : F.val (bits X)=true) :
    ∃ S : Finset i, S⊆X ∧ S.card≤F.price ∧ F.val (bits S)=true := by
  induction F with
  | var v =>
    have hv : v∈X := of_decide_eq_true yes
    exact ⟨{v},by simpa using hv,by simp [price],by simp [val,bits]⟩
  | lit b => exact ⟨∅,empty_subset _,by simp [price],yes⟩
  | and a b ha hb =>
    obtain ⟨ta,tb⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨U,ux,up,ut⟩ := ha ta
    obtain ⟨V,vx,vp,vt⟩ := hb tb
    refine ⟨U∪V,union_subset ux vx,?_,?_⟩
    · exact (card_union_le U V).trans (Nat.add_le_add up vp)
    · exact Bool.and_eq_true_iff.mpr ⟨grow (subset_union_left ..) a ut,grow (subset_union_right ..) b vt⟩
  | or a b ha hb =>
    cases va : a.val (bits X) with
    | true =>
      obtain ⟨S,sub,sz,t⟩ := ha va
      exact ⟨S,sub,sz.trans (le_max_left ..),by simp [val,t]⟩
    | false =>
      have tb : b.val (bits X)=true := by simpa [val,va] using yes
      obtain ⟨S,sub,sz,t⟩ := hb tb
      exact ⟨S,sub,sz.trans (le_max_right ..),by simp [val,t]⟩

private theorem pad {S Y : Finset i} {k : ℕ} (sub : S⊆Y) (small : S.card≤k) (room : k≤Y.card) :
    ∃ Z : Finset i, S⊆Z ∧ Z⊆Y ∧ Z.card=k := by
  have cap : k-S.card≤(Y\S).card := by rw [card_sdiff_of_subset sub];omega
  obtain ⟨T,ts,tc⟩ := exists_subset_card_eq cap
  have ty : T⊆Y := fun _ h => (mem_sdiff.mp (ts h)).1
  have dis : Disjoint S T := disjoint_left.mpr (fun _ hs ht => (mem_sdiff.mp (ts ht)).2 hs)
  exact ⟨S∪T,subset_union_left ..,union_subset sub ty,by rw [card_union_of_disjoint dis,tc];omega⟩

/-- If all positive certificates of this tree can be reduced to the lower layer,
one padded walk finds a lost coordinate across the entire monotone band. -/
theorem band_walk {k d : ℕ} (F : Tree i) (shallow : F.depth≤d)
    (f : Finset i→Bool) (onLevel : ∀ Z : Finset i, Z.card=k → F.val (bits Z)=f Z)
    (X Y : Finset i) (lower : X.card=k) (above : k≤Y.card)
    (yes : f X=true) (no : f Y=false)
    (mono : ∀ Z : Finset i, Z⊆Y → Z.card=k → f Z=true → f Y=true)
    (small : ∀ V : Finset i, F.val (bits V)=true →
      ∃ S : Finset i,S⊆V ∧ S.card≤k ∧ F.val (bits S)=true) :
    ∃ j,read d F (tape d F (bits X) (bits Y))=some j ∧ j∈X ∧ j∉Y := by
  have tx : F.val (bits X)=true := (onLevel X lower).trans yes
  have fy : F.val (bits Y)=false := by
    cases t : F.val (bits Y) with
    | false => rfl
    | true =>
      obtain ⟨S,sy,sc,ty⟩ := small Y t
      obtain ⟨Z,sz,zy,zc⟩ := pad sy sc above
      have pos : f Z=true := (onLevel Z zc).symm.trans (grow sz F ty)
      have bad := mono Z zy zc pos
      rw [no] at bad
      contradiction
  obtain ⟨j,r,hx,hy⟩ := tape_answer d F _ _ shallow tx fy
  exact ⟨j,r,of_decide_eq_true hx,by simpa [bits] using hy⟩

theorem band_walk_of_price {k d : ℕ} (F : Tree i) (shallow : F.depth≤d) (cap : F.price≤k)
    (f : Finset i→Bool) (onLevel : ∀ Z : Finset i, Z.card=k → F.val (bits Z)=f Z)
    (X Y : Finset i) (lower : X.card=k) (above : k≤Y.card)
    (yes : f X=true) (no : f Y=false)
    (mono : ∀ Z : Finset i, Z⊆Y → Z.card=k → f Z=true → f Y=true) :
    ∃ j,read d F (tape d F (bits X) (bits Y))=some j ∧ j∈X ∧ j∉Y := by
  apply band_walk F shallow f onLevel X Y lower above yes no mono
  intro V good
  obtain ⟨S,sub,sz,ok⟩ := F.small_true V good
  exact ⟨S,sub,sz.trans cap,ok⟩

end MatchingRectangleFloor.PositiveThreshold.Tree
