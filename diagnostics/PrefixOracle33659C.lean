import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33659

def selectKey (count : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n+1, lo, r =>
    let m := lo + 2^n
    let a := count lo m
    if r < a then selectKey count n lo r else selectKey count n m (r-a)

def interval (A : Finset Nat) (lo hi : Nat) := A.filter fun v => lo ≤ v ∧ v<hi

theorem split_interval (A : Finset Nat) {lo m hi : Nat} (lm : lo ≤ m) (mh : m ≤ hi) :
    (interval A lo m).card + (interval A m hi).card = (interval A lo hi).card := by
  classical
  have dis : Disjoint (interval A lo m) (interval A m hi) := by
    apply Finset.disjoint_left.mpr
    intro v left right
    exact Nat.not_lt_of_ge (Finset.mem_filter.mp right).2.1 (Finset.mem_filter.mp left).2.2
  rw [← Finset.card_union_of_disjoint dis]
  congr 1
  ext v
  simp only [interval,Finset.mem_union,Finset.mem_filter]
  constructor
  · rintro (⟨hv,h1,h2⟩|⟨hv,h1,h2⟩) <;> exact ⟨hv,by omega,by omega⟩
  · rintro ⟨hv,h1,h2⟩
    by_cases p : v < m
    · exact Or.inl ⟨hv,h1,p⟩
    · exact Or.inr ⟨hv,by omega,h2⟩

theorem exact_prefix_selection (A : Finset Nat) (oracle : Nat → Nat → Nat)
    (price : ∀ lo hi, oracle lo hi = (interval A lo hi).card) (n lo r : Nat)
    (hr : r < (interval A lo (lo+2^n)).card) :
    let v := selectKey oracle n lo r
    v ∈ interval A lo (lo+2^n) ∧ (interval A lo v).card = r := by
  classical
  induction n generalizing lo r with
  | zero =>
    have ex := Finset.card_pos.mp (Nat.zero_lt_of_lt hr)
    obtain ⟨v,hv⟩ := ex
    obtain ⟨mem,lower,upper⟩ := Finset.mem_filter.mp hv
    have eq : v=lo := by simp only [pow_zero] at upper; omega
    subst v
    have single : interval A lo (lo+2^0) = {lo} := by
      ext v
      simp only [interval,Finset.mem_filter,Finset.mem_singleton,pow_zero]
      constructor
      · rintro ⟨_,h1,h2⟩; omega
      · rintro rfl; exact ⟨mem,by omega,by omega⟩
    have zero : r=0 := by rw [single,Finset.card_singleton] at hr; omega
    have empty : interval A lo lo = ∅ := by
      ext v; simp [interval]
    exact ⟨hv,by simpa [selectKey,empty] using zero.symm⟩
  | succ n ih =>
    let mid := lo + 2^n
    have endEq : lo + 2^(n+1) = mid + 2^n := by dsimp [mid]; rw [pow_succ]; omega
    have lm : lo ≤ mid := Nat.le_add_right _ _
    have me : mid ≤ lo+2^(n+1) := by rw [endEq]; exact Nat.le_add_right _ _
    have partition := split_interval A lm me
    by_cases h : r < oracle lo mid
    · have left := ih lo r (by simpa only [mid,price] using h)
      let v := selectKey oracle n lo r
      have mem : v∈interval A lo mid := left.1
      obtain ⟨av,m1,m2⟩ := Finset.mem_filter.mp mem
      have big : v∈interval A lo (lo+2^(n+1)) := Finset.mem_filter.mpr ⟨av,m1,lt_of_lt_of_le m2 me⟩
      change (selectKey oracle (n+1) lo r ∈ _) ∧ _
      simpa only [selectKey, h, if_true, mid] using (show v∈interval A lo (lo+2^(n+1)) ∧ (interval A lo v).card=r from ⟨big,left.2⟩)
    · have rightBound : r - oracle lo mid < (interval A mid (mid+2^n)).card := by
        rw [← endEq]
        rw [price] at h ⊢
        omega
      have right := ih mid (r-oracle lo mid) rightBound
      let v := selectKey oracle n mid (r-oracle lo mid)
      have mem : v ∈ interval A mid (mid+2^n) := right.1
      obtain ⟨av,m1,m2⟩ := Finset.mem_filter.mp mem
      have big : v∈interval A lo (lo+2^(n+1)) := Finset.mem_filter.mpr ⟨av,lm.trans m1,endEq.symm ▸ m2⟩
      have add := split_interval A lm m1
      have rr : (interval A mid v).card = r - oracle lo mid := right.2
      have goal : (interval A lo v).card = r := by rw [price] at rr h; omega
      change (selectKey oracle (n+1) lo r ∈ _) ∧ _
      simpa only [selectKey,h,if_false,mid] using (show v∈interval A lo (lo+2^(n+1)) ∧ (interval A lo v).card=r from ⟨big,goal⟩)

end PEqualNP.Outside.L_meta_33659
