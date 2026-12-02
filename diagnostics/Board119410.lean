import Mathlib
import PEqualNP.Defs

open Finset
open scoped BigOperators
namespace PEqualNP.Outside.L_meta_119410

def tri (n : ℕ) := n*(n-1)/2

theorem triStep (n : ℕ) : tri (n+1) = tri n+n := by
  cases n with
  | zero => decide
  | succ a =>
    change (a+2)*(a+1)/2 = (a+1)*a/2+(a+1)
    have h : (a+2)*(a+1) = (a+1)*a+2*(a+1) := by ring
    rw [h]
    omega

theorem triMono : Monotone tri := by
  intro i j h
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [triStep]; omega

theorem rowBefore {a b d : ℕ} (h : a < b) (hd : b < d) :
    tri b+a < tri d := by
  have hh := triMono (show b+1 ≤ d by omega)
  rw [triStep] at hh
  omega

theorem decodeRow {a b c d : ℕ} (ab : a < b) (cd : c < d)
    (e : tri b+a = tri d+c) : a=c ∧ b=d := by
  have bd : b=d := by
    rcases lt_trichotomy b d with h | h | h
    · have := rowBefore ab h
      omega
    · exact h
    · have := rowBefore cd h
      omega
  subst d
  exact ⟨by omega,rfl⟩

def addr (a b : ℕ) := tri (max a b) + min a b

theorem addrBound {v a b : ℕ} (av : a<v) (bv : b<v) (hne : a≠b) : addr a b < tri v := by
  rcases lt_or_gt_of_ne hne with h | h
  · simpa [addr, max_eq_right h.le,min_eq_left h.le] using rowBefore h bv
  · simpa [addr, max_eq_left h.le,min_eq_right h.le] using rowBefore h av

def edge {v : ℕ} (x : Fin (tri v) → Bool) (a b : Fin v) :=
  if a=b then false else (List.ofFn x).getD (addr a.val b.val) false

def nbr {v : ℕ} (x : Fin (tri v) → Bool) (a : Fin v) :=
  univ.filter (fun b => edge x a b = true)

theorem memNbr {v : ℕ} (x : Fin (tri v) → Bool) (a b : Fin v) :
    b ∈ nbr x a ↔ edge x a b = true := by simp [nbr]

theorem edgeSym {v : ℕ} (x : Fin (tri v) → Bool) (a b : Fin v) : edge x a b = edge x b a := by
  simp only [edge,addr,max_comm b.val a.val,min_comm b.val a.val,eq_comm b a]

theorem noLoop {v : ℕ} (x : Fin (tri v) → Bool) (a : Fin v) : a ∉ nbr x a := by simp [nbr,edge]

theorem getInput {n : ℕ} (x : Fin n → Bool) (i : ℕ) (hi : i<n) :
    (List.ofFn x).getD i false = x ⟨i,hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

theorem nbNe {v : ℕ} {x : Fin (tri v) → Bool} {a b : Fin v} (h : b ∈ nbr x a) : a.val ≠ b.val :=
  fun eq => by
    have he : a=b := Fin.ext eq
    subst b
    exact noLoop x a h

theorem countPhysical {n : ℕ} (f : Fin n → Bool) :
    (List.ofFn f).count true = (univ.filter (fun i => f i=true)).card := by
  rw [List.count_eq_countP,List.countP_ofFn]
  simp

theorem handshake {v : ℕ} (x : Fin (tri v) → Bool) :
    ∑ a : Fin v, (nbr x a).card ≤ 2*((List.ofFn x).count true) := by
  classical
  let F := (univ.filter (fun i : Fin (tri v) => x i=true)).image Fin.val
  let E := (univ : Finset (Fin v)).sigma (nbr x)
  let tag (p : Σ _ : Fin v, Fin v) : ℕ × Bool :=
    (addr p.1.val p.2.val,decide (p.1.val<p.2.val))
  have maps : ∀ p ∈ E, tag p ∈ F ×ˢ (univ : Finset Bool) := by
    intro ⟨a,b⟩ hab
    have hn := (Finset.mem_sigma.mp hab).2
    have ne := nbNe hn
    have bound := addrBound a.isLt b.isLt ne
    have bit := (memNbr x a b).mp hn
    have ne' : a≠b := fun eq => ne (congrArg Fin.val eq)
    simp only [edge,if_neg ne',getInput _ _ bound] at bit
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_image.mpr ⟨⟨_,bound⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,bit⟩,rfl⟩,
      Finset.mem_univ _⟩
  have inj : Set.InjOn tag E := by
    intro ⟨a,b⟩ hp ⟨c,d⟩ hq h
    have ab := nbNe (Finset.mem_sigma.mp hp).2
    have cd := nbNe (Finset.mem_sigma.mp hq).2
    have eq : addr a.val b.val = addr c.val d.val := congrArg Prod.fst h
    have dir : decide (a.val < b.val) = decide (c.val < d.val) := congrArg Prod.snd h
    have both : a.val=c.val ∧ b.val=d.val := by
      by_cases up : a.val < b.val
      · have up' : c.val < d.val := by simpa [up] using dir.symm
        exact decodeRow up up' (by simpa [addr,max_eq_right up.le,min_eq_left up.le,
          max_eq_right up'.le,min_eq_left up'.le] using eq)
      · have down : b.val < a.val := by omega
        have lo : ¬ c.val < d.val := by simpa [up] using dir.symm
        have down' : d.val < c.val := by omega
        exact (decodeRow down down' (by simpa [addr,max_eq_left down.le,min_eq_right down.le,
          max_eq_left down'.le,min_eq_right down'.le] using eq)).symm
    obtain ⟨hac,hbd⟩ := both
    cases Fin.ext hac
    cases Fin.ext hbd
    rfl
  have bound := Finset.card_le_card_of_injOn tag maps inj
  change E.card ≤ (F ×ˢ univ).card at bound
  rw [Finset.card_product] at bound
  have ec : E.card = ∑ a : Fin v,(nbr x a).card := Finset.card_sigma _ _
  have fc : F.card ≤ (List.ofFn x).count true := by
    rw [countPhysical]
    exact Finset.card_image_le
  rw [ec] at bound
  simp at bound
  omega

theorem promiseBudget {v k : ℕ} (x : Fin (tri v) → Bool) (hk : 3≤k)
    (band : (List.ofFn x).count true ≤ tri k+k) :
    ∑ a : Fin v,(nbr x a).card ≤ k*(k+1) := by
  apply (handshake x).trans
  have twice : 2*tri k ≤ k*(k-1) := by unfold tri; omega
  have e : (k-1)+1=k := by omega
  have t := congrArg (fun z : ℕ => k*z) e
  change k*((k-1)+1)=k*k at t
  nlinarith
end PEqualNP.Outside.L_meta_119410
