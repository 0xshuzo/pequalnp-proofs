import PEqualNP.Defs

namespace PEqualNP.Outside.Golay707
open Finset

def gen (i : Nat) : Nat := (2787 * 2^i) + 8388608

def enc : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,w => enc k w ^^^ (if w.testBit k then gen k else 0)

theorem enc_add (k a b : Nat) : enc k (a ^^^ b) = enc k a ^^^ enc k b := by
  induction k with
  | zero => simp [enc]
  | succ k ih =>
    simp only [enc,ih,Nat.testBit_xor]
    cases ha : a.testBit k <;> cases hb : b.testBit k <;>
      simp [Nat.xor_assoc,Nat.xor_left_comm,Nat.xor_comm]

def bits (u : Nat) : Finset (Fin 26) := univ.filter (fun i=>u.testBit i.val)
def center (a : Nat) : Finset (Fin 26) := bits (enc 12 a ^^^ 16777216)
def good (a : Nat) := (center a).card=13
instance (a : Nat) : Decidable (good a) := inferInstanceAs (Decidable ((center a).card=13))

theorem dx (a b : Nat) : bits (enc 12 (a ^^^ b)) =
    (center a \ center b) ∪ (center b \ center a) := by
  ext i
  simp only [bits,center,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_sdiff,enc_add,Nat.testBit_xor]
  cases (enc 12 a).testBit i.val <;> cases (enc 12 b).testBit i.val <;>
    cases Nat.testBit 16777216 i.val <;> decide

theorem xor_ne {a b : Nat} (h : a≠b) : a ^^^ b ≠ 0 := by
  intro eq
  have t := congrArg (fun x=>a ^^^ x) eq
  simp only [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_zero] at t
  exact h t.symm

def domain : Finset Nat := (range 4096).filter good

theorem bank (wt : ∀ j : Fin 4096, j.val≠0 → 8≤(bits (enc 12 j.val)).card)
    (count : domain.card = 2576) :
    ∃ T : Finset (Finset (Fin 26)), T.card=2576 ∧ (∀ C∈T,C.card=13) ∧
      ∀ C∈T,∀ D∈T,C≠D → 4≤(C \ D).card := by
  classical
  have sep {a b : Nat} (ha : a∈domain) (hb : b∈domain) (ne : a≠b) :
      4≤(center a \ center b).card := by
    have am := mem_filter.mp ha
    have bm := mem_filter.mp hb
    have al : a<2^12 := mem_range.mp am.1
    have bl : b<2^12 := mem_range.mp bm.1
    have k : a ^^^ b<4096 := Nat.xor_lt_two_pow al bl
    have lower := wt ⟨a ^^^ b,k⟩ (xor_ne ne)
    change 8≤(bits (enc 12 (a ^^^ b))).card at lower
    rw [dx,card_union_of_disjoint (by
      apply Finset.disjoint_left.mpr
      intro i h h'
      exact (mem_sdiff.mp h).2 (mem_sdiff.mp h').1)] at lower
    have h1 := card_sdiff_add_card_eq_card (inter_subset_left : center a ∩ center b ⊆ center a)
    have h2 := card_sdiff_add_card_eq_card (inter_subset_right : center a ∩ center b ⊆ center b)
    have za : center a \ (center a ∩ center b) = center a \ center b := by ext i; simp; tauto
    have zb : center b \ (center a ∩ center b) = center b \ center a := by ext i; simp; tauto
    rw [za] at h1
    rw [zb] at h2
    have ac : (center a).card=13 := am.2
    have bc : (center b).card=13 := bm.2
    omega
  refine ⟨domain.image center,?_,?_,?_⟩
  · suffices inj : Set.InjOn center (domain : Set Nat) by rw [card_image_of_injOn inj,count]
    intro a ha b hb eq
    by_contra ne
    have z := sep ha hb ne
    rw [eq,sdiff_self,card_empty] at z
    omega
  · intro C hC
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hC
    exact (mem_filter.mp ha).2
  · intro C hC D hD hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hC
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hD
    exact sep ha hb (fun eq=>hne (congrArg center eq))

end PEqualNP.Outside.Golay707
