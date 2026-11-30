import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33669.Scalar

def val : List Bool → Nat
 | [] => 0
 | b :: xs => b.toNat + 2 * val xs

def maskBits {d : ℕ} (S : Finset (Fin d)) : List Bool :=
 (List.finRange d).map (fun i => decide (i ∈ S))
def maskIndex {d : ℕ} (S : Finset (Fin d)) : ℕ := val (maskBits S)
lemma maskBits_length {d : ℕ} (S : Finset (Fin d)) : (maskBits S).length = d := by simp [maskBits]
lemma valBound (xs : List Bool) : val xs < 2 ^ xs.length := by
 induction xs with
 | nil => decide
 | cons x xs ih =>
   cases x <;> simp only [val, Bool.toNat_true, Bool.toNat_false, List.length_cons, pow_succ] <;> omega
lemma maskIndex_lt {d : ℕ} (S : Finset (Fin d)) : maskIndex S < 2^d := by
 simpa only [maskIndex, maskBits_length] using valBound (maskBits S)
lemma val_cons_bit (b : Bool) (xs : List Bool) : val (b :: xs) = Nat.bit b (val xs) := by
 cases b <;> simp [val, Nat.bit] <;> omega
lemma val_length_inj {a b : List Bool} (h : a.length = b.length) (hv : val a = val b) : a = b := by
 induction a generalizing b with
 | nil => simpa using h.symm
 | cons x a ih =>
  cases b with
  | nil => simp at h
  | cons y b =>
   have he : x = y := by
    have hm := congrArg (· % 2) hv
    change (x.toNat + 2 * val a) % 2 = (y.toNat + 2 * val b) % 2 at hm
    cases x <;> cases y <;> simp at hm ⊢ <;> omega
   subst y
   have hh : val a = val b := by simp only [val] at hv; omega
   exact congrArg (x :: ·) (ih (by simpa using h) hh)
lemma val_bitAt (xs : List Bool) (i : ℕ) : (val xs).testBit i = xs.getD i false := by
 induction xs generalizing i with
 | nil => simp [val]
 | cons b xs ih =>
  cases i with
  | zero => simp [val_cons_bit, Nat.testBit_bit_zero]
  | succ i => simpa [val_cons_bit, Nat.testBit_bit_succ] using ih i
lemma maskIndex_bit {d : ℕ} (S : Finset (Fin d)) (j : Fin d) :
  (maskIndex S).testBit j.val = decide (j ∈ S) := by
 rw [maskIndex, val_bitAt, maskBits, List.getD_eq_getElem _ _ (by simpa using j.isLt)]
 simp
lemma val_ofFn {d : ℕ} (f : Fin d → Bool) :
  val (List.ofFn f) = ∑ i : Fin d, if f i then 2^i.val else 0 := by
 induction d with
 | zero => simp [val]
 | succ d ih =>
  rw [List.ofFn_succ, val, ih, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, pow_succ, Finset.mul_sum]
  cases h0 : f 0 <;> simp [h0, mul_comm 2]
lemma maskIndex_eq_sum {d : ℕ} (S : Finset (Fin d)) : maskIndex S = ∑ i ∈ S, 2^i.val := by
 rw [maskIndex, maskBits, List.finRange, List.map_ofFn, val_ofFn]
 simp [Finset.sum_filter]

def key {d : Nat} (F : Finset (Fin d)) (z : Nat) : Nat :=
  maskIndex F + 2^d*z

def edgeKey {d : Nat} (w : Fin d → Nat) (e : Fin d) : Nat :=
  2^e.val + 2^d*w e

theorem additive {d : Nat} (w : Fin d → Nat) (F : Finset (Fin d)) :
    F.sum (edgeKey w) = key F (F.sum w) := by
  change F.sum (fun e => 2^e.val + 2^d * w e) = _
  rw [Finset.sum_add_distrib,key,maskIndex_eq_sum,Finset.mul_sum]

theorem high {d : Nat} (F : Finset (Fin d)) (z : Nat) :
    key F z / 2^d = z := by
  unfold key
  rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (maskIndex_lt F),zero_add]

theorem low {d : Nat} (F : Finset (Fin d)) (z : Nat) :
    key F z % 2^d = maskIndex F := by
  unfold key
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (maskIndex_lt F)]

theorem decode {d : Nat} (v : Nat) (legal : Finset (Fin d) → Prop)
    (score : Finset (Fin d) → Nat)
    (attained : ∃ F, legal F ∧ key F (score F) = v)
    (best : ∀ F, legal F → key F (score F) ≤ v) :
    let selected := Finset.univ.filter (fun i : Fin d => (v % 2^d).testBit i.val)
    legal selected ∧ score selected = v / 2^d ∧
      ∀ F, legal F → score F ≤ score selected := by
  obtain ⟨W,hw,rfl⟩ := attained
  have recovers : Finset.univ.filter (fun i : Fin d =>
      (key W (score W) % 2^d).testBit i.val) = W := by
    ext i
    simp [low,maskIndex_bit]
  dsimp only
  rw [recovers,high]
  refine ⟨hw,rfl,?_⟩
  intro F hf
  have h : key F (score F) / 2^d ≤ key W (score W) / 2^d :=
    Nat.div_le_div_right (best F hf)
  simpa only [high] using h

theorem width {d : Nat} (W : Finset (Fin d)) (score bound : Nat)
    (hs : score < 2^bound) : key W score < 2^(d+bound) := by
  rw [pow_add]
  unfold key
  have h := Nat.mul_le_mul_left (2^d) (show score+1 ≤ 2^bound by omega)
  rw [Nat.mul_add,Nat.mul_one] at h
  have hsmall := maskIndex_lt W
  omega

end PEqualNP.Outside.L_meta_33669.Scalar
