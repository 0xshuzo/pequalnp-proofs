import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_121.Tree39
def smear (s a : Nat) : Nat := a ^^^ (a >>> s)

def parity (a q : Nat) : Bool :=
  (smear 1 (smear 2 (smear 4 (smear 8 (a &&& q))))).testBit 0

theorem smear_xor (s a b : Nat) :
    smear s (a ^^^ b) = smear s a ^^^ smear s b := by
  simp only [smear, Nat.shiftRight_xor_distrib]
  ac_rfl

theorem parity_left (a b q : Nat) :
    parity (a ^^^ b) q = (parity a q ^^ parity b q) := by
  simp only [parity, Nat.and_xor_distrib_right, smear_xor, Nat.testBit_xor]

theorem parity_right (a b q : Nat) :
    parity q (a ^^^ b) = (parity q a ^^ parity q b) := by
  simp only [parity, Nat.and_xor_distrib_left, smear_xor, Nat.testBit_xor]

open PEqualNP.ProofComplexity
abbrev V := Fin 4 × Fin 3

def idx (v : V) : Nat := 3 * v.1.val + v.2.val
def assignment (a : Nat) (v : V) : Bool := a.testBit (idx v)
def formMask (S : Finset V) : Nat := S.fold (· ^^^ ·) 0 (fun v => 2 ^ idx v)

theorem idx_lt (v : V) : idx v < 12 := by
  have h₁ := v.1.isLt
  have h₂ := v.2.isLt
  unfold idx
  omega

theorem idx_inj : Function.Injective idx := by
  intro v w h
  have hv := v.2.isLt
  have hw := w.2.isLt
  unfold idx at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem mask_insert (S : Finset V) {v : V} (h : v ∉ S) :
    formMask (insert v S) = 2 ^ idx v ^^^ formMask S := by
  simp [formMask, Finset.fold_insert h]

theorem mask_lt (S : Finset V) : formMask S < 4096 := by
  change formMask S < 2 ^ 12
  induction S using Finset.induction_on with
  | empty => simp [formMask]
  | @insert v S h ih =>
    rw [mask_insert S h]
    exact Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide : 1 < 2) (idx_lt v)) ih

theorem bit_mask (S : Finset V) (v : V) :
    (formMask S).testBit (idx v) = decide (v ∈ S) := by
  induction S using Finset.induction_on with
  | empty => simp [formMask]
  | @insert w S h ih =>
    rw [mask_insert S h, Nat.testBit_xor, Nat.testBit_two_pow, ih]
    by_cases hw : v = w
    · subst w
      simp [h]
    · have hidx : idx w ≠ idx v := fun e => hw (idx_inj e.symm)
      simp [hidx, hw]


inductive Leaf where
  | row (i : Fin 4)
  | collision (i j : Fin 4) (h : Fin 3) (different : i≠j)

def Leaf.clause : Leaf → Clause V
  | .row i => Finset.univ.image (fun j : Fin 3 => ((i,j),true))
  | .collision i j h _ => {((i,h),false),((j,h),false)}

theorem Leaf.input (l : Leaf) : l.clause∈PHP 4 3 := by
  cases l with
  | row i => exact Or.inl ⟨i,rfl⟩
  | collision i j h ne => exact Or.inr ⟨i,j,h,ne,rfl⟩

def Leaf.bad (a : Nat) : Leaf → Bool
  | .row i => !(a.testBit (3*i.val) || a.testBit (3*i.val+1) || a.testBit (3*i.val+2))
  | .collision i j h _ => a.testBit (3*i.val+h.val) && a.testBit (3*j.val+h.val)

theorem Leaf.fails (a : Nat) (l : Leaf) (p : l.bad a=true) :
    ¬ClauseSat (assignment a) l.clause := by
  intro ⟨x,hx,sat⟩
  cases l with
  | row i =>
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    fin_cases j <;> simp_all [Leaf.bad,assignment,idx]
  | collision i j h ne =>
    simp only [Leaf.clause,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp_all [Leaf.bad,assignment,idx]

inductive Tree where
  | leaf (l : Leaf)
  | query (f : Nat) (lo hi : Tree)

def Tree.pick (a : Nat) : Tree → Leaf
  | .leaf l => l
  | .query f lo hi => if parity a f then hi.pick a else lo.pick a

def Tree.leaves : Tree → Nat
  | .leaf _ => 1
  | .query _ lo hi => lo.leaves+hi.leaves

def cert : Tree := (.query 1105 (.query 2080 (.query 32 (.query 1024 (.query 512 (.leaf (.row 3)) (.query 16 (.query 8 (.leaf (.row 1)) (.leaf (.collision 1 3 0 (by decide)))) (.query 1 (.leaf (.collision 2 3 0 (by decide))) (.leaf (.collision 0 3 0 (by decide)))))) (.query 16 (.query 8 (.leaf (.row 1)) (.query 1 (.leaf (.collision 1 2 0 (by decide))) (.leaf (.collision 0 1 0 (by decide))))) (.leaf (.collision 1 3 1 (by decide))))) (.leaf (.collision 1 3 2 (by decide)))) (.query 256 (.query 1 (.query 2 (.query 4 (.leaf (.row 0)) (.query 32 (.leaf (.collision 0 3 2 (by decide))) (.leaf (.collision 0 1 2 (by decide))))) (.query 64 (.query 128 (.leaf (.row 2)) (.leaf (.collision 0 2 1 (by decide)))) (.query 16 (.leaf (.collision 0 3 1 (by decide))) (.leaf (.collision 0 1 1 (by decide)))))) (.query 64 (.query 128 (.leaf (.row 2)) (.query 16 (.leaf (.collision 2 3 1 (by decide))) (.leaf (.collision 1 2 1 (by decide))))) (.leaf (.collision 0 2 0 (by decide))))) (.query 32 (.leaf (.collision 2 3 2 (by decide))) (.leaf (.collision 1 2 2 (by decide)))))) (.query 65 (.query 128 (.query 2 (.query 1 (.query 256 (.leaf (.row 2)) (.query 4 (.leaf (.row 0)) (.leaf (.collision 0 2 2 (by decide))))) (.leaf (.collision 0 2 0 (by decide)))) (.query 16 (.leaf (.collision 0 3 1 (by decide))) (.leaf (.collision 0 1 1 (by decide))))) (.query 16 (.leaf (.collision 2 3 1 (by decide))) (.leaf (.collision 1 2 1 (by decide))))) (.query 512 (.query 8 (.query 16 (.query 2048 (.leaf (.row 3)) (.query 32 (.leaf (.row 1)) (.leaf (.collision 1 3 2 (by decide))))) (.leaf (.collision 1 3 1 (by decide)))) (.query 1 (.leaf (.collision 1 2 0 (by decide))) (.leaf (.collision 0 1 0 (by decide))))) (.query 1 (.leaf (.collision 2 3 0 (by decide))) (.leaf (.collision 0 3 0 (by decide)))))))

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem checked : ∀ hi lo : Fin 64,
    ((cert.pick (64*hi.val+lo.val)).bad (64*hi.val+lo.val)) = true := by decide +kernel

theorem certificate : cert.leaves=39 ∧ ∀ x : V → Bool,
    ∃ a : Fin 4096, assignment a.val=x ∧ (cert.pick a.val).clause∈PHP 4 3 ∧
      ¬ClauseSat x (cert.pick a.val).clause := by
  refine ⟨by decide,?_⟩
  intro x
  let S := Finset.univ.filter (fun v : V => x v=true)
  let a := formMask S
  have bound : a<4096 := mask_lt _
  have hx : assignment a=x := by
    funext v
    change (formMask S).testBit (idx v)=x v
    rw [bit_mask]
    cases hv : x v <;> simp [S,hv]
  have low : a%64<64 := Nat.mod_lt _ (by decide)
  have high : a/64<64 := by omega
  have bb := checked ⟨a/64,high⟩ ⟨a%64,low⟩
  change (cert.pick (64*(a/64)+a%64)).bad (64*(a/64)+a%64)=true at bb
  have decomp : 64*(a/64)+a%64=a := by omega
  rw [decomp] at bb
  exact ⟨⟨a,bound⟩,hx,(cert.pick a).input,hx ▸ (cert.pick a).fails a bb⟩

end PEqualNP.Outside.L_pcx_121.Tree39
