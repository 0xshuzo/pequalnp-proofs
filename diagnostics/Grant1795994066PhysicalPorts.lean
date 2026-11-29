import PEqualNP.Defs

namespace SparsePort
open Finset
abbrev Exit (w t : Nat) := Fin w ⊕ Fin t
def collect {w t : Nat} (f : Fin w → Finset (Fin t)) : List (Exit w t) → Finset (Fin t)
  | [] => ∅
  | e :: es => (e.elim f (fun v => {v})) ∪ collect f es

lemma branch {w t : Nat} (out : Fin w → List (Exit w t)) (f : Fin w → Finset (Fin t))
    (later : ∀ i j, Sum.inl j ∈ out i → i.val < j.val)
    (sem : ∀ i, f i = collect f (out i)) (i : Fin w) (big : 2 ≤ (f i).card) :
    ∃ j, 2 ≤ (out j).length ∧ f i = f j := by
  classical
  induction score : w-i.val using Nat.strong_induction_on generalizing i with
  | ind v ih =>
    by_cases paid : 2 ≤ (out i).length
    · exact ⟨i,paid,rfl⟩
    cases eq : out i with
    | nil =>
      have z := sem i
      rw [eq] at z
      simp [z,collect] at big
    | cons a tail =>
      cases tail with
      | cons b bs => simp [eq] at paid
      | nil =>
        have z := sem i
        rw [eq] at z
        cases a with
        | inr c => simp [z,collect] at big
        | inl j =>
          have e : f i = f j := by simpa [collect] using z
          have lt := later i j (by simp [eq])
          have small : w-j.val < v := by have := j.isLt; omega
          obtain ⟨l,hl,he⟩ := ih (w-j.val) small j (by simpa [← e] using big) rfl
          exact ⟨l,hl,e.trans he⟩

theorem price {w t L s : Nat} (out : Fin w → List (Exit w t)) (f : Fin w → Finset (Fin t))
    (later : ∀ i j, Sum.inl j ∈ out i → i.val < j.val)
    (sem : ∀ i, f i = collect f (out i)) (live : ∀ i, 1 ≤ (out i).length)
    (wireCount : w=L+s) (p : Nat) (edgeCount : ∑i,(out i).length ≤ 2*s+p)
    (raw : Finset (Fin w)) :
    L+((raw.filter (fun i => 2 ≤ (f i).card)).image f).card ≤ s+p := by
  classical
  let paid := (univ : Finset (Fin w)).filter (fun j => 2 ≤ (out j).length)
  have sub : (raw.filter (fun i => 2 ≤ (f i).card)).image f ⊆ paid.image f := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,on,e⟩ := branch out f later sem i (mem_filter.mp hi).2
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,on⟩,e.symm⟩
  have mc := (card_le_card sub).trans Finset.card_image_le
  have localFee (i : Fin w) : 1+(if 2 ≤ (out i).length then 1 else 0) ≤ (out i).length := by
    have _ := live i
    split <;> omega
  have sumFee := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => localFee i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.mul_one] at sumFee
  change w + paid.card ≤ _ at sumFee
  omega

/-- At most t nonempty singleton signatures can occur, even when the two
    banks are jointly encoded in a single mixed OR network. -/
theorem signs {t : Nat} (D : Finset (Finset (Fin t))) :
    D.card ≤ (D.filter (fun s => 2 ≤ s.card)).card + t + 1 := by
  classical
  let rich := D.filter (fun s => 2 ≤ s.card)
  let units := (univ : Finset (Fin t)).image (fun j => ({j} : Finset (Fin t)))
  have sub : D ⊆ insert ∅ (rich ∪ units) := by
    intro s hs
    by_cases big : 2 ≤ s.card
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hs,big⟩))
    by_cases emp : s = ∅
    · exact mem_insert.mpr (Or.inl emp)
    have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr emp)
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show s.card=1 by omega)
    exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,hj.symm⟩))
  have h := card_le_card sub
  have h1 := card_insert_le (∅ : Finset (Fin t)) (rich ∪ units)
  have h2 := card_union_le rich units
  have h3 : units.card ≤ t := by
    simpa [units] using (card_image_le (s:=univ) (f:=fun j : Fin t => ({j} : Finset (Fin t))))
  change D.card ≤ rich.card + t + 1
  omega

theorem dictionary {w t L s p N : Nat}
    (out : Fin w → List (Exit w t)) (f : Fin w → Finset (Fin t))
    (later : ∀ i j, Sum.inl j ∈ out i → i.val < j.val)
    (sem : ∀ i, f i = collect f (out i)) (live : ∀ i, 1 ≤ (out i).length)
    (wc : w=L+s) (ec : ∑ i,(out i).length ≤ 2*s+p)
    (raw : Finset (Fin w)) (names : 2*N ≤ L+2)
    (injectiveBank : N ≤ (raw.image f).card + 1) :
    3*N ≤ s+p+t+4 := by
  classical
  have order : (raw.image f).filter (fun z => 2 ≤ z.card) ⊆ (raw.filter (fun i => 2 ≤ (f i).card)).image f := by
    intro z hz
    obtain ⟨iname,big⟩ := mem_filter.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp iname
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,big⟩,rfl⟩
  have apart := signs (raw.image f)
  have bound := price out f later sem live wc p ec raw
  have sub := card_le_card order
  omega

-- Even an omitted zero signature does not consume a compound profile.
theorem dictionaryBlank {w t L s p N : Nat}
    (out : Fin w → List (Exit w t)) (f : Fin w → Finset (Fin t))
    (later : ∀ i j, Sum.inl j ∈ out i → i.val < j.val)
    (sem : ∀ i, f i = collect f (out i)) (live : ∀ i, 1 ≤ (out i).length)
    (wc : w=L+s) (ec : ∑ i,(out i).length ≤ 2*s+p)
    (raw : Finset (Fin w)) (names : 2*N ≤ L+2)
    (oneShore : N ≤ (insert ∅ (raw.image f)).card) :
    3*N ≤ s+p+t+3 := by
  classical
  have ord : ((insert ∅ (raw.image f)).filter (fun z => 2 ≤ z.card)) ⊆
       (raw.filter (fun i => 2 ≤ (f i).card)).image f := by
    intro z hz
    obtain ⟨mem,big⟩:=mem_filter.mp hz
    rcases mem_insert.mp mem with emp | img
    · subst z
      simp at big
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp img
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,big⟩,rfl⟩
  have apart := signs (insert ∅ (raw.image f))
  have bound := price out f later sem live wc p ec raw
  have sub := card_le_card ord
  omega
end SparsePort

namespace PortNames
open Finset
abbrev V := Fin 64
def bits (v : V) := (univ : Finset (Fin 6)).filter fun i => v.val.testBit i.val
def dot (r j : V) := ((bits r ∩ bits j).card % 2 == 1)
def axis (b : Fin 6) : V := ⟨(2^b.val) % 64,Nat.mod_lt _ (by decide)⟩
def distinguish (x : V) : Prop := ∀ y : V, x = y ∨ ∃ b : Fin 6, dot x (axis b) ≠ dot y (axis b)
instance (x : V) : Decidable (distinguish x) := by unfold distinguish; infer_instance
private theorem d0 : distinguish 0 := by decide +kernel
private theorem d1 : distinguish 1 := by decide +kernel
private theorem d2 : distinguish 2 := by decide +kernel
private theorem d3 : distinguish 3 := by decide +kernel
private theorem d4 : distinguish 4 := by decide +kernel
private theorem d5 : distinguish 5 := by decide +kernel
private theorem d6 : distinguish 6 := by decide +kernel
private theorem d7 : distinguish 7 := by decide +kernel
private theorem d8 : distinguish 8 := by decide +kernel
private theorem d9 : distinguish 9 := by decide +kernel
private theorem d10 : distinguish 10 := by decide +kernel
private theorem d11 : distinguish 11 := by decide +kernel
private theorem d12 : distinguish 12 := by decide +kernel
private theorem d13 : distinguish 13 := by decide +kernel
private theorem d14 : distinguish 14 := by decide +kernel
private theorem d15 : distinguish 15 := by decide +kernel
private theorem d16 : distinguish 16 := by decide +kernel
private theorem d17 : distinguish 17 := by decide +kernel
private theorem d18 : distinguish 18 := by decide +kernel
private theorem d19 : distinguish 19 := by decide +kernel
private theorem d20 : distinguish 20 := by decide +kernel
private theorem d21 : distinguish 21 := by decide +kernel
private theorem d22 : distinguish 22 := by decide +kernel
private theorem d23 : distinguish 23 := by decide +kernel
private theorem d24 : distinguish 24 := by decide +kernel
private theorem d25 : distinguish 25 := by decide +kernel
private theorem d26 : distinguish 26 := by decide +kernel
private theorem d27 : distinguish 27 := by decide +kernel
private theorem d28 : distinguish 28 := by decide +kernel
private theorem d29 : distinguish 29 := by decide +kernel
private theorem d30 : distinguish 30 := by decide +kernel
private theorem d31 : distinguish 31 := by decide +kernel
private theorem d32 : distinguish 32 := by decide +kernel
private theorem d33 : distinguish 33 := by decide +kernel
private theorem d34 : distinguish 34 := by decide +kernel
private theorem d35 : distinguish 35 := by decide +kernel
private theorem d36 : distinguish 36 := by decide +kernel
private theorem d37 : distinguish 37 := by decide +kernel
private theorem d38 : distinguish 38 := by decide +kernel
private theorem d39 : distinguish 39 := by decide +kernel
private theorem d40 : distinguish 40 := by decide +kernel
private theorem d41 : distinguish 41 := by decide +kernel
private theorem d42 : distinguish 42 := by decide +kernel
private theorem d43 : distinguish 43 := by decide +kernel
private theorem d44 : distinguish 44 := by decide +kernel
private theorem d45 : distinguish 45 := by decide +kernel
private theorem d46 : distinguish 46 := by decide +kernel
private theorem d47 : distinguish 47 := by decide +kernel
private theorem d48 : distinguish 48 := by decide +kernel
private theorem d49 : distinguish 49 := by decide +kernel
private theorem d50 : distinguish 50 := by decide +kernel
private theorem d51 : distinguish 51 := by decide +kernel
private theorem d52 : distinguish 52 := by decide +kernel
private theorem d53 : distinguish 53 := by decide +kernel
private theorem d54 : distinguish 54 := by decide +kernel
private theorem d55 : distinguish 55 := by decide +kernel
private theorem d56 : distinguish 56 := by decide +kernel
private theorem d57 : distinguish 57 := by decide +kernel
private theorem d58 : distinguish 58 := by decide +kernel
private theorem d59 : distinguish 59 := by decide +kernel
private theorem d60 : distinguish 60 := by decide +kernel
private theorem d61 : distinguish 61 := by decide +kernel
private theorem d62 : distinguish 62 := by decide +kernel
private theorem d63 : distinguish 63 := by decide +kernel
theorem rows (x : V) : distinguish x := by
  fin_cases x
  · exact d0
  · exact d1
  · exact d2
  · exact d3
  · exact d4
  · exact d5
  · exact d6
  · exact d7
  · exact d8
  · exact d9
  · exact d10
  · exact d11
  · exact d12
  · exact d13
  · exact d14
  · exact d15
  · exact d16
  · exact d17
  · exact d18
  · exact d19
  · exact d20
  · exact d21
  · exact d22
  · exact d23
  · exact d24
  · exact d25
  · exact d26
  · exact d27
  · exact d28
  · exact d29
  · exact d30
  · exact d31
  · exact d32
  · exact d33
  · exact d34
  · exact d35
  · exact d36
  · exact d37
  · exact d38
  · exact d39
  · exact d40
  · exact d41
  · exact d42
  · exact d43
  · exact d44
  · exact d45
  · exact d46
  · exact d47
  · exact d48
  · exact d49
  · exact d50
  · exact d51
  · exact d52
  · exact d53
  · exact d54
  · exact d55
  · exact d56
  · exact d57
  · exact d58
  · exact d59
  · exact d60
  · exact d61
  · exact d62
  · exact d63

theorem separate {S T : Type*} (R : V → S) (C : V → T) (D : S → T → Bool)
    (acc : ∀ x y, D (R x) (C y) = dot x y) : Function.Injective R ∧ Function.Injective C := by
  have symm (x y : V) : dot x y = dot y x := by simp [dot,Finset.inter_comm]
  constructor
  · intro x y eq
    rcases rows x y with z | ⟨b,diff⟩
    · exact z
    · exact False.elim (diff (by rw [← acc, eq, acc]))
  · intro x y eq
    rcases rows x y with z | ⟨b,diff⟩
    · exact z
    · apply False.elim
      apply diff
      calc
        dot x (axis b) = D (R (axis b)) (C x) := (symm _ _).trans (acc _ _).symm
        _ = D (R (axis b)) (C y) := by rw [eq]
        _ = dot y (axis b) := (acc _ _).trans (symm _ _)

lemma populated {w t : Nat} (f : Fin w → Finset (Fin t)) (raw : Finset (Fin w))
    (R : V → Finset (Fin t)) (inj : Function.Injective R)
    (actual : ∀ i, R i ∈ insert ∅ (raw.image f)) :
    64 ≤ (insert ∅ (raw.image f)).card := by
  classical
  have sub : (univ : Finset V).image R ⊆ insert ∅ (raw.image f) := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact actual i
  simpa [card_image_of_injective _ inj] using (card_le_card sub)

theorem physical {w t L s p : Nat}
    (out : Fin w → List (SparsePort.Exit w t)) (f : Fin w → Finset (Fin t))
    (later : ∀ i j, Sum.inl j ∈ out i → i.val < j.val)
    (sem : ∀ i, f i = SparsePort.collect f (out i)) (live : ∀ i, 1 ≤ (out i).length)
    (wc : w=L+s) (ec : ∑ i,(out i).length ≤ 2*s+p)
    (left right : Finset (Fin w)) (physicalInputs : left.card + right.card ≤ L)
    (R C : V → Finset (Fin t)) (D : Finset (Fin t) → Bool)
    (leftInputs : ∀ i, R i ∈ insert ∅ (left.image f))
    (rightInputs : ∀ i, C i ∈ insert ∅ (right.image f))
    (acc : ∀ x y, D (R x ∪ C y) = dot x y) :
    189 ≤ s+p+t := by
  classical
  obtain ⟨ir,ic⟩ := separate R C (fun a b => D (a ∪ b)) acc
  have lr := populated f left R ir leftInputs
  have cr := populated f right C ic rightInputs
  have kl := card_insert_le (∅ : Finset (Fin t)) (left.image f)
  have kr := card_insert_le (∅ : Finset (Fin t)) (right.image f)
  have jl := Finset.card_image_le (s:=left) (f:=f)
  have jr := Finset.card_image_le (s:=right) (f:=f)
  have bill := SparsePort.dictionaryBlank out f later sem live wc ec left
    (N:=64) (by omega) lr
  omega

end PortNames
