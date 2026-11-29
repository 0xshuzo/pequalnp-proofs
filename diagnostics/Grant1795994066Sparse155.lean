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

namespace UnitObstruction
open Finset
def units {n t : Nat} (A : Fin n → Finset (Fin t)) :=
  univ.filter fun i => (A i).card=1
def many {t : Nat} (stock : Finset (Finset (Fin t))) :=
  stock.filter fun z => 2 ≤ z.card

lemma divide {n t : Nat} (A : Fin n → Finset (Fin t)) (ia : Function.Injective A)
    (stock : Finset (Finset (Fin t))) (images : ∀ i, A i ∈ insert ∅ stock) :
    n ≤ (units A).card + (many stock).card + 1 := by
  classical
  have coverage : (univ : Finset (Fin n)).image A ⊆
      insert ∅ ((units A).image A ∪ many stock) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    rcases mem_insert.mp (images i) with empty | present
    · exact mem_insert.mpr (Or.inl empty)
    by_cases e : A i=∅
    · exact mem_insert.mpr (Or.inl e)
    by_cases h : (A i).card=1
    · exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))
    have pos := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr e)
    exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨present,by omega⟩))
  have h := card_le_card coverage
  have h1 := card_insert_le (∅ : Finset (Fin t)) ((units A).image A ∪ many stock)
  have h2 := card_union_le ((units A).image A) (many stock)
  rw [card_image_of_injective _ ia,card_univ,Fintype.card_fin] at h
  rw [card_image_of_injective _ ia] at h2
  omega

lemma scarce {n t : Nat} (R C : Fin n → Finset (Fin t)) (iC : Function.Injective C)
    (G : Fin n → Fin n → Bool) (x : Fin n) (hx : x ∈ units R)
    (color : Bool) (bound : (univ.filter fun j => G x j = color).card ≤ n/2)
    (stripe : ∀ j ∈ units C, R x ≠ C j → G x j = color) :
    (units C).card ≤ n/2+1 := by
  classical
  let S := (univ : Finset (Fin n)).filter (fun j => G x j=color)
  by_cases yes : ∃ j, R x = C j
  · obtain ⟨i,hi⟩:=yes
    have sub : units C ⊆ insert i S := by
      intro j hj
      by_cases e : j=i
      · exact mem_insert.mpr (Or.inl e)
      apply mem_insert_of_mem
      apply mem_filter.mpr
      exact ⟨mem_univ _,stripe j hj (fun eq => e (iC (eq.symm.trans hi)))⟩
    have p := card_le_card sub
    have q := card_insert_le i S
    change S.card ≤ n/2 at bound
    omega
  · have sub : units C ⊆ S := fun j hj =>
      mem_filter.mpr ⟨mem_univ _,stripe j hj (fun e => yes ⟨j,e⟩)⟩
    exact (card_le_card sub).trans (Nat.le_succ_of_le bound)

theorem price {n t : Nat} (R C : Fin n → Finset (Fin t)) (ir : Function.Injective R)
    (ic : Function.Injective C) (stock : Finset (Finset (Fin t)))
    (actualR : ∀ i, R i ∈ insert ∅ stock) (actualC : ∀ i, C i ∈ insert ∅ stock)
    (G : Fin n → Fin n → Bool) (defaultRow : Fin n) (color : Fin n → Bool)
    (bal : ∀ i, i ≠ defaultRow → (univ.filter (fun j => G i j=color i)).card ≤ n/2)
    (sparse : ∀ i ∈ units R, ∀ j ∈ units C, R i ≠ C j → G i j = color i) :
    n ≤ (many stock).card + n/2 + 2 := by
  classical
  have qr := divide R ir stock actualR
  have qc := divide C ic stock actualC
  by_cases yes : ∃ i ∈ units R, i ≠ defaultRow
  · obtain ⟨i,hi,ne⟩ := yes
    have v := scarce R C ic G i hi (color i) (bal i ne) (sparse i hi)
    omega
  · have sub : units R ⊆ {defaultRow} := by
      intro i hi
      exact mem_singleton.mpr (by by_contra ne; exact yes ⟨i,hi,ne⟩)
    have z : (units R).card ≤ 1 := by simpa using card_le_card sub
    omega

end UnitObstruction

namespace PhysicalSparse
open Finset
lemma pairPrice {n t w L s : Nat}
    (out : Fin w → List (SparsePort.Exit w t)) (f : Fin w → Finset (Fin t))
    (later : ∀ i j, Sum.inl j ∈ out i → i.val < j.val)
    (sem : ∀ i, f i = SparsePort.collect f (out i)) (live : ∀ i, 1 ≤ (out i).length)
    (wc : w=L+s) (ec : ∑ i,(out i).length ≤ 2*s+1)
    (raw : Finset (Fin w)) (Lnames : 2*n ≤ L+2)
    (R C : Fin n → Finset (Fin t)) (ir : Function.Injective R) (ic : Function.Injective C)
    (rActual : ∀ i, R i ∈ insert ∅ (raw.image f)) (cActual : ∀ i, C i ∈ insert ∅ (raw.image f))
    (G : Fin n → Fin n → Bool) (base : Fin n) (color : Fin n → Bool)
    (balanced : ∀ i, i ≠ base → (univ.filter (fun j => G i j=color i)).card ≤ n/2)
    (offDiag : ∀ i ∈ UnitObstruction.units R, ∀ j ∈ UnitObstruction.units C,
      R i ≠ C j → G i j = color i) :
    3*n ≤ s+n/2+5 := by
  classical
  have h := UnitObstruction.price R C ir ic (raw.image f) rActual cActual G base color balanced offDiag
  have b := SparsePort.price out f later sem live wc 1 ec raw
  have sub : UnitObstruction.many (raw.image f) ⊆ (raw.filter (fun i => 2 ≤ (f i).card)).image f := by
    intro z hz
    obtain ⟨iz,big⟩ := mem_filter.mp hz
    obtain ⟨i,hi,rfl⟩:=mem_image.mp iz
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,big⟩,rfl⟩
  have e:=card_le_card sub
  omega

lemma distinctUnit {t : Nat} (a b : Finset (Fin t)) (ha : a.card=1) (hb : b.card=1)
    (ne : a ≠ b) : (a ∪ b).card = 2 := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp ha
  obtain ⟨y,rfl⟩ := card_eq_one.mp hb
  have xy : x ≠ y := fun e => ne (congrArg (fun z : Fin t => ({z} : Finset (Fin t))) e)
  simp [xy]

def balanced (r : PortNames.V) : Prop := r = 0 ∨ ∀ b : Bool,
  (univ.filter (fun j => PortNames.dot r j=b)).card ≤ 32
instance (r : PortNames.V) : Decidable (balanced r) := by unfold balanced; infer_instance
private theorem b0 : balanced 0 := by decide +kernel
private theorem b1 : balanced 1 := by decide +kernel
private theorem b2 : balanced 2 := by decide +kernel
private theorem b3 : balanced 3 := by decide +kernel
private theorem b4 : balanced 4 := by decide +kernel
private theorem b5 : balanced 5 := by decide +kernel
private theorem b6 : balanced 6 := by decide +kernel
private theorem b7 : balanced 7 := by decide +kernel
private theorem b8 : balanced 8 := by decide +kernel
private theorem b9 : balanced 9 := by decide +kernel
private theorem b10 : balanced 10 := by decide +kernel
private theorem b11 : balanced 11 := by decide +kernel
private theorem b12 : balanced 12 := by decide +kernel
private theorem b13 : balanced 13 := by decide +kernel
private theorem b14 : balanced 14 := by decide +kernel
private theorem b15 : balanced 15 := by decide +kernel
private theorem b16 : balanced 16 := by decide +kernel
private theorem b17 : balanced 17 := by decide +kernel
private theorem b18 : balanced 18 := by decide +kernel
private theorem b19 : balanced 19 := by decide +kernel
private theorem b20 : balanced 20 := by decide +kernel
private theorem b21 : balanced 21 := by decide +kernel
private theorem b22 : balanced 22 := by decide +kernel
private theorem b23 : balanced 23 := by decide +kernel
private theorem b24 : balanced 24 := by decide +kernel
private theorem b25 : balanced 25 := by decide +kernel
private theorem b26 : balanced 26 := by decide +kernel
private theorem b27 : balanced 27 := by decide +kernel
private theorem b28 : balanced 28 := by decide +kernel
private theorem b29 : balanced 29 := by decide +kernel
private theorem b30 : balanced 30 := by decide +kernel
private theorem b31 : balanced 31 := by decide +kernel
private theorem b32 : balanced 32 := by decide +kernel
private theorem b33 : balanced 33 := by decide +kernel
private theorem b34 : balanced 34 := by decide +kernel
private theorem b35 : balanced 35 := by decide +kernel
private theorem b36 : balanced 36 := by decide +kernel
private theorem b37 : balanced 37 := by decide +kernel
private theorem b38 : balanced 38 := by decide +kernel
private theorem b39 : balanced 39 := by decide +kernel
private theorem b40 : balanced 40 := by decide +kernel
private theorem b41 : balanced 41 := by decide +kernel
private theorem b42 : balanced 42 := by decide +kernel
private theorem b43 : balanced 43 := by decide +kernel
private theorem b44 : balanced 44 := by decide +kernel
private theorem b45 : balanced 45 := by decide +kernel
private theorem b46 : balanced 46 := by decide +kernel
private theorem b47 : balanced 47 := by decide +kernel
private theorem b48 : balanced 48 := by decide +kernel
private theorem b49 : balanced 49 := by decide +kernel
private theorem b50 : balanced 50 := by decide +kernel
private theorem b51 : balanced 51 := by decide +kernel
private theorem b52 : balanced 52 := by decide +kernel
private theorem b53 : balanced 53 := by decide +kernel
private theorem b54 : balanced 54 := by decide +kernel
private theorem b55 : balanced 55 := by decide +kernel
private theorem b56 : balanced 56 := by decide +kernel
private theorem b57 : balanced 57 := by decide +kernel
private theorem b58 : balanced 58 := by decide +kernel
private theorem b59 : balanced 59 := by decide +kernel
private theorem b60 : balanced 60 := by decide +kernel
private theorem b61 : balanced 61 := by decide +kernel
private theorem b62 : balanced 62 := by decide +kernel
private theorem b63 : balanced 63 := by decide +kernel
theorem balances (a : PortNames.V) : balanced a := by
  fin_cases a
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15
  · exact b16
  · exact b17
  · exact b18
  · exact b19
  · exact b20
  · exact b21
  · exact b22
  · exact b23
  · exact b24
  · exact b25
  · exact b26
  · exact b27
  · exact b28
  · exact b29
  · exact b30
  · exact b31
  · exact b32
  · exact b33
  · exact b34
  · exact b35
  · exact b36
  · exact b37
  · exact b38
  · exact b39
  · exact b40
  · exact b41
  · exact b42
  · exact b43
  · exact b44
  · exact b45
  · exact b46
  · exact b47
  · exact b48
  · exact b49
  · exact b50
  · exact b51
  · exact b52
  · exact b53
  · exact b54
  · exact b55
  · exact b56
  · exact b57
  · exact b58
  · exact b59
  · exact b60
  · exact b61
  · exact b62
  · exact b63

theorem board155 {t w L s : Nat}
    (out : Fin w → List (SparsePort.Exit w t)) (f : Fin w → Finset (Fin t))
    (later : ∀ i j, Sum.inl j ∈ out i → i.val < j.val)
    (sem : ∀ i, f i = SparsePort.collect f (out i)) (live : ∀ i, 1 ≤ (out i).length)
    (wc : w=L+s) (ec : ∑ i,(out i).length ≤ 2*s+1)
    (left right : Finset (Fin w)) (physicalInputs : left.card+right.card ≤ L)
    (R C : PortNames.V → Finset (Fin t)) (flip : Bool)
    (rActual : ∀ i, R i ∈ insert ∅ (left.image f)) (cActual : ∀ i, C i ∈ insert ∅ (right.image f))
    (acc : ∀ x y, (((R x ∪ C y).card % 2 == 1) != flip) = PortNames.dot x y) :
    155 ≤ s := by
  classical
  obtain ⟨ir,ic⟩ := PortNames.separate R C (fun a b => (((a ∪ b).card % 2 == 1) != flip)) acc
  have lr := PortNames.populated f left R ir rActual
  have cr := PortNames.populated f right C ic cActual
  have kl := card_insert_le (∅ : Finset (Fin t)) (left.image f)
  have kr := card_insert_le (∅ : Finset (Fin t)) (right.image f)
  have jl := Finset.card_image_le (s:=left) (f:=f)
  have jr := Finset.card_image_le (s:=right) (f:=f)
  have lift (X : Finset (Fin w)) (inc : X ⊆ left ∪ right) :
      insert ∅ (X.image f) ⊆ insert ∅ ((left ∪ right).image f) := by
    intro z hz
    rcases mem_insert.mp hz with e | h
    · exact mem_insert.mpr (Or.inl e)
    obtain ⟨i,hi,rfl⟩:=mem_image.mp h
    exact mem_insert_of_mem (mem_image.mpr ⟨i,inc hi,rfl⟩)
  have b := pairPrice out f later sem live wc ec (left ∪ right) (n:=64) (by omega) R C ir ic
    (fun i => lift _ Finset.subset_union_left (rActual i))
    (fun i => lift _ Finset.subset_union_right (cActual i))
    PortNames.dot 0 (fun _ => flip) (fun i ine => ((balances i).resolve_left ine) flip)
    (fun i hi j hj ne => by
      have q := distinctUnit (R i) (C j) (mem_filter.mp hi).2 (mem_filter.mp hj).2 ne
      rw [← acc,q]
      cases flip <;> decide)
  omega
end PhysicalSparse
