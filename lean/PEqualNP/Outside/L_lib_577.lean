import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_577

namespace Upper577

def Covers {q : Nat} (C : Finset (Fin q → Fin q)) :=
  ∀ x : Fin q → Fin q, ∃ y ∈ C, ∀ j, x j ≠ y j

theorem bitPair {p d : Nat} (count : p = 2*d) (dpos : 0 < d)
    (A B : Finset (Fin p)) (hA : A.card = d) (hB : B.card = d)
    (hne : A ≠ B) (common : ∃ z, z ∈ A ∧ z ∈ B)
    (a b : Bool) : ∃ r, (r ∈ A ↔ a = true) ∧ (r ∈ B ↔ b = true) := by
  rcases common with ⟨z,hzA,hzB⟩
  cases a <;> cases b
  · have intersect : 0 < (A ∩ B).card := Finset.card_pos.mpr ⟨z,Finset.mem_inter.mpr ⟨hzA,hzB⟩⟩
    have u := Finset.card_union_add_card_inter A B
    have smaller : (A ∪ B).card < (Finset.univ : Finset (Fin p)).card := by
      simp only [Finset.card_univ,Fintype.card_fin]
      omega
    obtain ⟨r,_,hr⟩ := Finset.exists_mem_notMem_of_card_lt_card smaller
    exact ⟨r,by simpa using (fun h => hr (Finset.mem_union_left B h) : r ∉ A),
      by simpa using (fun h => hr (Finset.mem_union_right A h) : r ∉ B)⟩
  · obtain ⟨r,hrB,hrA⟩ : ∃ r, r ∈ B ∧ r ∉ A := by
      by_contra! all
      have same : B = A := Finset.eq_of_subset_of_card_le all (by omega)
      exact hne same.symm
    exact ⟨r,by simpa using hrA,by simpa using hrB⟩
  · obtain ⟨r,hrA,hrB⟩ : ∃ r, r ∈ A ∧ r ∉ B := by
      by_contra! all
      exact hne (Finset.eq_of_subset_of_card_le all (by omega))
    exact ⟨r,by simpa using hrA,by simpa using hrB⟩
  · exact ⟨z,by simpa using hzA,by simpa using hzB⟩

theorem chooseBits {q p d : Nat} (count : p = 2*d) (dpos : 0 < d)
    (A : Fin q → Finset (Fin p)) (card : ∀ j, (A j).card = d) (inj : Function.Injective A)
    (root : Fin p) (common : ∀ j, root ∈ A j)
    (J : Finset (Fin q)) (small : J.card ≤ 2) (b : Fin q → Bool) :
    ∃ r : Fin p, ∀ j ∈ J, (r ∈ A j ↔ b j = true) := by
  by_cases le : J.card ≤ 1
  · by_cases empty : J = ∅
    · exact ⟨root,by simp [empty]⟩
    · obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      have single (i : Fin q) (hi : i ∈ J) : i = j := Finset.card_le_one_iff.mp le hi hj
      have smallA : (A j).card < (Finset.univ : Finset (Fin p)).card := by
        simp [card]; omega
      obtain ⟨r,_,hr⟩ := Finset.exists_mem_notMem_of_card_lt_card smallA
      cases bit : b j
      · exact ⟨r,fun i hi => by rw [single i hi]; simp [bit,hr]⟩
      · exact ⟨root,fun i hi => by rw [single i hi]; simp [bit,common]⟩
  · have two : J.card = 2 := by omega
    obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp two
    obtain ⟨r,hi,hj⟩ := bitPair count dpos (A i) (A j) (card i) (card j)
      (inj.ne ne) ⟨root,common i,common j⟩ (b i) (b j)
    refine ⟨r,?_⟩
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | e
    · exact hi
    · have e' := Finset.mem_singleton.mp e
      rwa [e']

theorem patternFamily (q d : Nat) (dpos : 0 < d) (enough : q ≤ Nat.choose (2*d-1) (d-1)) :
    ∃ (A : Fin q → Finset (Fin (2*d))) (root : Fin (2*d)),
    (∀ j, (A j).card = d) ∧ Function.Injective A ∧ ∀ j, root ∈ A j := by
  let m := 2*d-1
  let families := (Finset.univ : Finset (Fin m)).powersetCard (d-1)
  have le : q ≤ families.card := by simpa [families,m,Finset.card_powersetCard] using enough
  let row (j : Fin q) := families.equivFin.symm (Fin.castLE le j)
  let base (j : Fin q) := (row j).val
  have mem (j : Fin q) : base j ∈ families := (row j).property
  have baseInj : Function.Injective base := by
    intro i j h
    have eq : row i = row j := Subtype.ext h
    exact Fin.ext (congrArg (fun v : Fin families.card => v.val) (families.equivFin.symm.injective eq))
  have mEq : m+1 = 2*d := by dsimp [m]; omega
  let e : Fin m ↪ Fin (2*d) := (Fin.succEmb m).trans (finCongr mEq).toEmbedding
  let root : Fin (2*d) := ⟨0,by omega⟩
  have no (T : Finset (Fin m)) : root ∉ T.map e := by
    intro h
    obtain ⟨a,_,eq⟩ := Finset.mem_map.mp h
    have eqv := congrArg Fin.val eq
    change a.val+1 = 0 at eqv
    omega
  let A (j : Fin q) := insert root ((base j).map e)
  refine ⟨A,root,?_,?_,?_⟩
  · intro j
    have c := (Finset.mem_powersetCard.mp (mem j)).2
    simp only [A,Finset.card_insert_of_notMem (no _),Finset.card_map,c]
    omega
  · intro i j eq
    apply baseInj
    have h := congrArg (fun T : Finset (Fin (2*d)) => T.erase root) eq
    simpa [A,no] using h
  · intro j
    exact Finset.mem_insert_self _ _

theorem coverBound (q d : Nat) (qok : 2 ≤ q) (dpos : 0 < d)
    (enough : q ≤ Nat.choose (2*d-1) (d-1)) :
    ∃ C : Finset (Fin q → Fin q), Covers C ∧ C.card ≤ q-2+2*d := by
  classical
  obtain ⟨A,root,card,inj,common⟩ := patternFamily q d dpos enough
  let reserve (a : Fin (q-2)) (_ : Fin q) : Fin q := ⟨a.val+2,by have := a.isLt; omega⟩
  let binary (r : Fin (2*d)) (j : Fin q) : Fin q :=
    if r ∈ A j then ⟨0,by omega⟩ else ⟨1,by omega⟩
  let givens := Finset.univ.image reserve
  let bits := Finset.univ.image binary
  refine ⟨givens ∪ bits,?_,?_⟩
  · intro x
    by_cases miss : ∃ a : Fin (q-2), ∀ j, x j ≠ reserve a j
    · obtain ⟨a,ha⟩ := miss
      exact ⟨reserve a,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩),ha⟩
    · push_neg at miss
      let J := Finset.univ.filter fun j : Fin q => (x j).val < 2
      let K := Finset.univ.filter fun j : Fin q => ¬ (x j).val < 2
      let alphabet := Finset.univ.filter fun a : Fin q => 2 ≤ a.val
      have parity : J.card + K.card = q := by
        simpa [J,K] using Finset.card_filter_add_card_filter_not
          (s := Finset.univ) (fun j : Fin q => (x j).val < 2)
      have countLetters : q-2 ≤ alphabet.card := by
        rw [← Fintype.card_fin (n := q-2)]
        apply Finset.card_le_card_of_injOn (fun a => reserve a ⟨0,by omega⟩)
        · intro a _
          simp [alphabet,reserve]
        · intro a _ b _ eq
          have v := congrArg Fin.val eq
          change a.val+2 = b.val+2 at v
          exact Fin.ext (by omega)
      have plenty : alphabet.card ≤ K.card := by
        apply Finset.card_le_card_of_surjOn x
        intro a ha
        have low : 2 ≤ a.val := (Finset.mem_filter.mp ha).2
        let k : Fin (q-2) := ⟨a.val-2,by have := a.isLt; omega⟩
        obtain ⟨j,hj⟩ := miss k
        have eq : reserve k j = a := Fin.ext (by change a.val-2+2 = a.val; omega)
        rw [eq] at hj
        exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hj]; omega⟩,hj⟩
      have small : J.card ≤ 2 := by omega
      obtain ⟨r,hr⟩ := chooseBits rfl dpos A card inj root common J small
        (fun j => decide ((x j).val = 1))
      refine ⟨binary r,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩),?_⟩
      intro j eq
      have low : (x j).val < 2 := by
        rw [eq]
        unfold binary
        split
        · change 0 < 2; decide
        · change 1 < 2; decide
      have correct := hr j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,low⟩)
      have same := congrArg Fin.val eq
      unfold binary at same
      split at same
      · rename_i h
        have b := (correct.mp h)
        simp at b
        change (x j).val = 0 at same
        omega
      · rename_i h
        apply h (correct.mpr (by simpa using same))
  · have c := Finset.card_union_le givens bits
    have a : givens.card ≤ q-2 := by simpa [givens] using Finset.card_image_le (s := Finset.univ) (f := reserve)
    have b : bits.card ≤ 2*d := by simpa [bits] using Finset.card_image_le (s := Finset.univ) (f := binary)
    omega

end Upper577

namespace Lower577

open Upper577

variable {q : Nat}

def hit {q : Nat} (j : Fin q) (a : Fin q) (C : Finset (Fin q → Fin q)) :=
  C.filter (fun w => w j = a)

def hitAmong (J : Finset (Fin q)) (x : Fin q → Fin q) (C : Finset (Fin q → Fin q)) :=
  C.filter (fun w => ∃ j ∈ J, w j = x j)

theorem hitAmongSubset (J : Finset (Fin q)) (x : Fin q → Fin q) (C : Finset (Fin q → Fin q)) :
    hitAmong J x C ⊆ C := Finset.filter_subset _ _

theorem extendHits (qpos : 0 < q) (C : Finset (Fin q → Fin q))
    (J : Finset (Fin q)) (x : Fin q → Fin q)
    (budget : C.card - (hitAmong J x C).card ≤ q-J.card) :
    ∃ z : Fin q → Fin q, ∀ w ∈ C, ∃ j, w j = z j := by
  classical
  let rest := C \ hitAmong J x C
  let K := (Finset.univ : Finset (Fin q)) \ J
  have enough : rest.card ≤ K.card := by
    change (C \ hitAmong J x C).card ≤ (Finset.univ \ J).card
    rw [Finset.card_sdiff_of_subset (hitAmongSubset J x C),
      Finset.card_sdiff_of_subset (Finset.subset_univ J),Finset.card_univ,Fintype.card_fin]
    exact budget
  let place (w : rest) : K := K.equivFin.symm (Fin.castLE enough (rest.equivFin w))
  have injective : Function.Injective place := by
    intro w z eq
    have h := K.equivFin.symm.injective eq
    have i : rest.equivFin w = rest.equivFin z := Fin.ext (congrArg (fun a : Fin K.card => a.val) h)
    exact rest.equivFin.injective i
  let z (j : Fin q) : Fin q :=
    if restHere : ∃ w : rest, (place w).val = j then
      restHere.choose.val j else x j
  refine ⟨z,?_⟩
  intro w hw
  by_cases already : w ∈ hitAmong J x C
  · obtain ⟨j,jm,eq⟩ := (Finset.mem_filter.mp already).2
    have no : ¬∃ a : rest, (place a).val = j := by
      rintro ⟨a,h⟩
      have bad := (Finset.mem_sdiff.mp (place a).property).2
      exact bad (h ▸ jm)
    refine ⟨j,?_⟩
    unfold z
    rw [dite_eq_right no]
    exact eq
  · let a : rest := ⟨w,Finset.mem_sdiff.mpr ⟨hw,already⟩⟩
    let j := (place a).val
    have there : ∃ a' : rest, (place a').val = j := ⟨a,rfl⟩
    have same : there.choose = a := injective (Subtype.ext there.choose_spec)
    refine ⟨j,?_⟩
    unfold z
    rw [dite_eq_left there,same]

theorem coverNoHit (C : Finset (Fin q → Fin q)) (covers : Covers C) :
    ¬∃ z : Fin q → Fin q, ∀ w ∈ C, ∃ j, w j = z j := by
  rintro ⟨z,h⟩
  obtain ⟨w,hw,ne⟩ := covers z
  obtain ⟨j,eq⟩ := h w hw
  exact ne j eq.symm

theorem lowerFirst (qpos : 0 < q) (C : Finset (Fin q → Fin q)) (covers : Covers C) :
    q+1 ≤ C.card := by
  by_contra! small
  apply coverNoHit C covers
  apply extendHits qpos C ∅ (fun j => j)
  simp [hitAmong]
  omega

theorem sameColumn {q : Nat} (C : Finset (Fin q → Fin q)) (large : q < C.card)
    (j : Fin q) :
    ∃ a, 2 ≤ (hit j a C).card := by
  classical
  by_contra! small
  have card : C.card = ∑ a : Fin q, (hit j a C).card := by
    exact Finset.card_eq_sum_card_fiberwise (f := fun w : Fin q → Fin q => w j)
      (s := C) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have le : (∑ a : Fin q, (hit j a C).card) ≤ ∑ _a : Fin q, 1 :=
    Finset.sum_le_sum fun a _ => by have h := small a; omega
  simp at le
  omega

theorem lowerSecond (qpos : 0 < q) (C : Finset (Fin q → Fin q)) (covers : Covers C) :
    q+2 ≤ C.card := by
  by_contra! small
  have lower := lowerFirst qpos C covers
  let j : Fin q := ⟨0,qpos⟩
  obtain ⟨a,pair⟩ := sameColumn C (by omega) j
  apply coverNoHit C covers
  apply extendHits qpos C {j} (fun _ => a)
  have h : hitAmong {j} (fun _ => a) C = hit j a C := by ext w; simp [hitAmong,hit]
  rw [h]
  simp only [Finset.card_singleton]
  omega

theorem prohibitSavings {a : Nat} (qpos : 0 < q) (C : Finset (Fin q → Fin q)) (covers : Covers C)
    (bound : C.card ≤ q+a) (J : Finset (Fin q)) (x : Fin q → Fin q)
    (savings : J.card + a ≤ (hitAmong J x C).card) : False := by
  apply coverNoHit C covers
  apply extendHits qpos C J x
  omega

end Lower577

namespace Packing577

open Upper577 Lower577

abbrev Word (q : Nat) := Fin q → Fin q

def Mono {q : Nat} (j : Fin q) (C A : Finset (Word q)) : Prop :=
  ∃ v : Fin q, A ⊆ hit j v C

theorem pack {q m : Nat} (pos : 0 < q) (C : Finset (Word q)) (cv : Covers C)
    (cap : C.card ≤ q+3) (coord : Fin m ↪ Fin q) (block : Fin m → Finset (Word q))
    (good : ∀ i, Mono (coord i) C (block i))
    (disjoint : Pairwise fun i j => Disjoint (block i) (block j))
    (gain : m+3 ≤ ∑ i, (block i).card) : False := by
  classical
  choose val sub using good
  let J := Finset.univ.map coord
  let x (j : Fin q) : Fin q := if h : ∃ i, coord i = j then val h.choose else ⟨0,pos⟩
  have correct (i : Fin m) : x (coord i) = val i := by
    have h : ∃ k, coord k = coord i := ⟨i,rfl⟩
    have eq : h.choose = i := coord.injective h.choose_spec
    unfold x
    rw [dite_eq_left h,eq]
  have all : (Finset.univ.biUnion block) ⊆ hitAmong J x C := by
    intro w haveW
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp haveW
    obtain ⟨hw,eq⟩ := Finset.mem_filter.mp (sub i hi)
    exact Finset.mem_filter.mpr ⟨hw,
      ⟨coord i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,by rw [correct i]; exact eq⟩⟩
  have counts : (Finset.univ.biUnion block).card = ∑ i, (block i).card :=
    Finset.card_biUnion (fun a _ b _ h => disjoint h)
  have jc : J.card = m := by simp [J]
  apply prohibitSavings pos C cv cap J x
  rw [jc]
  exact gain.trans (counts.ge.trans (Finset.card_le_card all))

theorem coverMono {q : Nat} (C D : Finset (Word q)) (inc : C ⊆ D) (cv : Covers C) : Covers D := by
  intro x
  obtain ⟨w,member,non⟩ := cv x
  exact ⟨w,inc member,non⟩

theorem pad {q : Nat} (lo : 7 ≤ q) (C : Finset (Word q)) (within : C.card ≤ q+3) :
    ∃ D : Finset (Word q), C ⊆ D ∧ D.card = q+3 := by
  have enough : q+3 ≤ (Finset.univ : Finset (Word q)).card := by
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
    have p : q^2 ≤ q^q := Nat.pow_le_pow_right (by omega) (by omega)
    have b : q*2 ≤ q*q := Nat.mul_le_mul_left _ (by omega)
    exact (show q+3 ≤ q^2 by rw [pow_two]; omega).trans p
  obtain ⟨D,h,_,c⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ C) within enough
  exact ⟨D,h,c⟩

theorem fiberSum {q : Nat} (C : Finset (Word q)) (j : Fin q) :
    C.card = ∑ a : Fin q, (hit j a C).card := by
  classical
  exact Finset.card_eq_sum_card_fiberwise (f := fun w : Word q => w j)
    (s := C) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)

theorem hitDisj {q : Nat} (C : Finset (Word q)) (j : Fin q) {a b : Fin q} (ne : a ≠ b) :
    Disjoint (hit j a C) (hit j b C) := by
  rw [Finset.disjoint_left]
  intro w ha hb
  exact ne ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)

theorem fiberShapes {q : Nat} (C : Finset (Word q)) (sz : C.card = q+3) (j : Fin q) :
    (∃ a, 4 ≤ (hit j a C).card) ∨
    (∃ a b, a ≠ b ∧ 3 ≤ (hit j a C).card ∧ 2 ≤ (hit j b C).card) ∨
    (∃ t : Fin 3 ↪ Fin q, ∀ i, 2 ≤ (hit j (t i) C).card) := by
  classical
  by_cases big : ∃ a, 4 ≤ (hit j a C).card
  · exact Or.inl big
  push Not at big
  by_cases triple : ∃ a, 3 ≤ (hit j a C).card
  · right; left
    obtain ⟨a,ha⟩ := triple
    refine ⟨a,?_⟩
    by_contra! none
    have cap (b : Fin q) : (hit j b C).card ≤ 1 + (if b = a then 2 else 0) := by
      by_cases eq : b = a
      · subst b
        have h := big a
        simp; omega
      · have h := none b (Ne.symm eq) ha
        simp [eq]; omega
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun b _ => cap b)
    simp [Finset.sum_add_distrib] at hsum
    have total := fiberSum C j
    omega
  · right; right
    push Not at triple
    let doubled := Finset.univ.filter fun a : Fin q => 2 ≤ (hit j a C).card
    have cap (a : Fin q) : (hit j a C).card ≤ 1 + (if a ∈ doubled then 1 else 0) := by
      have h := triple a
      by_cases ge : 2 ≤ (hit j a C).card <;> simp [doubled,ge] <;> omega
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => cap a)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] at hsum
    rw [Finset.sum_boole] at hsum
    have filterid : (Finset.univ.filter fun a => a ∈ doubled) = doubled := by ext; simp
    rw [filterid] at hsum
    have total := fiberSum C j
    rw [← total,sz] at hsum
    have room : 3 ≤ doubled.card := by exact Nat.le_of_add_le_add_left hsum
    let t : Fin 3 ↪ Fin q := (doubled.orderEmbOfCardLe room).toEmbedding
    exact ⟨t,fun i => (Finset.mem_filter.mp (doubled.orderEmbOfCardLe_mem room i)).2⟩

end Packing577

namespace Blocks577

open Upper577 Lower577 Packing577

abbrev Coll (q : Nat) := Finset (Word q)

def HasPair {q : Nat} (C : Coll q) (j : Fin q) (u v : Word q) : Prop :=
  u ≠ v ∧ u ∈ C ∧ v ∈ C ∧ u j = v j

theorem pairMono {q : Nat} {C : Coll q} {j : Fin q} {u v : Word q}
    (h : HasPair C j u v) : Mono j C {u,v} := by
  refine ⟨v j,?_⟩
  intro x mem
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl | rfl
  · exact Finset.mem_filter.mpr ⟨h.2.1,h.2.2.2⟩
  · exact Finset.mem_filter.mpr ⟨h.2.2.1,rfl⟩

theorem reusablePair {q : Nat} (j : Fin q) (C : Coll q)
    (a : Fin q) (ha : 2 ≤ (hit j a C).card) :
    ∃ u v : Word q, HasPair C j u v ∧ {u,v} ⊆ hit j a C := by
  obtain ⟨A,inc,sz⟩ := Finset.exists_subset_card_eq ha
  obtain ⟨u,v,ne,rfl⟩ := Finset.card_eq_two.mp sz
  have hu := Finset.mem_filter.mp (inc (by simp : u ∈ ({u,v} : Coll q)))
  have hv := Finset.mem_filter.mp (inc (by simp : v ∈ ({u,v} : Coll q)))
  exact ⟨u,v,⟨ne,hu.1,hv.1,hu.2.trans hv.2.symm⟩,inc⟩

theorem monoSubset {q : Nat} {j : Fin q} {C A B : Coll q} (h : Mono j C B) (s : A ⊆ B) :
    Mono j C A := by
  obtain ⟨a,inc⟩ := h
  exact ⟨a,s.trans inc⟩

theorem strictFour {q : Nat} (lo : 7 ≤ q) (C : Coll q) (cv : Covers C)
    (cap : C.card ≤ q+3) (j : Fin q) (A : Coll q) (mono : Mono j C A) (four : 4 ≤ A.card) :
    False := by
  let f : Fin 1 ↪ Fin q := ⟨fun _ => j,fun _ _ _ => Subsingleton.elim _ _⟩
  apply pack (show 0 < q by omega) C cv cap f (fun _ => A) (fun _ => mono)
  · exact fun _ _ h => (h (Subsingleton.elim _ _)).elim
  · simpa using four

theorem pairedBlocks {q : Nat} (lo : 7 ≤ q) (C : Coll q) (cv : Covers C)
    (cap : C.card ≤ q+3) (j i : Fin q) (ne : j ≠ i) (A B : Coll q)
    (a : Mono j C A) (b : Mono i C B) (disj : Disjoint A B)
    (gain : 5 ≤ A.card+B.card) : False := by
  let f : Fin 2 → Fin q := ![j,i]
  let F : Fin 2 ↪ Fin q := ⟨f,by intro x y eq; fin_cases x <;> fin_cases y <;> simp [f,ne,ne.symm] at *⟩
  let p : Fin 2 → Coll q := ![A,B]
  apply pack (show 0 < q by omega) C cv cap F p
  · intro k
    fin_cases k
    · exact a
    · exact b
  · intro s t h
    fin_cases s <;> fin_cases t <;> simp [p,disj,disj.symm] at *
  · simpa [p,Fin.sum_univ_two] using gain

theorem threePairs {q : Nat} (lo : 7 ≤ q) (C : Coll q) (cv : Covers C)
    (cap : C.card ≤ q+3) (color : Fin 3 → Fin q) (cinj : Function.Injective color)
    (u v : Fin 3 → Word q) (edge : ∀ i, HasPair C (color i) (u i) (v i))
    (disjoint : Pairwise fun i j => Disjoint ({u i,v i} : Coll q) {u j,v j}) : False := by
  let F : Fin 3 ↪ Fin q := ⟨color,cinj⟩
  apply pack (show 0 < q by omega) C cv cap F (fun i => {u i,v i})
    (fun i => pairMono (edge i)) disjoint
  have sz (i : Fin 3) : ({u i,v i} : Coll q).card = 2 := by simp [(edge i).1]
  simp [sz]

theorem fourInter {α : Type} [DecidableEq α] {a b c d : α} (ab : a ≠ b) (cd : c ≠ d)
    (disj : Disjoint ({a,b} : Finset α) {c,d}) :
    ({a,b,c,d} : Finset α).card = 4 := by
  have eq : ({a,b,c,d} : Finset α) = {a,b} ∪ {c,d} := by
    ext w
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [eq, Finset.card_union_of_disjoint disj]
  simp [ab,cd]

end Blocks577

namespace Forced577

abbrev Cell := Fin 5 × Fin 4

def crosses (kind : Fin 10) (v : Fin 4) : Bool :=
  ([7,11,13,14,3,5,9,6,10,12].getD kind.val 0 : Nat).testBit v.val

def forced (k : Fin 5 → Fin 10) (a b : Cell) : Prop :=
  a.1 ≠ b.1 ∧ a.2 ≠ b.2 ∧ crosses (k a.1) a.2 = true ∧ crosses (k b.1) b.2 = true ∧
    (a.2.val / 2 = b.2.val / 2 ∨
      ∃ c : Fin 5, c ≠ a.1 ∧ c ≠ b.1 ∧ 4 ≤ (k c).val ∧
        crosses (k c) a.2 = true ∧ crosses (k c) b.2 = true)

instance (k : Fin 5 → Fin 10) (a b : Cell) : Decidable (forced k a b) := by
  unfold forced
  infer_instance

def readCell (n : Nat) : Cell := (⟨(n/4)%5,Nat.mod_lt _ (by decide)⟩,⟨n%4,Nat.mod_lt _ (by decide)⟩)

def valid (k : Fin 5 → Fin 10) (num : Nat) : Prop :=
  let a := readCell num
  let b := readCell (num/20)
  let c := readCell (num/400)
  let d := readCell (num/8000)
  a.1 = d.1 ∧ a.2 ≠ d.2 ∧ forced k a b ∧ forced k b c ∧ (c = d ∨ forced k c d)

instance (k : Fin 5 → Fin 10) (num : Nat) : Decidable (valid k num) := by
  unfold valid
  infer_instance

def rank3 (a b c : Fin 10) : Nat := (c.val+2).choose 3 + (b.val+1).choose 2 + a.val

def certificates : List (List (List Nat)) := [
  [[11300]],
  [[11300],
   [11300, 11300, 11300, 11300]],
  [[11300],
   [11300, 11300, 11300, 11300],
   [11300, 11300, 11300, 11300, 11300, 11300, 11300, 57026, 60066, 28142]],
  [[11300],
   [11300, 11300, 11300, 11300],
   [11300, 11300, 11300, 11300, 11300, 11300, 11300, 9940, 9940, 28142],
   [11300, 11300, 11300, 11300, 11300, 11300, 11300, 9860, 9860, 28142, 9780, 9780, 9780, 9780, 9780, 28142, 57026, 60066, 28142, 28142]],
  [[11300],
   [11300, 11300, 11300, 11300],
   [11300, 11300, 11300, 11300, 11300, 11300, 11300, 9940, 9940, 28142],
   [11300, 11300, 11300, 11300, 11300, 11300, 11300, 9860, 9860, 28142, 14500, 14500, 14500, 9780, 9780, 28142, 14500, 14500, 28142, 28142],
   [11300, 11300, 11300, 11300, 11300, 11300, 11300, 9860, 9860, 28142, 12900, 12900, 12900, 9780, 9780, 28142, 12900, 12900, 28142, 28142, 11300, 11300, 11300, 9780, 9780, 72268, 11300, 11300, 72108, 76828, 11300, 11300, 40184, 43224, 11300]],
  [[11300],
   [11300, 11300, 11300, 11300],
   [11300, 11300, 11300, 25480, 11300, 11300, 25400, 11320, 25320, 25320],
   [11300, 11300, 11300, 25480, 11300, 11300, 25400, 11320, 25320, 25320, 14500, 14500, 25400, 20520, 25320, 25320, 14500, 25320, 25320, 28142],
   [11300, 11300, 11300, 11300, 11300, 11300, 25400, 11320, 25320, 25320, 12900, 12900, 25400, 20520, 25320, 25320, 12900, 25320, 25320, 17041, 11300, 11300, 11300, 11320, 25320, 25320, 11300, 25320, 25320, 16961, 11300, 11300, 19300, 16881, 11300],
   [11300, 11300, 11300, 25480, 11300, 11300, 25400, 11320, 25320, 25320, 12900, 12900, 25400, 20520, 25320, 25320, 12900, 25320, 25320, 17041, 11300, 11300, 25480, 11320, 25320, 25320, 11300, 25320, 25320, 16961, 11300, 25480, 25480, 16881, 11300, 11300, 11300, 25400, 11320, 25320, 25320, 11300, 25320, 25320, 16961, 11300, 25400, 25400, 16881, 11300, 11320, 25320, 25320, 16881, 11320, 19320]],
  [[11300],
   [17100, 17020, 16940, 11300],
   [17100, 17020, 16940, 11300, 17020, 16940, 11300, 16940, 11340, 16940],
   [17100, 17020, 16940, 11300, 17020, 16940, 11300, 16940, 11340, 16940, 17020, 16940, 14500, 16940, 28140, 16940, 16940, 14500, 16940, 28142],
   [11300, 17020, 16940, 11300, 17020, 16940, 11300, 16940, 11340, 16940, 17020, 16940, 12900, 16940, 28140, 16940, 16940, 12900, 16940, 25441, 11300, 16940, 11300, 16940, 11340, 16940, 16940, 11300, 16940, 25361, 11300, 11300, 27300, 25281, 11300],
   [11300, 17020, 16940, 11300, 17020, 16940, 25400, 16940, 25320, 25320, 17020, 16940, 25400, 16940, 25320, 25320, 16940, 25320, 25320, 25441, 11300, 16940, 11300, 16940, 25320, 25320, 16940, 25320, 25320, 16961, 11300, 11300, 19300, 16881, 11300, 11300, 16940, 25400, 16940, 25320, 25320, 16940, 25320, 25320, 16961, 11300, 25400, 25400, 16881, 11300, 11320, 25320, 25320, 16881, 11320, 19320],
   [17100, 17020, 16940, 11300, 17020, 16940, 11300, 16940, 11340, 16940, 17020, 16940, 12900, 16940, 28140, 16940, 16940, 12900, 16940, 25441, 17100, 16940, 11300, 16940, 11340, 16940, 16940, 11300, 16940, 25361, 17100, 11300, 17100, 25281, 11300, 17100, 16940, 11300, 16940, 25320, 25320, 16940, 25320, 25320, 25361, 17100, 11300, 17100, 16881, 11300, 17100, 25320, 25320, 16881, 12920, 17100, 17020, 16940, 11300, 16940, 11340, 16940, 16940, 11300, 16940, 25361, 17020, 11300, 17020, 25281, 11300, 17020, 9820, 17020, 25281, 9820, 17020, 16940, 11340, 16940, 25281, 11340, 16940, 27340]],
  [[16900],
   [16900, 16900, 16900, 11300],
   [16900, 16900, 16900, 11300, 16900, 16900, 11300, 9940, 9940, 28142],
   [16900, 16900, 16900, 11300, 16900, 16900, 11300, 17060, 9860, 17060, 16900, 16900, 12100, 16980, 9780, 16980, 16900, 12100, 16900, 25321],
   [16900, 16900, 16900, 11300, 16900, 16900, 11300, 17060, 9860, 17060, 16900, 16900, 12100, 16980, 9780, 16980, 16900, 12100, 16900, 25321, 16900, 16900, 11300, 16980, 9780, 16980, 16900, 11300, 16900, 25321, 16900, 11300, 16900, 19681, 11300],
   [16900, 16900, 16900, 25560, 16900, 16900, 8600, 8520, 8520, 25320, 16900, 16900, 8600, 8520, 8520, 25320, 16900, 8520, 16900, 25321, 16900, 16900, 25560, 8520, 8520, 25320, 16900, 8520, 16900, 25321, 16900, 25560, 16900, 16881, 11300, 16900, 16900, 8600, 8520, 8520, 25320, 16900, 8520, 16900, 25321, 16900, 8600, 16900, 16881, 8600, 8520, 8520, 25320, 16881, 8520, 19320],
   [16900, 16900, 16900, 11300, 16900, 16900, 11300, 16940, 11340, 16940, 16900, 16900, 12100, 16940, 12140, 16940, 16900, 12100, 16900, 25321, 16900, 16900, 11300, 16940, 11340, 16940, 16900, 11300, 16900, 25321, 16900, 11300, 16900, 25281, 11300, 16900, 16900, 25560, 8520, 8520, 25320, 16900, 8520, 16900, 25321, 16900, 25560, 16900, 16881, 11300, 8520, 8520, 25320, 16881, 8520, 19320, 16900, 16900, 11300, 16940, 11340, 16940, 16900, 11300, 16900, 25321, 16900, 11300, 16900, 25281, 11300, 17020, 25560, 17020, 25281, 9820, 17020, 16940, 11340, 16940, 25281, 11340, 16940, 27340],
   [16900, 16900, 16900, 11300, 16900, 16900, 11300, 17060, 9860, 17060, 16900, 16900, 12100, 16980, 9780, 16980, 16900, 12100, 16900, 25321, 16900, 16900, 11300, 16980, 9780, 16980, 16900, 11300, 16900, 25321, 16900, 11300, 16900, 25481, 11300, 16900, 16900, 8680, 8520, 8520, 25320, 16900, 8520, 16900, 25321, 16900, 8680, 16900, 16881, 8680, 8520, 8520, 25320, 16881, 8520, 17060, 16900, 16900, 11300, 16940, 13740, 16940, 16900, 11300, 16900, 25321, 16900, 11300, 16900, 25281, 11300, 17060, 8680, 17060, 25281, 8680, 17060, 16940, 13740, 16940, 25281, 13740, 16940, 27340, 16900, 16900, 12100, 16980, 9780, 16980, 16900, 12100, 16900, 25321, 16900, 12100, 16900, 25401, 12100, 16980, 8600, 16980, 25321, 8600, 16980, 16980, 9780, 16980, 25401, 9780, 16980, 29780, 16900, 12100, 16900, 25321, 12100, 16900, 28100, 19721]],
  [[11300],
   [11300, 11300, 11300, 25300],
   [11300, 11300, 11300, 25300, 11300, 11300, 25300, 9940, 9940, 28142],
   [11300, 11300, 11300, 25300, 11300, 11300, 25300, 9860, 25460, 25460, 12500, 12500, 25300, 9780, 25380, 25380, 12500, 25300, 25300, 16941],
   [11300, 11300, 11300, 25300, 11300, 11300, 25300, 9860, 25460, 25460, 12500, 12500, 25300, 9780, 25380, 25380, 12500, 25300, 25300, 16941, 11300, 11300, 25300, 9780, 25380, 25380, 11300, 25300, 25300, 16941, 11300, 25300, 25300, 27681, 11300],
   [11300, 11300, 11300, 25300, 11300, 11300, 25300, 11320, 25320, 25320, 12500, 12500, 25300, 12520, 25320, 25320, 12500, 25300, 25300, 16941, 11300, 11300, 25300, 11320, 25320, 25320, 11300, 25300, 25300, 16941, 11300, 25300, 25300, 16881, 11300, 11300, 11300, 25300, 11320, 25320, 25320, 11300, 25300, 25300, 16941, 11300, 25300, 25300, 16881, 11300, 11320, 25320, 25320, 16881, 11320, 19320],
   [17180, 8620, 8540, 25300, 8620, 8540, 25300, 8540, 8540, 16940, 8620, 8540, 25300, 8540, 8540, 16940, 8540, 25300, 25300, 16941, 17180, 8540, 25300, 8540, 8540, 16940, 8540, 25300, 25300, 16941, 17180, 25300, 25300, 25281, 11300, 17180, 8540, 25300, 8540, 25320, 25320, 8540, 25300, 25300, 16941, 17180, 25300, 25300, 16881, 11300, 17180, 25320, 25320, 16881, 12920, 17180, 8620, 8540, 25300, 8540, 8540, 16940, 8540, 25300, 25300, 16941, 8620, 25300, 25300, 25281, 8620, 8620, 8620, 17020, 25281, 8620, 17020, 8540, 8540, 16940, 25281, 8540, 16940, 27340],
   [16900, 16900, 16900, 25300, 16900, 16900, 25300, 17140, 25460, 25460, 16900, 16900, 25300, 16980, 25380, 16980, 16900, 25300, 16900, 25321, 16900, 16900, 25300, 16980, 25380, 16980, 16900, 25300, 16900, 25321, 16900, 25300, 16900, 19681, 11300, 16900, 16900, 25300, 8520, 8520, 25320, 16900, 25300, 16900, 25321, 16900, 25300, 16900, 16881, 11300, 8520, 8520, 25320, 16881, 8520, 17140, 16900, 16900, 25300, 8540, 8540, 16940, 16900, 25300, 16900, 25321, 16900, 25300, 16900, 25281, 11300, 17140, 25460, 25460, 25281, 9860, 17140, 8540, 8540, 16940, 25281, 8540, 16940, 25460, 16900, 16900, 25300, 16980, 25380, 16980, 16900, 25300, 16900, 25321, 16900, 25300, 16900, 25401, 12100, 16980, 25380, 16980, 25321, 8600, 16980, 16980, 25380, 16980, 16941, 9780, 16980, 25380, 16900, 25300, 16900, 25321, 12100, 16900, 25300, 19721],
   [11300, 11300, 11300, 25300, 11300, 11300, 25300, 9860, 25460, 25460, 12500, 12500, 25300, 9780, 25380, 25380, 12500, 25300, 25300, 16941, 11300, 11300, 25300, 9780, 25380, 25380, 11300, 25300, 25300, 16941, 11300, 25300, 25300, 17101, 11300, 11300, 11300, 25300, 14120, 25320, 25320, 11300, 25300, 25300, 16941, 11300, 25300, 25300, 16881, 11300, 14120, 25320, 25320, 16881, 14120, 19320, 8700, 8540, 25300, 8540, 8540, 16940, 8540, 25300, 25300, 16941, 8700, 25300, 25300, 25281, 8700, 8700, 25460, 25460, 25281, 8700, 17100, 8540, 8540, 16940, 25281, 8540, 16940, 25460, 16900, 16900, 25300, 17060, 25380, 25380, 16900, 25300, 16900, 25321, 16900, 25300, 16900, 17101, 14100, 17060, 25380, 25380, 25321, 9780, 17060, 17060, 25380, 25380, 16941, 8700, 17060, 25380, 16900, 25300, 16900, 25321, 14100, 16900, 25300, 17101, 12500, 12500, 25300, 9780, 25380, 25380, 12500, 25300, 25300, 16941, 12500, 25300, 25300, 17021, 12500, 9780, 25380, 25380, 17021, 9780, 22180, 8620, 25380, 25380, 16941, 8620, 17020, 25380, 16980, 25300, 25300, 17021, 12500, 16980, 25300, 17021, 12500, 25300, 25300, 16941, 12500, 20500, 25300, 16941, 27741]],
  [[11300],
   [11300, 11300, 11300, 11300],
   [11300, 11300, 11300, 11300, 11300, 11300, 11300, 57026, 60066, 28142],
   [11300, 11300, 11300, 11300, 11300, 11300, 11300, 9860, 9860, 28142, 9780, 9780, 9780, 9780, 9780, 28142, 57026, 60066, 28142, 28142],
   [11300, 11300, 11300, 11300, 11300, 11300, 11300, 9860, 9860, 28142, 12900, 12900, 12900, 9780, 9780, 28142, 12900, 12900, 28142, 28142, 11300, 11300, 11300, 9780, 9780, 31342, 11300, 11300, 31342, 31342, 11300, 11300, 40184, 43224, 11300],
   [11300, 11300, 11300, 25560, 11300, 11300, 25400, 11320, 25320, 25320, 12900, 12900, 25400, 20520, 25320, 25320, 12900, 25320, 25320, 28142, 11300, 11300, 25560, 11320, 25320, 25320, 11300, 25320, 25320, 16961, 11300, 25560, 25560, 16881, 11300, 11300, 11300, 25400, 11320, 25320, 25320, 11300, 25320, 25320, 16961, 11300, 25400, 25400, 16881, 11300, 11320, 25320, 25320, 16881, 11320, 19320],
   [17180, 17020, 16940, 11300, 17020, 16940, 11300, 16940, 11340, 16940, 17020, 16940, 12900, 16940, 28140, 16940, 16940, 12900, 16940, 28142, 17180, 16940, 11300, 16940, 11340, 16940, 16940, 11300, 16940, 25361, 17180, 11300, 17180, 25281, 11300, 17180, 16940, 25560, 16940, 25320, 25320, 16940, 25320, 25320, 25361, 17180, 25560, 25560, 16881, 11300, 17180, 25320, 25320, 16881, 12920, 17180, 17020, 16940, 11300, 16940, 11340, 16940, 16940, 11300, 16940, 25361, 17020, 11300, 17020, 25281, 11300, 17020, 25560, 17020, 25281, 9820, 17020, 16940, 11340, 16940, 25281, 11340, 16940, 27340],
   [16900, 16900, 16900, 11300, 16900, 16900, 11300, 9860, 9860, 28142, 16900, 16900, 12100, 16980, 9780, 16980, 16900, 12100, 16900, 25321, 16900, 16900, 11300, 16980, 9780, 16980, 16900, 11300, 16900, 25321, 16900, 11300, 16900, 25561, 11300, 16900, 16900, 25480, 8520, 8520, 25320, 16900, 8520, 16900, 25321, 16900, 25480, 16900, 16881, 8760, 8520, 8520, 25320, 16881, 8520, 19320, 16900, 16900, 11300, 16940, 29740, 16940, 16900, 11300, 16900, 25321, 16900, 11300, 16900, 25281, 11300, 8760, 25480, 25480, 25281, 8760, 17180, 16940, 29740, 16940, 25281, 15340, 16940, 27340, 16900, 16900, 12100, 16980, 9780, 16980, 16900, 12100, 16900, 25321, 16900, 12100, 16900, 25401, 12100, 16980, 8600, 16980, 25321, 8600, 16980, 16980, 9780, 16980, 25401, 9780, 16980, 31380, 16900, 12100, 16900, 25321, 12100, 16900, 28100, 19721],
   [11300, 11300, 11300, 25300, 11300, 11300, 25300, 9860, 9860, 28142, 12500, 12500, 25300, 9780, 25380, 25380, 12500, 25300, 25300, 16941, 11300, 11300, 25300, 9780, 25380, 25380, 11300, 25300, 25300, 16941, 11300, 25300, 25300, 17181, 11300, 11300, 11300, 25300, 22120, 25320, 25320, 11300, 25300, 25300, 16941, 11300, 25300, 25300, 16881, 11300, 22120, 25320, 25320, 16881, 15720, 19320, 17100, 8540, 25300, 8540, 8540, 16940, 8540, 25300, 25300, 16941, 17100, 25300, 25300, 25281, 8780, 17100, 25560, 17100, 25281, 8780, 17100, 8540, 8540, 16940, 25281, 8540, 16940, 27340, 16900, 16900, 25300, 17060, 25380, 25380, 16900, 25300, 16900, 25321, 16900, 25300, 16900, 25561, 15300, 17060, 25380, 25380, 25321, 8760, 17060, 17060, 25380, 25380, 16941, 8780, 17060, 25380, 16900, 25300, 16900, 25321, 15300, 16900, 25300, 17181, 12500, 12500, 25300, 9780, 25380, 25380, 12500, 25300, 25300, 16941, 12500, 25300, 25300, 17021, 12500, 9780, 25380, 25380, 17021, 9780, 23780, 8620, 25380, 25380, 16941, 8620, 17020, 25380, 16980, 25300, 25300, 17021, 12500, 16980, 25300, 17021, 12500, 25300, 25300, 16941, 12500, 20500, 25300, 16941, 27741],
   [11300, 11300, 11300, 11300, 11300, 11300, 11300, 57026, 60066, 28142, 9780, 9780, 9780, 9780, 9780, 28142, 57026, 60066, 28142, 28142, 11300, 11300, 11300, 9780, 9780, 29742, 11300, 11300, 29742, 29742, 11300, 11300, 31502, 31502, 11300, 11300, 11300, 25480, 22120, 25320, 25320, 11300, 25320, 25320, 28142, 11300, 25480, 25480, 16881, 11300, 22120, 25320, 25320, 16881, 9880, 19320, 17100, 16940, 11300, 16940, 29740, 16940, 16940, 11300, 16940, 29742, 17100, 11300, 17100, 25281, 11300, 17100, 25480, 25480, 25281, 11480, 17100, 16940, 29740, 16940, 25281, 9900, 16940, 27340, 16900, 16900, 13700, 9780, 9780, 28142, 16900, 13700, 16900, 25321, 16900, 13700, 16900, 25481, 13700, 8680, 25400, 25400, 25321, 8680, 22200, 17100, 9780, 17100, 25481, 9780, 17100, 28300, 16900, 13700, 16900, 25321, 13700, 16900, 29700, 19721, 14100, 14100, 25300, 9780, 9780, 29742, 14100, 25300, 25300, 16941, 14100, 25300, 25300, 17101, 14100, 9780, 25480, 25480, 17101, 9780, 20680, 17020, 8700, 17020, 16941, 8700, 17020, 29820, 16980, 25300, 25300, 25481, 14100, 16980, 25300, 17101, 14100, 25300, 25300, 16941, 14100, 22100, 25300, 16941, 27741, 89110, 88950, 93670, 57026, 60066, 28142, 57026, 60066, 28142, 28142, 89110, 93670, 29822, 29822, 95510, 22200, 25400, 25400, 26622, 93610, 22200, 17020, 29820, 17020, 28142, 93750, 17020, 29820, 22201, 25401, 26622, 25401, 93630, 89110, 90470, 22201, 17021, 29821, 28142, 17021, 93750, 88950, 93670, 17021, 29821, 57026, 60066, 28142, 28142, 61826, 57026, 60066, 57026, 60066, 28142]]]

def arr (a b c d e : Fin 10) : Fin 5 → Fin 10 := ![a,b,c,d,e]

def useCert (a b c d e : Fin 10) : Nat :=
  ((certificates.getD e.val []).getD d.val []).getD (rank3 a b c) 0

def testBucket (d e : Fin 10) : Bool :=
  (List.range (d.val+1)).all fun c =>
    (List.range (c+1)).all fun b =>
      (List.range (b+1)).all fun a =>
        decide (valid (arr ⟨a%10,by omega⟩ ⟨b%10,by omega⟩ ⟨c%10,by omega⟩ d e)
          (useCert ⟨a%10,by omega⟩ ⟨b%10,by omega⟩ ⟨c%10,by omega⟩ d e))

set_option maxHeartbeats 0 in
theorem verify00 : testBucket 0 0 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify01 : testBucket 0 1 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify11 : testBucket 1 1 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify02 : testBucket 0 2 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify12 : testBucket 1 2 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify22 : testBucket 2 2 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify03 : testBucket 0 3 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify13 : testBucket 1 3 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify23 : testBucket 2 3 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify33 : testBucket 3 3 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify04 : testBucket 0 4 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify14 : testBucket 1 4 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify24 : testBucket 2 4 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify34 : testBucket 3 4 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify44 : testBucket 4 4 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify05 : testBucket 0 5 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify15 : testBucket 1 5 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify25 : testBucket 2 5 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify35 : testBucket 3 5 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify45 : testBucket 4 5 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify55 : testBucket 5 5 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify06 : testBucket 0 6 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify16 : testBucket 1 6 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify26 : testBucket 2 6 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify36 : testBucket 3 6 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify46 : testBucket 4 6 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify56 : testBucket 5 6 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify66 : testBucket 6 6 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify07 : testBucket 0 7 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify17 : testBucket 1 7 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify27 : testBucket 2 7 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify37 : testBucket 3 7 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify47 : testBucket 4 7 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify57 : testBucket 5 7 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify67 : testBucket 6 7 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify77 : testBucket 7 7 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify08 : testBucket 0 8 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify18 : testBucket 1 8 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify28 : testBucket 2 8 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify38 : testBucket 3 8 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify48 : testBucket 4 8 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify58 : testBucket 5 8 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify68 : testBucket 6 8 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify78 : testBucket 7 8 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify88 : testBucket 8 8 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify09 : testBucket 0 9 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify19 : testBucket 1 9 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify29 : testBucket 2 9 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify39 : testBucket 3 9 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify49 : testBucket 4 9 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify59 : testBucket 5 9 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify69 : testBucket 6 9 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify79 : testBucket 7 9 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify89 : testBucket 8 9 = true := by rfl

set_option maxHeartbeats 0 in
theorem verify99 : testBucket 9 9 = true := by rfl

set_option maxHeartbeats 0 in
theorem verifiedBucket (d e : Fin 10) : d ≤ e → testBucket d e = true := by
  fin_cases e <;> fin_cases d
  · intro _; exact verify00
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro _; exact verify01
  · intro _; exact verify11
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro _; exact verify02
  · intro _; exact verify12
  · intro _; exact verify22
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro _; exact verify03
  · intro _; exact verify13
  · intro _; exact verify23
  · intro _; exact verify33
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro _; exact verify04
  · intro _; exact verify14
  · intro _; exact verify24
  · intro _; exact verify34
  · intro _; exact verify44
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro _; exact verify05
  · intro _; exact verify15
  · intro _; exact verify25
  · intro _; exact verify35
  · intro _; exact verify45
  · intro _; exact verify55
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro _; exact verify06
  · intro _; exact verify16
  · intro _; exact verify26
  · intro _; exact verify36
  · intro _; exact verify46
  · intro _; exact verify56
  · intro _; exact verify66
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro _; exact verify07
  · intro _; exact verify17
  · intro _; exact verify27
  · intro _; exact verify37
  · intro _; exact verify47
  · intro _; exact verify57
  · intro _; exact verify67
  · intro _; exact verify77
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro _; exact verify08
  · intro _; exact verify18
  · intro _; exact verify28
  · intro _; exact verify38
  · intro _; exact verify48
  · intro _; exact verify58
  · intro _; exact verify68
  · intro _; exact verify78
  · intro _; exact verify88
  · intro h; exact False.elim ((by decide : ¬ _ ) h)
  · intro _; exact verify09
  · intro _; exact verify19
  · intro _; exact verify29
  · intro _; exact verify39
  · intro _; exact verify49
  · intro _; exact verify59
  · intro _; exact verify69
  · intro _; exact verify79
  · intro _; exact verify89
  · intro _; exact verify99

theorem verified (e a b c d : Fin 10) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ e) :
    valid (arr a b c d e) (useCert a b c d e) := by
  have h := verifiedBucket d e de
  unfold testBucket at h
  rw [List.all_eq_true] at h
  have hc := h c.val (List.mem_range.mpr (by exact Nat.lt_succ_of_le cd))
  rw [List.all_eq_true] at hc
  have hb := hc b.val (List.mem_range.mpr (by exact Nat.lt_succ_of_le bc))
  rw [List.all_eq_true] at hb
  have ha := hb a.val (List.mem_range.mpr (by exact Nat.lt_succ_of_le ab))
  simpa [Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt,Nat.mod_eq_of_lt c.isLt] using of_decide_eq_true ha

theorem allForced {α : Type} (k : Fin 5 → Fin 10) (labels : Cell → α)
    (different : ∀ {a b : Cell}, a.1 = b.1 → a.2 ≠ b.2 →
      crosses (k a.1) a.2 = true → crosses (k b.1) b.2 = true → labels a ≠ labels b)
    (equal : ∀ {a b}, forced k a b → labels a = labels b) : False := by
  let σ := Tuple.sort k
  let t := k ∘ σ
  let grid (c : Cell) : Cell := (σ c.1,c.2)
  have mono : Monotone t := Tuple.monotone_sort k
  have tEq : arr (t 0) (t 1) (t 2) (t 3) (t 4) = t := by
    funext i
    fin_cases i <;> rfl
  have eqStep {a b : Cell} (h : forced t a b) : labels (grid a) = labels (grid b) := by
    rcases h with ⟨ab,uv,ha,hb,h⟩
    apply equal
    refine ⟨σ.injective.ne ab,uv,ha,hb,?_⟩
    rcases h with short | ⟨j,ja,jb,m,x,y⟩
    · exact Or.inl short
    · exact Or.inr ⟨σ j,σ.injective.ne ja,σ.injective.ne jb,m,x,y⟩
  have checked := verified (t 4) (t 0) (t 1) (t 2) (t 3)
    (mono (by decide)) (mono (by decide)) (mono (by decide)) (mono (by decide))
  rw [tEq] at checked
  obtain ⟨same,ne,ab,bc,cd⟩ := checked
  have croA := ab.2.2.1
  have croD := cd.elim (fun h => h ▸ bc.2.2.2.1) (fun h => h.2.2.2.1)
  have contradict {a d : Cell} (h : a.1 = d.1) (hn : a.2 ≠ d.2)
      (ha : crosses (t a.1) a.2 = true) (hd : crosses (t d.1) d.2 = true) :
      labels (grid a) ≠ labels (grid d) :=
    different (a := grid a) (b := grid d) (congrArg σ h) hn ha hd
  apply contradict same ne croA croD
  exact (eqStep ab).trans ((eqStep bc).trans
    (cd.elim (fun h => congrArg (labels ∘ grid) h) eqStep))

end Forced577

namespace Core577

open Forced577

theorem pattern (T : Finset (Fin 4)) (room : T.card = 2 ∨ T.card = 3) :
    ∃ k : Fin 10, (∀ v : Fin 4, crosses k v = true ↔ v ∈ T) ∧ (4 ≤ k.val ↔ T.card = 2) := by
  have check :
      ∀ T : Finset (Fin 4), T.card = 2 ∨ T.card = 3 →
        ∃ k : Fin 10, (∀ v : Fin 4, crosses k v = true ↔ v ∈ T) ∧ (4 ≤ k.val ↔ T.card = 2) := by
    decide
  exact check T room

structure Window {α : Type} [DecidableEq α] (core : Fin 4 ↪ α) (E : Fin 3 → Finset α) where
  kind : Fin 10
  outside : Fin 4 → α
  crossing : ∀ v, crosses kind v = true → ∃ i, E i = {core v,outside v} ∧ ∀ z, outside v ≠ core z
  distinct : ∀ v w, v ≠ w → crosses kind v = true → crosses kind w = true → outside v ≠ outside w
  inside : 4 ≤ kind.val → ∃ i, ∀ x ∈ E i, ∃ v : Fin 4, core v = x ∧ crosses kind v = false

noncomputable def window {α : Type} [DecidableEq α] (core : Fin 4 ↪ α) (E : Fin 3 → Finset α)
    (card : ∀ i, (E i).card = 2) (disj : Pairwise fun i j => Disjoint (E i) (E j))
    (hit : ∀ i, ∃ v, core v ∈ E i) : Nonempty (Window core E) := by
  classical
  let g (i : Fin 3) : Finset (Fin 4) := Finset.univ.filter fun v => core v ∈ E i
  have gmem (i : Fin 3) (v : Fin 4) : v ∈ g i ↔ core v ∈ E i := by simp [g]
  have control (i : Fin 3) : 1 ≤ (g i).card ∧ (g i).card ≤ 2 := by
    have maps : (g i).map core ⊆ E i := by
      intro x hx
      obtain ⟨v,h,rfl⟩ := Finset.mem_map.mp hx
      exact (gmem i v).1 h
    have top := Finset.card_le_card maps
    obtain ⟨v,hv⟩ := hit i
    have low := Finset.card_pos.mpr ⟨v,(gmem i v).2 hv⟩
    simpa [card] using And.intro low top
  have gdisj : Pairwise fun i j => Disjoint (g i) (g j) := by
    intro i j ne
    rw [Finset.disjoint_left]
    exact fun v hi hj => Finset.disjoint_left.mp (disj ne) ((gmem i v).1 hi) ((gmem j v).1 hj)
  have allCount : (g 0).card + (g 1).card + (g 2).card ≤ 4 := by
    have b : (Finset.univ.biUnion g).card ≤ (Finset.univ : Finset (Fin 4)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_biUnion (fun a _ b _ h => gdisj h)] at b
    simpa [Fin.sum_univ_three,Nat.add_assoc] using b
  let I : Finset (Fin 3) := Finset.univ.filter fun i => (g i).card = 1
  let T := I.biUnion g
  have ibounds : I.card = 2 ∨ I.card = 3 := by
    have cc : ∑ i : Fin 3, (g i).card ≤ 4 := by
      simpa [Fin.sum_univ_three,Nat.add_assoc] using allCount
    have bounds (i : Fin 3) : (g i).card = 1 ∨ (g i).card = 2 := by
      have := control i
      omega
    have expr : I.card = ∑ i : Fin 3, if (g i).card = 1 then 1 else 0 := by
      simp [I,Finset.sum_boole]
    rw [expr,Fin.sum_univ_three]
    rcases bounds 0 with h0 | h0 <;> rcases bounds 1 with h1 | h1 <;> rcases bounds 2 with h2 | h2 <;>
      simp [h0,h1,h2] at * <;> omega
  have num : T.card = I.card := by
    rw [Finset.card_biUnion (fun a _ b _ h => gdisj h)]
    calc
      _ = ∑ _i ∈ I, 1 := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
      _ = _ := by simp
  obtain ⟨k,kprop,kcard⟩ := pattern T (num ▸ ibounds)
  have witness (v : Fin 4) (hv : crosses k v = true) :
      ∃ u : α, (∃ i, (g i).card = 1 ∧ E i = {core v,u}) ∧ ∀ z, u ≠ core z := by
    obtain ⟨i,hi,v_i⟩ := Finset.mem_biUnion.mp ((kprop v).mp hv)
    have single : (g i).card = 1 := (Finset.mem_filter.mp hi).2
    have coremem := (gmem i v).mp v_i
    obtain ⟨x,y,ne,eq⟩ := Finset.card_eq_two.mp (card i)
    rw [eq,Finset.mem_insert,Finset.mem_singleton] at coremem
    have build (u : α) (co : core v ≠ u) (shape : E i = {core v,u}) :
        ∃ u : α, (∃ i, (g i).card = 1 ∧ E i = {core v,u}) ∧ ∀ z, u ≠ core z := by
      refine ⟨u,⟨i,single,shape⟩,?_⟩
      intro z zs
      have hm : z ∈ g i := (gmem i z).2 (by simp [shape,← zs])
      have v_eq := Finset.card_le_one_iff.mp single.le v_i hm
      exact co (by rw [v_eq,← zs])
    rcases coremem with hx | hy
    · exact build y (by simpa [hx] using ne) (by simpa [hx] using eq)
    · exact build x (by simpa [hy] using ne.symm) (by simpa [hy,Finset.pair_comm] using eq)
  let outside (v : Fin 4) : α :=
    if hv : crosses k v = true then (witness v hv).choose else core 0
  have pick (v : Fin 4) (hv : crosses k v = true) : outside v = (witness v hv).choose := by
    simp [outside,hv]
  refine ⟨⟨k,outside,?_,?_,?_⟩⟩
  · intro v hv
    rw [pick v hv]
    obtain ⟨⟨i,_,eq⟩,non⟩ := (witness v hv).choose_spec
    exact ⟨i,eq,non⟩
  · intro v w ne hv hw same
    rw [pick v hv,pick w hw] at same
    obtain ⟨⟨i,ci,ei⟩,vi⟩ := (witness v hv).choose_spec
    obtain ⟨⟨j,cj,ej⟩,vj⟩ := (witness w hw).choose_spec
    by_cases ij : i = j
    · subst j
      have vmem : v ∈ g i := (gmem i v).2 (by simp [ei])
      have wmem : w ∈ g i := (gmem i w).2 (by simp [ej])
      exact ne (Finset.card_le_one_iff.mp ci.le vmem wmem)
    · have hmem : (witness v hv).choose ∈ E i := by simp [ei]
      exact Finset.disjoint_left.mp (disj ij) hmem (by simp [ej,same])
  · intro high
    have tTwo := (kcard.mp high)
    have cardI : I.card = 2 := num.symm.trans tTwo
    have short : I.card < (Finset.univ : Finset (Fin 3)).card := by simp [cardI]
    obtain ⟨i,_,im⟩ := Finset.exists_mem_notMem_of_card_lt_card short
    have full : (g i).card = 2 := by
      have c := control i
      have no : (g i).card ≠ 1 := by simpa [I] using im
      omega
    have eql : (g i).map core = E i := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨v,h,rfl⟩ := Finset.mem_map.mp hx
        exact (gmem i v).1 h
      · simp [full,card]
    refine ⟨i,?_⟩
    intro u use
    rw [← eql] at use
    obtain ⟨v,vm,rfl⟩ := Finset.mem_map.mp use
    refine ⟨v,rfl,?_⟩
    by_contra! yes
    have yes' : crosses k v = true := by simpa using yes
    obtain ⟨j,jm,memj⟩ := Finset.mem_biUnion.mp ((kprop v).mp yes')
    have ne : i ≠ j := fun e => im (e ▸ jm)
    exact Finset.disjoint_left.mp (gdisj ne) vm memj

end Core577

namespace Seven577

open Forced577 Core577

def PairPacking {α : Type} [DecidableEq α] (E : Fin 7 → Fin 3 → Finset α) : Prop :=
  ∃ (colors : Fin 3 → Fin 7) (selection : Fin 3 → Fin 3),
    Function.Injective colors ∧ Pairwise (fun i j => Disjoint
      (E (colors i) (selection i)) (E (colors j) (selection j)))

theorem makePacking {α : Type} [DecidableEq α] (E : Fin 7 → Fin 3 → Finset α)
    {a b c : Fin 7} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {x y z : Fin 3} (xy : Disjoint (E a x) (E b y)) (xz : Disjoint (E a x) (E c z))
    (yz : Disjoint (E b y) (E c z)) : PairPacking E := by
  refine ⟨![a,b,c],![x,y,z],?_,?_⟩
  · intro i j eq
    fin_cases i <;> fin_cases j <;> simp [ab,ac,bc,ab.symm,ac.symm,bc.symm] at *
  · intro i j ne
    fin_cases i <;> fin_cases j <;> simp [xy,xz,yz,xy.symm,xz.symm,yz.symm] at *

theorem corePair {α : Type} [DecidableEq α] (A : Finset α) (E : Fin 3 → Finset α)
    (two : A.card = 2) (disj : Pairwise fun i j => Disjoint (E i) (E j)) :
    ∃ j, Disjoint A (E j) := by
  classical
  by_contra! notDis
  have meets (j : Fin 3) : ∃ u, u ∈ A ∧ u ∈ E j := by
    simpa [Finset.disjoint_left] using notDis j
  choose pt ha hb using meets
  have bound : (Finset.univ : Finset (Fin 3)).card ≤ A.card := by
    apply Finset.card_le_card_of_injOn pt (fun i _ => ha i)
    intro i _ j _ eq
    by_contra ne
    exact Finset.disjoint_left.mp (disj ne) (hb i) (by rw [eq]; exact hb j)
  simp [two] at bound

theorem sevenPairs {α : Type} [DecidableEq α] (E : Fin 7 → Fin 3 → Finset α)
    (two : ∀ c i, (E c i).card = 2)
    (disj : ∀ c, Pairwise fun i j => Disjoint (E c i) (E c j)) : PairPacking E := by
  classical
  by_contra bad
  obtain ⟨i,sep⟩ := corePair (E 0 0) (E 1) (two 0 0) (disj 1)
  obtain ⟨a,b,ab,hA⟩ := Finset.card_eq_two.mp (two 0 0)
  obtain ⟨c,d,cd,hB⟩ := Finset.card_eq_two.mp (two 1 i)
  rw [hA,hB] at sep
  have cross (x : α) (h : x = a ∨ x = b) (y : α) (hy : y = c ∨ y = d) : x ≠ y := by
    intro eq
    have inA : x ∈ ({a,b} : Finset α) := by simpa using h
    exact Finset.disjoint_left.mp sep inA (by simpa [eq] using hy)
  have ac := cross a (Or.inl rfl) c (Or.inl rfl)
  have ad := cross a (Or.inl rfl) d (Or.inr rfl)
  have bc := cross b (Or.inr rfl) c (Or.inl rfl)
  have bd := cross b (Or.inr rfl) d (Or.inr rfl)
  let core : Fin 4 ↪ α := ⟨![a,b,c,d],by
    intro p q h
    fin_cases p <;> fin_cases q <;> simp [ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm] at *⟩
  let color (j : Fin 5) : Fin 7 := ⟨j.val+2,by have := j.isLt; omega⟩
  have colorInj : Function.Injective color := by
    intro j k eq
    have v := congrArg Fin.val eq
    exact Fin.ext (by change j.val+2 = k.val+2 at v; omega)
  have no0 (j : Fin 5) : color j ≠ 0 := by intro h; have v := congrArg Fin.val h; change j.val+2=0 at v; omega
  have no1 (j : Fin 5) : color j ≠ 1 := by intro h; have v := congrArg Fin.val h; change j.val+2=1 at v; omega
  have hits (j : Fin 5) (z : Fin 3) : ∃ v, core v ∈ E (color j) z := by
    by_contra! absent
    have h0 : Disjoint (E 0 0) (E (color j) z) := by
      rw [hA,Finset.disjoint_left]
      intro x hx hx'
      rcases Finset.mem_insert.mp hx with rfl | e
      · exact absent 0 hx'
      · rw [Finset.mem_singleton.mp e] at hx'
        exact absent 1 hx'
    have h1 : Disjoint (E 1 i) (E (color j) z) := by
      rw [hB,Finset.disjoint_left]
      intro x hx hx'
      rcases Finset.mem_insert.mp hx with rfl | e
      · exact absent 2 hx'
      · rw [Finset.mem_singleton.mp e] at hx'
        exact absent 3 hx'
    exact bad (makePacking E (by decide) (no0 j).symm (no1 j).symm
      (by rw [hA,hB]; exact sep) h0 h1)
  let windows (j : Fin 5) : Window core (E (color j)) :=
    Classical.choice (window core (E (color j)) (two (color j)) (disj (color j)) (hits j))
  let kinds (j : Fin 5) := (windows j).kind
  let labels (a : Cell) := (windows a.1).outside a.2
  apply allForced kinds labels
  · intro p q eq ne hp hq
    rcases p with ⟨u,v⟩
    rcases q with ⟨u',w⟩
    change u = u' at eq
    subst u'
    exact (windows u).distinct v w ne hp hq
  · intro p q force
    obtain ⟨pColor,qCore,hp,hq,other⟩ := force
    by_contra non
    obtain ⟨x,xe,xo⟩ := (windows p.1).crossing p.2 hp
    obtain ⟨y,ye,yo⟩ := (windows q.1).crossing q.2 hq
    have xy : Disjoint (E (color p.1) x) (E (color q.1) y) := by
      rw [xe,ye,Finset.disjoint_left]
      intro z hz hz'
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz hz'
      rcases hz with rfl | rfl
      · rcases hz' with h | h
        · exact qCore (core.injective h)
        · exact yo _ h.symm
      · rcases hz' with h | h
        · exact xo _ h
        · exact non h
    have finish {j : Fin 7} {z : Fin 3} (jp : j ≠ color p.1) (jq : j ≠ color q.1)
        (available : ∀ w ∈ E j z, ∃ v : Fin 4, core v = w ∧ v ≠ p.2 ∧ v ≠ q.2) : False := by
      have xz : Disjoint (E (color p.1) x) (E j z) := by
        rw [xe,Finset.disjoint_left]
        intro w h1 h2
        obtain ⟨v,eq,ne,_⟩ := available w h2
        rw [← eq,Finset.mem_insert,Finset.mem_singleton] at h1
        exact h1.elim (fun h => ne (core.injective h)) (fun h => xo v h.symm)
      have yz : Disjoint (E (color q.1) y) (E j z) := by
        rw [ye,Finset.disjoint_left]
        intro w h1 h2
        obtain ⟨v,eq,_,ne⟩ := available w h2
        rw [← eq,Finset.mem_insert,Finset.mem_singleton] at h1
        exact h1.elim (fun h => ne (core.injective h)) (fun h => yo v h.symm)
      exact bad (makePacking E (colorInj.ne pColor) jp.symm jq.symm xy xz yz)
    rcases other with half | ⟨j,jp,jq,kind,m,n⟩
    · by_cases lo : p.2.val < 2
      · apply finish (j := 1) (z := i) (no1 _).symm (no1 _).symm
        intro u hu
        rw [hB,Finset.mem_insert,Finset.mem_singleton] at hu
        have other : q.2.val < 2 := by omega
        rcases hu with rfl | rfl
        · exact ⟨2,rfl,fun eq => by have := congrArg Fin.val eq; omega,fun eq => by have := congrArg Fin.val eq; omega⟩
        · exact ⟨3,rfl,fun eq => by have := congrArg Fin.val eq; omega,fun eq => by have := congrArg Fin.val eq; omega⟩
      · apply finish (j := 0) (z := 0) (no0 _).symm (no0 _).symm
        intro u hu
        rw [hA,Finset.mem_insert,Finset.mem_singleton] at hu
        have other : 2 ≤ q.2.val := by omega
        rcases hu with rfl | rfl
        · exact ⟨0,rfl,fun eq => by have := congrArg Fin.val eq; omega,fun eq => by have := congrArg Fin.val eq; omega⟩
        · exact ⟨1,rfl,fun eq => by have := congrArg Fin.val eq; omega,fun eq => by have := congrArg Fin.val eq; omega⟩
    · obtain ⟨z,need⟩ := (windows j).inside kind
      apply finish (j := color j) (z := z) (colorInj.ne jp) (colorInj.ne jq)
      intro u hu
      obtain ⟨v,eq,bit⟩ := need u hu
      refine ⟨v,eq,?_,?_⟩
      · intro h
        rw [h,m] at bit
        contradiction
      · intro h
        rw [h,n] at bit
        contradiction

end Seven577

namespace Bipartite577

abbrev allDiff {α : Type} (a b c : α) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

set_option maxHeartbeats 2000000 in
theorem tripleRepeat {α : Type} (a b c : Fin 3 → α)
    (ha : Function.Injective a) (hb : Function.Injective b) (hc : Function.Injective c)
    (bad : ∀ i j k : Fin 3, allDiff i j k → ¬ allDiff (a i) (b j) (c k)) :
    a = b ∨ a = c ∨ b = c := by
  have a01 := ha.ne (show (0 : Fin 3) ≠ 1 by decide)
  have a02 := ha.ne (show (0 : Fin 3) ≠ 2 by decide)
  have a12 := ha.ne (show (1 : Fin 3) ≠ 2 by decide)
  have b01 := hb.ne (show (0 : Fin 3) ≠ 1 by decide)
  have b02 := hb.ne (show (0 : Fin 3) ≠ 2 by decide)
  have b12 := hb.ne (show (1 : Fin 3) ≠ 2 by decide)
  have c01 := hc.ne (show (0 : Fin 3) ≠ 1 by decide)
  have c02 := hc.ne (show (0 : Fin 3) ≠ 2 by decide)
  have c12 := hc.ne (show (1 : Fin 3) ≠ 2 by decide)
  have f012 := bad 0 1 2 (by decide)
  have f021 := bad 0 2 1 (by decide)
  have f102 := bad 1 0 2 (by decide)
  have f120 := bad 1 2 0 (by decide)
  have f201 := bad 2 0 1 (by decide)
  have f210 := bad 2 1 0 (by decide)
  have ext (x y : Fin 3 → α) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 := by
    constructor
    · rintro rfl
      simp
    · intro ⟨h0,h1,h2⟩
      funext i
      fin_cases i <;> assumption
  rw [ext a b,ext a c,ext b c]
  have clause {x y z : α} (h : ¬ allDiff x y z) : x = y ∨ x = z ∨ y = z := by
    by_cases a : x = y
    · exact Or.inl a
    by_cases b : x = z
    · exact Or.inr (Or.inl b)
    by_cases c : y = z
    · exact Or.inr (Or.inr c)
    exact False.elim (h ⟨a,b,c⟩)
  have h012 := clause f012
  have h021 := clause f021
  have h102 := clause f102
  have h120 := clause f120
  have h201 := clause f201
  have h210 := clause f210
  clear f012 f021 f102 f120 f201 f210 ext
  clear bad ha hb hc
  rcases h012 with e0_0 | e0_1 | e0_2
  ·
    rcases h021 with e1_0 | e1_1 | e1_2
    ·
      exact False.elim (b12 (e0_0.symm.trans e1_0))
    ·
      rcases h102 with e2_0 | e2_1 | e2_2
      ·
        rcases h120 with e3_0 | e3_1 | e3_2
        ·
          exact False.elim (b02 (e2_0.symm.trans e3_0))
        ·
          rcases h201 with e4_0 | e4_1 | e4_2
          ·
            exact False.elim (a12 (e2_0.trans e4_0.symm))
          ·
            exact False.elim (a02 (e1_1.trans e4_1.symm))
          ·
            exact False.elim (a01 (e1_1.trans (e4_2.symm.trans e2_0.symm)))
        ·
          rcases h201 with e4_0 | e4_1 | e4_2
          ·
            exact False.elim (a12 (e2_0.trans e4_0.symm))
          ·
            exact False.elim (a02 (e1_1.trans e4_1.symm))
          ·
            exact False.elim (a01 (e1_1.trans (e4_2.symm.trans e2_0.symm)))
      ·
        rcases h120 with e3_0 | e3_1 | e3_2
        ·
          rcases h201 with e4_0 | e4_1 | e4_2
          ·
            rcases h210 with e5_0 | e5_1 | e5_2
            ·
              exact False.elim (a02 (e0_0.trans e5_0.symm))
            ·
              exact (Or.inr ∘ Or.inr) ⟨(e4_0.symm.trans e5_1),(e0_0.symm.trans e1_1),(e3_0.symm.trans e2_1)⟩
            ·
              exact False.elim (c01 (e5_2.symm.trans (e0_0.symm.trans e1_1)))
          ·
            exact False.elim (a02 (e1_1.trans e4_1.symm))
          ·
            exact False.elim (b01 (e4_2.trans (e1_1.symm.trans e0_0)))
        ·
          exact False.elim (c02 (e3_1.symm.trans e2_1))
        ·
          rcases h201 with e4_0 | e4_1 | e4_2
          ·
            rcases h210 with e5_0 | e5_1 | e5_2
            ·
              exact False.elim (a02 (e0_0.trans e5_0.symm))
            ·
              exact False.elim (b02 (e4_0.symm.trans (e5_1.trans e3_2.symm)))
            ·
              exact False.elim (b12 (e5_2.trans e3_2.symm))
          ·
            exact False.elim (a02 (e1_1.trans e4_1.symm))
          ·
            exact False.elim (b01 (e4_2.trans (e1_1.symm.trans e0_0)))
      ·
        rcases h120 with e3_0 | e3_1 | e3_2
        ·
          rcases h201 with e4_0 | e4_1 | e4_2
          ·
            rcases h210 with e5_0 | e5_1 | e5_2
            ·
              exact False.elim (a02 (e0_0.trans e5_0.symm))
            ·
              exact False.elim (c02 (e5_1.symm.trans (e4_0.trans e2_2)))
            ·
              exact False.elim (c01 (e5_2.symm.trans (e0_0.symm.trans e1_1)))
          ·
            exact False.elim (a02 (e1_1.trans e4_1.symm))
          ·
            exact False.elim (b01 (e4_2.trans (e1_1.symm.trans e0_0)))
        ·
          rcases h201 with e4_0 | e4_1 | e4_2
          ·
            rcases h210 with e5_0 | e5_1 | e5_2
            ·
              exact False.elim (a02 (e0_0.trans e5_0.symm))
            ·
              exact False.elim (a12 (e3_1.trans e5_1.symm))
            ·
              exact False.elim (a01 (e0_0.trans (e5_2.trans e3_1.symm)))
          ·
            exact False.elim (a02 (e1_1.trans e4_1.symm))
          ·
            exact False.elim (b01 (e4_2.trans (e1_1.symm.trans e0_0)))
        ·
          rcases h201 with e4_0 | e4_1 | e4_2
          ·
            rcases h210 with e5_0 | e5_1 | e5_2
            ·
              exact False.elim (a02 (e0_0.trans e5_0.symm))
            ·
              exact False.elim (b02 (e4_0.symm.trans (e5_1.trans e3_2.symm)))
            ·
              exact False.elim (b12 (e5_2.trans e3_2.symm))
          ·
            exact False.elim (a02 (e1_1.trans e4_1.symm))
          ·
            exact False.elim (b01 (e4_2.trans (e1_1.symm.trans e0_0)))
    ·
      rcases h102 with e2_0 | e2_1 | e2_2
      ·
        rcases h120 with e3_0 | e3_1 | e3_2
        ·
          exact False.elim (b02 (e2_0.symm.trans e3_0))
        ·
          rcases h201 with e4_0 | e4_1 | e4_2
          ·
            exact False.elim (a12 (e2_0.trans e4_0.symm))
          ·
            rcases h210 with e5_0 | e5_1 | e5_2
            ·
              exact False.elim (a02 (e0_0.trans e5_0.symm))
            ·
              exact False.elim (a12 (e3_1.trans e5_1.symm))
            ·
              exact False.elim (a01 (e0_0.trans (e5_2.trans e3_1.symm)))
          ·
            exact False.elim (b02 (e4_2.trans e1_2.symm))
        ·
          exact False.elim (c01 (e3_2.symm.trans e1_2))
      ·
        rcases h120 with e3_0 | e3_1 | e3_2
        ·
          exact False.elim (c12 (e1_2.symm.trans (e3_0.symm.trans e2_1)))
        ·
          exact False.elim (c02 (e3_1.symm.trans e2_1))
        ·
          exact False.elim (c01 (e3_2.symm.trans e1_2))
      ·
        rcases h120 with e3_0 | e3_1 | e3_2
        ·
          rcases h201 with e4_0 | e4_1 | e4_2
          ·
            rcases h210 with e5_0 | e5_1 | e5_2
            ·
              exact False.elim (a02 (e0_0.trans e5_0.symm))
            ·
              exact False.elim (c02 (e5_1.symm.trans (e4_0.trans e2_2)))
            ·
              exact (Or.inr ∘ Or.inl) ⟨(e0_0.trans e5_2),(e3_0.trans e1_2),(e4_0.trans e2_2)⟩
          ·
            exact False.elim (a12 (e3_0.trans (e1_2.trans e4_1.symm)))
          ·
            exact False.elim (b02 (e4_2.trans e1_2.symm))
        ·
          rcases h201 with e4_0 | e4_1 | e4_2
          ·
            rcases h210 with e5_0 | e5_1 | e5_2
            ·
              exact False.elim (a02 (e0_0.trans e5_0.symm))
            ·
              exact False.elim (a12 (e3_1.trans e5_1.symm))
            ·
              exact False.elim (a01 (e0_0.trans (e5_2.trans e3_1.symm)))
          ·
            rcases h210 with e5_0 | e5_1 | e5_2
            ·
              exact False.elim (a02 (e0_0.trans e5_0.symm))
            ·
              exact False.elim (a12 (e3_1.trans e5_1.symm))
            ·
              exact False.elim (a01 (e0_0.trans (e5_2.trans e3_1.symm)))
          ·
            exact False.elim (b02 (e4_2.trans e1_2.symm))
        ·
          exact False.elim (c01 (e3_2.symm.trans e1_2))
  ·
    rcases h021 with e1_0 | e1_1 | e1_2
    ·
      rcases h102 with e2_0 | e2_1 | e2_2
      ·
        rcases h120 with e3_0 | e3_1 | e3_2
        ·
          exact False.elim (a01 (e1_0.trans e3_0.symm))
        ·
          rcases h201 with e4_0 | e4_1 | e4_2
          ·
            exact False.elim (a12 (e2_0.trans e4_0.symm))
          ·
            rcases h210 with e5_0 | e5_1 | e5_2
            ·
              exact (Or.inr ∘ Or.inr) ⟨(e2_0.symm.trans e3_1),(e5_0.symm.trans e4_1),(e1_0.symm.trans e0_1)⟩
            ·
              exact False.elim (a12 (e3_1.trans e5_1.symm))
            ·
              exact False.elim (b01 (e2_0.symm.trans (e3_1.trans e5_2.symm)))
          ·
            exact False.elim (c01 (e3_1.symm.trans (e2_0.trans e4_2)))
        ·
          exact False.elim (c02 (e3_2.symm.trans (e1_0.symm.trans e0_1)))
      ·
        exact False.elim (a01 (e0_1.trans e2_1.symm))
      ·
        exact False.elim (b02 (e2_2.trans (e0_1.symm.trans e1_0)))
    ·
      exact False.elim (c12 (e1_1.symm.trans e0_1))
    ·
      rcases h102 with e2_0 | e2_1 | e2_2
      ·
        rcases h120 with e3_0 | e3_1 | e3_2
        ·
          exact False.elim (b02 (e2_0.symm.trans e3_0))
        ·
          rcases h201 with e4_0 | e4_1 | e4_2
          ·
            exact False.elim (a12 (e2_0.trans e4_0.symm))
          ·
            rcases h210 with e5_0 | e5_1 | e5_2
            ·
              exact False.elim (b12 (e5_0.symm.trans (e4_1.trans e1_2.symm)))
            ·
              exact False.elim (a12 (e3_1.trans e5_1.symm))
            ·
              exact False.elim (b01 (e2_0.symm.trans (e3_1.trans e5_2.symm)))
          ·
            exact False.elim (b02 (e4_2.trans e1_2.symm))
        ·
          exact False.elim (c01 (e3_2.symm.trans e1_2))
      ·
        exact False.elim (a01 (e0_1.trans e2_1.symm))
      ·
        rcases h120 with e3_0 | e3_1 | e3_2
        ·
          rcases h201 with e4_0 | e4_1 | e4_2
          ·
            exact False.elim (a02 (e0_1.trans (e2_2.symm.trans e4_0.symm)))
          ·
            exact False.elim (a12 (e3_0.trans (e1_2.trans e4_1.symm)))
          ·
            exact False.elim (a01 (e0_1.trans (e2_2.symm.trans (e4_2.trans (e1_2.symm.trans e3_0.symm)))))
        ·
          rcases h201 with e4_0 | e4_1 | e4_2
          ·
            exact False.elim (a02 (e0_1.trans (e2_2.symm.trans e4_0.symm)))
          ·
            rcases h210 with e5_0 | e5_1 | e5_2
            ·
              exact False.elim (b12 (e5_0.symm.trans (e4_1.trans e1_2.symm)))
            ·
              exact False.elim (a12 (e3_1.trans e5_1.symm))
            ·
              exact (Or.inl) ⟨(e0_1.trans e2_2.symm),(e3_1.trans e5_2.symm),(e4_1.trans e1_2.symm)⟩
          ·
            exact False.elim (b02 (e4_2.trans e1_2.symm))
        ·
          exact False.elim (c01 (e3_2.symm.trans e1_2))
  ·
    rcases h021 with e1_0 | e1_1 | e1_2
    ·
      rcases h102 with e2_0 | e2_1 | e2_2
      ·
        rcases h120 with e3_0 | e3_1 | e3_2
        ·
          exact False.elim (a01 (e1_0.trans e3_0.symm))
        ·
          rcases h201 with e4_0 | e4_1 | e4_2
          ·
            exact False.elim (a12 (e2_0.trans e4_0.symm))
          ·
            rcases h210 with e5_0 | e5_1 | e5_2
            ·
              exact False.elim (c12 (e4_1.symm.trans (e5_0.trans e0_2)))
            ·
              exact False.elim (a12 (e3_1.trans e5_1.symm))
            ·
              exact False.elim (b01 (e2_0.symm.trans (e3_1.trans e5_2.symm)))
          ·
            exact False.elim (c01 (e3_1.symm.trans (e2_0.trans e4_2)))
        ·
          rcases h201 with e4_0 | e4_1 | e4_2
          ·
            exact False.elim (a12 (e2_0.trans e4_0.symm))
          ·
            rcases h210 with e5_0 | e5_1 | e5_2
            ·
              exact False.elim (c12 (e4_1.symm.trans (e5_0.trans e0_2)))
            ·
              exact False.elim (a02 (e1_0.trans (e3_2.trans e5_1.symm)))
            ·
              exact False.elim (b12 (e5_2.trans e3_2.symm))
          ·
            rcases h210 with e5_0 | e5_1 | e5_2
            ·
              exact (Or.inr ∘ Or.inl) ⟨(e1_0.trans e3_2),(e2_0.trans e4_2),(e5_0.trans e0_2)⟩
            ·
              exact False.elim (a02 (e1_0.trans (e3_2.trans e5_1.symm)))
            ·
              exact False.elim (b12 (e5_2.trans e3_2.symm))
      ·
        rcases h120 with e3_0 | e3_1 | e3_2
        ·
          exact False.elim (a01 (e1_0.trans e3_0.symm))
        ·
          exact False.elim (c02 (e3_1.symm.trans e2_1))
        ·
          rcases h201 with e4_0 | e4_1 | e4_2
          ·
            rcases h210 with e5_0 | e5_1 | e5_2
            ·
              exact False.elim (a12 (e2_1.trans (e0_2.symm.trans e5_0.symm)))
            ·
              exact False.elim (a02 (e1_0.trans (e3_2.trans e5_1.symm)))
            ·
              exact False.elim (a01 (e1_0.trans (e3_2.trans (e5_2.symm.trans (e0_2.trans e2_1.symm)))))
          ·
            rcases h210 with e5_0 | e5_1 | e5_2
            ·
              exact False.elim (a12 (e2_1.trans (e0_2.symm.trans e5_0.symm)))
            ·
              exact False.elim (a02 (e1_0.trans (e3_2.trans e5_1.symm)))
            ·
              exact False.elim (a01 (e1_0.trans (e3_2.trans (e5_2.symm.trans (e0_2.trans e2_1.symm)))))
          ·
            rcases h210 with e5_0 | e5_1 | e5_2
            ·
              exact False.elim (a12 (e2_1.trans (e0_2.symm.trans e5_0.symm)))
            ·
              exact False.elim (a02 (e1_0.trans (e3_2.trans e5_1.symm)))
            ·
              exact False.elim (a01 (e1_0.trans (e3_2.trans (e5_2.symm.trans (e0_2.trans e2_1.symm)))))
      ·
        exact False.elim (b01 (e2_2.trans e0_2.symm))
    ·
      rcases h102 with e2_0 | e2_1 | e2_2
      ·
        rcases h120 with e3_0 | e3_1 | e3_2
        ·
          exact False.elim (b02 (e2_0.symm.trans e3_0))
        ·
          rcases h201 with e4_0 | e4_1 | e4_2
          ·
            exact False.elim (a12 (e2_0.trans e4_0.symm))
          ·
            exact False.elim (a02 (e1_1.trans e4_1.symm))
          ·
            exact False.elim (a01 (e1_1.trans (e4_2.symm.trans e2_0.symm)))
        ·
          rcases h201 with e4_0 | e4_1 | e4_2
          ·
            exact False.elim (a12 (e2_0.trans e4_0.symm))
          ·
            exact False.elim (a02 (e1_1.trans e4_1.symm))
          ·
            exact False.elim (a01 (e1_1.trans (e4_2.symm.trans e2_0.symm)))
      ·
        rcases h120 with e3_0 | e3_1 | e3_2
        ·
          exact False.elim (b12 (e0_2.trans (e2_1.symm.trans e3_0)))
        ·
          exact False.elim (c02 (e3_1.symm.trans e2_1))
        ·
          rcases h201 with e4_0 | e4_1 | e4_2
          ·
            rcases h210 with e5_0 | e5_1 | e5_2
            ·
              exact False.elim (a12 (e2_1.trans (e0_2.symm.trans e5_0.symm)))
            ·
              exact False.elim (b02 (e4_0.symm.trans (e5_1.trans e3_2.symm)))
            ·
              exact False.elim (b12 (e5_2.trans e3_2.symm))
          ·
            exact False.elim (a02 (e1_1.trans e4_1.symm))
          ·
            rcases h210 with e5_0 | e5_1 | e5_2
            ·
              exact False.elim (a12 (e2_1.trans (e0_2.symm.trans e5_0.symm)))
            ·
              exact (Or.inl) ⟨(e1_1.trans e4_2.symm),(e2_1.trans e0_2.symm),(e5_1.trans e3_2.symm)⟩
            ·
              exact False.elim (b12 (e5_2.trans e3_2.symm))
      ·
        exact False.elim (b01 (e2_2.trans e0_2.symm))
    ·
      rcases h102 with e2_0 | e2_1 | e2_2
      ·
        rcases h120 with e3_0 | e3_1 | e3_2
        ·
          exact False.elim (b02 (e2_0.symm.trans e3_0))
        ·
          rcases h201 with e4_0 | e4_1 | e4_2
          ·
            exact False.elim (a12 (e2_0.trans e4_0.symm))
          ·
            rcases h210 with e5_0 | e5_1 | e5_2
            ·
              exact False.elim (b12 (e5_0.symm.trans (e4_1.trans e1_2.symm)))
            ·
              exact False.elim (a12 (e3_1.trans e5_1.symm))
            ·
              exact False.elim (b01 (e2_0.symm.trans (e3_1.trans e5_2.symm)))
          ·
            exact False.elim (b02 (e4_2.trans e1_2.symm))
        ·
          exact False.elim (c01 (e3_2.symm.trans e1_2))
      ·
        rcases h120 with e3_0 | e3_1 | e3_2
        ·
          exact False.elim (b12 (e0_2.trans (e2_1.symm.trans e3_0)))
        ·
          exact False.elim (c02 (e3_1.symm.trans e2_1))
        ·
          exact False.elim (c01 (e3_2.symm.trans e1_2))
      ·
        exact False.elim (b01 (e2_2.trans e0_2.symm))

theorem fiveCrosses {α : Type} (f : Fin 5 → Fin 3 → α) (inj : ∀ c, Function.Injective (f c)) :
    ∃ a b c : Fin 5, ∃ i j k : Fin 3, allDiff a b c ∧ allDiff i j k ∧ allDiff (f a i) (f b j) (f c k) := by
  by_contra! bad
  have duplicated (a b c : Fin 5) (distinct : allDiff a b c) :
      f a = f b ∨ f a = f c ∨ f b = f c :=
    tripleRepeat (f a) (f b) (f c) (inj a) (inj b) (inj c)
      (fun i j k cols => bad a b c i j k distinct cols)
  have noTriple (a b c : Fin 5) (distinct : allDiff a b c) :
      f a = f b → f a = f c → False := by
    intro hb hc
    apply bad a b c 0 1 2 distinct (by decide)
    rw [← hb,← hc]
    exact ⟨(inj a).ne (by decide),(inj a).ne (by decide),(inj a).ne (by decide)⟩
  have r012 := duplicated 0 1 2 (by decide)
  have r013 := duplicated 0 1 3 (by decide)
  have r014 := duplicated 0 1 4 (by decide)
  have r023 := duplicated 0 2 3 (by decide)
  have r024 := duplicated 0 2 4 (by decide)
  have r034 := duplicated 0 3 4 (by decide)
  have r123 := duplicated 1 2 3 (by decide)
  have r124 := duplicated 1 2 4 (by decide)
  have r134 := duplicated 1 3 4 (by decide)
  have r234 := duplicated 2 3 4 (by decide)
  have t012 := noTriple 0 1 2 (by decide)
  have t013 := noTriple 0 1 3 (by decide)
  have t014 := noTriple 0 1 4 (by decide)
  have t023 := noTriple 0 2 3 (by decide)
  have t024 := noTriple 0 2 4 (by decide)
  have t034 := noTriple 0 3 4 (by decide)
  have t123 := noTriple 1 2 3 (by decide)
  have t124 := noTriple 1 2 4 (by decide)
  have t134 := noTriple 1 3 4 (by decide)
  have t234 := noTriple 2 3 4 (by decide)
  clear bad inj duplicated noTriple
  rcases r012 with e0_0 | e0_1 | e0_2
  ·
    rcases r023 with e3_0 | e3_1 | e3_2
    ·
      exact t012 e0_0 e3_0
    ·
      exact t013 e0_0 e3_1
    ·
      rcases r024 with e4_0 | e4_1 | e4_2
      ·
        exact t012 e0_0 e4_0
      ·
        exact t014 e0_0 e4_1
      ·
        exact t234 e3_2 e4_2
  ·
    rcases r013 with e1_0 | e1_1 | e1_2
    ·
      exact t012 e1_0 e0_1
    ·
      exact t023 e0_1 e1_1
    ·
      rcases r014 with e2_0 | e2_1 | e2_2
      ·
        exact t012 e2_0 e0_1
      ·
        exact t024 e0_1 e2_1
      ·
        exact t134 e1_2 e2_2
  ·
    rcases r013 with e1_0 | e1_1 | e1_2
    ·
      exact t012 e1_0 (e1_0.trans e0_2)
    ·
      rcases r014 with e2_0 | e2_1 | e2_2
      ·
        exact t012 e2_0 (e2_0.trans e0_2)
      ·
        exact t034 e1_1 e2_1
      ·
        exact t124 e0_2 e2_2
    ·
      exact t123 e0_2 e1_2

end Bipartite577

namespace Mixed577

open Bipartite577

theorem manyMatching {α : Type} (triangles : Finset (Fin 6))
    (miss : Fin 6 → Fin 3) (target : Fin 6 → α) (F : Fin 6 → Fin 3 → α)
    (mine : ∀ i ∈ triangles, F i (miss i) ≠ target i)
    (other : ∀ i ∈ triangles, ∀ j, j ≠ i → F j (miss i) = target i)
    (shared : ∀ i ∈ triangles, ∀ j ∈ triangles, miss i ≠ miss j → target i = target j)
    (matching : ∀ j ∉ triangles, Function.Injective (F j)) :
    ∃ a b c : Fin 6, ∃ i j k : Fin 3, allDiff a b c ∧ allDiff i j k ∧ allDiff (F a i) (F b j) (F c k) := by
  classical
  have missInj : (triangles : Set (Fin 6)).InjOn miss := by
    intro i hi j hj eq
    by_contra ij
    have room : ({i,j} : Finset (Fin 6)).card < (Finset.univ : Finset (Fin 6)).card := by
      simp [ij]
    obtain ⟨r,_,hr⟩ := Finset.exists_mem_notMem_of_card_lt_card room
    have ria : r ≠ i := by intro e; exact hr (by simp [e])
    have rib : r ≠ j := by intro e; exact hr (by simp [e])
    have left := other i hi r ria
    have right := other j hj r rib
    rw [eq,right] at left
    apply mine i hi
    rw [eq]
    exact (other j hj i ij).trans left
  have c3 : triangles.card ≤ 3 := by
    simpa using Finset.card_le_card_of_injOn miss (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) missInj
  have room : triangles.card < (Finset.univ : Finset (Fin 6)).card := by simp; omega
  obtain ⟨r,_,hr⟩ := Finset.exists_mem_notMem_of_card_lt_card room
  have c1 : triangles.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro i j hi hj
    by_contra ij
    have diff : miss i ≠ miss j := fun eq => ij (missInj hi hj eq)
    have ri : r ≠ i := fun e => hr (e ▸ hi)
    have rj : r ≠ j := fun e => hr (e ▸ hj)
    exact diff (matching r hr ((other i hi r ri).trans
      ((shared i hi j hj diff).trans (other j hj r rj).symm)))
  let available := (Finset.univ : Finset (Fin 6)) \ triangles
  have wide : 5 ≤ available.card := by
    have eq : available.card = 6 - triangles.card := by
      simp [available,Finset.card_sdiff_of_subset (Finset.subset_univ triangles)]
    omega
  let idx := available.orderEmbOfCardLe wide
  have use (j : Fin 5) : idx j ∉ triangles :=
    (Finset.mem_sdiff.mp (available.orderEmbOfCardLe_mem wide j)).2
  obtain ⟨a,b,c,i,j,k,⟨ab,ac,bc⟩,cl,rr⟩ := fiveCrosses (fun j => F (idx j))
    (fun j => matching _ (use j))
  exact ⟨idx a,idx b,idx c,i,j,k,⟨idx.injective.ne ab,idx.injective.ne ac,idx.injective.ne bc⟩,cl,rr⟩

end Mixed577

namespace Relative577

open Upper577 Lower577 Packing577 Blocks577

theorem singletonEdge {α : Type} [DecidableEq α] (A : Finset α) (P : Finset α) (pc : P.card = 2)
    {a : α} (ha : a ∈ A) (hp : a ∈ P) (one : ∀ x ∈ P, x ∈ A → x = a) :
    ∃ u, P = {a,u} ∧ u ∉ A := by
  obtain ⟨b,c,ne,eq⟩ := Finset.card_eq_two.mp pc
  have mem : a = b ∨ a = c := by simpa [eq] using hp
  rcases mem with h | h
  · refine ⟨c,by rwa [h],?_⟩
    intro hc
    exact ne.symm ((one c (by simp [eq]) hc).trans h)
  · refine ⟨b,by simpa [h,Finset.pair_comm] using eq,?_⟩
    intro hb
    exact ne ((one b (by simp [eq]) hb).trans h)

theorem matchWindow {α : Type} [DecidableEq α] (core : Fin 3 ↪ α) (E : Fin 3 → Finset α)
    (size : ∀ j, (E j).card = 2) (dis : Pairwise fun j k => Disjoint (E j) (E k))
    (hit : ∀ j, ∃ i, core i ∈ E j) :
    ∃ out : Fin 3 → α, Function.Injective out ∧
      ∀ i, (∀ k, out i ≠ core k) ∧ ∃ j, E j = {core i,out i} := by
  classical
  choose first first_mem using hit
  have inj : Function.Injective first := by
    intro i j eq
    by_contra ne
    exact Finset.disjoint_left.mp (dis ne) (first_mem i) (by rw [eq]; exact first_mem j)
  have bij := Finite.injective_iff_bijective.mp inj
  let e := Equiv.ofBijective first bij
  let A := Finset.univ.map core
  have each (i : Fin 3) : ∃ x, E (e.symm i) = {core i,x} ∧ x ∉ A := by
    apply singletonEdge A _ (size _) (by simp [A])
    · have h := first_mem (e.symm i)
      change core (e (e.symm i)) ∈ E (e.symm i) at h
      simpa using h
    · intro x hx xa
      obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp xa
      by_contra ne
      have different : e.symm i ≠ e.symm k := e.symm.injective.ne (fun h => ne (congrArg core h.symm))
      have q := first_mem (e.symm k)
      change core (e (e.symm k)) ∈ E (e.symm k) at q
      simp only [Equiv.apply_symm_apply] at q
      exact Finset.disjoint_left.mp (dis different) hx q
  choose out shape absent using each
  refine ⟨out,?_,?_⟩
  · intro i j eq
    by_contra ne
    have sep := Finset.disjoint_left.mp (dis (e.symm.injective.ne ne))
    exact sep (show out i ∈ E (e.symm i) by simp [shape]) (by simp [shape,eq])
  · intro i
    refine ⟨?_,e.symm i,shape i⟩
    intro k eq
    exact absent i (by simp [A,eq])

theorem triangleLayout {α : Type} [DecidableEq α] (core : Fin 3 ↪ α)
    (T Q P : Finset α)
    (Tcard : T.card = 3) (Qcard : Q.card = 2)
    (TQ : Disjoint T Q) (Pcore : Disjoint P (Finset.univ.map core))
    (meetP : ¬Disjoint T P)
    (meetQ : ¬Disjoint Q (Finset.univ.map core))
    (hitsCorePairs : ∀ i j : Fin 3, i ≠ j → core i ∈ T ∨ core j ∈ T) :
    ∃ (miss : Fin 3) (z w : α),
      (∀ i, core i ∈ T ↔ i ≠ miss) ∧
      (∀ x ∈ T, x = z ∨ ∃ i, core i = x) ∧
      z ∈ T ∧ (∀ i, z ≠ core i) ∧ w ≠ z ∧ (∀ i, w ≠ core i) ∧ Q = {core miss,w} := by
  classical
  let A := Finset.univ.map core
  obtain ⟨z,hzT,hzP⟩ : ∃ z, z ∈ T ∧ z ∈ P := by
    simpa [Finset.disjoint_left] using meetP
  have zn : z ∉ A := Finset.disjoint_left.mp Pcore hzP
  let M := Finset.univ.filter fun i : Fin 3 => core i ∉ T
  have small : M.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro i j hi hj
    by_contra ne
    exact (hitsCorePairs i j ne).elim (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have existsMissing : M.Nonempty := by
    by_contra! none
    have inc : insert z A ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact hzT
      · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
        by_contra ni
        have mem : i ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ni⟩
        rw [none] at mem
        simpa using mem
    have cards := Finset.card_le_card inc
    have Ac : A.card = 3 := by simp [A]
    rw [Finset.card_insert_of_notMem zn,Ac,Tcard] at cards
    omega
  obtain ⟨miss,hm⟩ := existsMissing
  have tm (i : Fin 3) : core i ∈ T ↔ i ≠ miss := by
    constructor
    · intro h e
      exact (Finset.mem_filter.mp hm).2 (e ▸ h)
    · intro ne
      by_contra notT
      exact ne (Finset.card_le_one_iff.mp small (Finset.mem_filter.mpr ⟨Finset.mem_univ _,notT⟩) hm)
  let rest := (Finset.univ.erase miss).map core
  have rest_sub : insert z rest ⊆ T := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hzT
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hu
      exact (tm i).mpr (Finset.mem_erase.mp hi).1
  have rest_card : rest.card = 2 := by
    simp [rest,Finset.card_erase_of_mem (Finset.mem_univ miss)]
  have zrest : z ∉ rest := by
    intro h
    obtain ⟨i,hi,eq⟩ := Finset.mem_map.mp h
    exact zn (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩)
  have complete : insert z rest = T := Finset.eq_of_subset_of_card_le rest_sub
    (by rw [Finset.card_insert_of_notMem zrest,rest_card,Tcard])
  have everyone (x : α) (hx : x ∈ T) : x = z ∨ ∃ i, core i = x := by
    rw [← complete] at hx
    rcases Finset.mem_insert.mp hx with e | hx
    · exact Or.inl e
    · obtain ⟨i,_,eq⟩ := Finset.mem_map.mp hx
      exact Or.inr ⟨i,eq⟩
  obtain ⟨i,hxQ⟩ : ∃ i : Fin 3, core i ∈ Q := by
    simpa [Finset.disjoint_left] using meetQ
  have same : i = miss := by
    by_contra ne
    exact Finset.disjoint_left.mp TQ ((tm i).2 ne) hxQ
  subst i
  obtain ⟨w,qw,non⟩ := singletonEdge A Q Qcard (a := core miss) (by simp [A]) hxQ (by
    intro y yQ yA
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp yA
    by_contra ne
    exact Finset.disjoint_left.mp TQ ((tm j).2 (fun e => ne (congrArg core e))) yQ)
  refine ⟨miss,z,w,tm,everyone,hzT,?_,?_,?_,qw⟩
  · intro j e
    exact zn (by simp [A,e])
  · intro e
    exact Finset.disjoint_left.mp TQ hzT (by simp [qw,e])
  · intro j e
    exact non (by simp [A,e])

end Relative577

namespace Finish577

open Upper577 Lower577 Packing577 Blocks577 Seven577 Relative577 Mixed577 Bipartite577

structure MatchConfig {q : Nat} (C : Coll q) (j : Fin q) where
  blocks : Fin 3 → Coll q
  size : ∀ i, (blocks i).card = 2
  mono : ∀ i, Mono j C (blocks i)
  separate : Pairwise fun i k => Disjoint (blocks i) (blocks k)

structure TriConfig {q : Nat} (C : Coll q) (j : Fin q) where
  triple : Coll q
  pair : Coll q
  tripleSize : triple.card = 3
  pairSize : pair.card = 2
  tripleMono : Mono j C triple
  pairMono : Mono j C pair
  separate : Disjoint triple pair

theorem configurations {q : Nat} (lo : 7 ≤ q) (C : Coll q) (cv : Covers C)
    (size : C.card = q+3) (j : Fin q) :
    Nonempty (MatchConfig C j) ∨ Nonempty (TriConfig C j) := by
  classical
  rcases fiberShapes C size j with ⟨a,big⟩ | ⟨a,b,ne,ha,hb⟩ | ⟨idx,large⟩
  · exact (strictFour lo C cv size.le j _ ⟨a,le_rfl⟩ big).elim
  · obtain ⟨T,Ts,Tc⟩ := Finset.exists_subset_card_eq ha
    obtain ⟨P,Ps,Pc⟩ := Finset.exists_subset_card_eq hb
    exact Or.inr ⟨⟨T,P,Tc,Pc,⟨a,Ts⟩,⟨b,Ps⟩,
      (hitDisj C j ne).mono Ts Ps⟩⟩
  · have h (i : Fin 3) := Finset.exists_subset_card_eq (large i)
    choose P hs hc using h
    exact Or.inl ⟨⟨P,hc,fun i => ⟨idx i,hs i⟩,
      fun i k ne => (hitDisj C j (idx.injective.ne ne)).mono (hs i) (hs k)⟩⟩

theorem twoBlockHit {q : Nat} (lo : 7 ≤ q) (C : Coll q) (cv : Covers C)
    (size : C.card = q+3) {j k : Fin q} (ne : j ≠ k)
    {T P : Coll q} (Tm : Mono j C T) (Pm : Mono k C P)
    (Tc : T.card = 3) (Pc : P.card = 2) : ¬Disjoint T P := by
  intro sep
  exact pairedBlocks lo C cv size.le j k ne T P Tm Pm sep (by rw [Tc,Pc])

theorem edgeOfMono {q : Nat} (C : Coll q) (j : Fin q) (P : Coll q)
    (m : Mono j C P) {u v : Word q} (hu : u ∈ P) (hv : v ∈ P) (ne : u ≠ v) :
    HasPair C j u v := by
  obtain ⟨a,inc⟩ := m
  have hu := Finset.mem_filter.mp (inc hu)
  have hv := Finset.mem_filter.mp (inc hv)
  exact ⟨ne,hu.1,hv.1,hu.2.trans hv.2.symm⟩

theorem fromThree {q : Nat} (lo : 7 ≤ q) (C : Coll q) (cv : Covers C) (cap : C.card ≤ q+3)
    (color : Fin 3 → Fin q) (injective : Function.Injective color)
    (pick : Fin 3 → Fin 3) (cfg : ∀ j, MatchConfig C j)
    (sep : Pairwise fun i j => Disjoint
      ((cfg (color i)).blocks (pick i)) ((cfg (color j)).blocks (pick j))) : False := by
  exact pack (by omega) C cv cap ⟨color,injective⟩
    (fun i => (cfg (color i)).blocks (pick i)) (fun i => (cfg (color i)).mono (pick i)) sep
    (by simp [MatchConfig.size])

structure View {q : Nat} (C : Coll q) (j : Fin q) (core : Fin 3 ↪ Word q) where
  label : Fin 3 → Word q
  cross : ∀ i, HasPair C j (core i) (label i)
  out : ∀ i k, label i ≠ core k
  tag : Option (Fin 3 × Word q)
  noneInj : tag = none → Function.Injective label
  tagged : ∀ m z, tag = some (m,z) →
    (label m ≠ z) ∧ (∀ i, i ≠ m → label i = z) ∧
      ∃ B : Coll q, Mono j C B ∧ B.card = 3 ∧
        (∀ i, core i ∈ B ↔ i ≠ m) ∧ (∀ u ∈ B, u = z ∨ ∃ i, core i = u)

theorem viewConfig {q : Nat} (lo : 7 ≤ q) (C : Coll q) (cv : Covers C)
    (size : C.card = q+3) {base j : Fin q} (jne : j ≠ base) (A : TriConfig C base)
    (core : Fin 3 ↪ Word q) (eq : Finset.univ.map core = A.triple) :
    Nonempty (View C j core) := by
  classical
  have hitCore (P : Coll q) (m : Mono j C P) (two : P.card = 2) :
      ¬Disjoint P (Finset.univ.map core) := by
    rw [eq]
    exact fun d => twoBlockHit lo C cv size jne.symm A.tripleMono m A.tripleSize two d.symm
  rcases configurations lo C cv size j with withM | withB
  · obtain ⟨M⟩ := withM
    have hit (k : Fin 3) : ∃ i, core i ∈ M.blocks k := by
      simpa [Finset.disjoint_left] using hitCore _ (M.mono k) (M.size k)
    obtain ⟨out,inj,cross⟩ := matchWindow core M.blocks M.size M.separate hit
    refine ⟨⟨out,?_,fun i => (cross i).1,none,fun _ => inj,?_⟩⟩
    · intro i
      obtain ⟨_,k,shape⟩ := cross i
      apply edgeOfMono C j _ (M.mono k)
      · simp [shape]
      · simp [shape]
      · exact ((cross i).1 i).symm
    · intro m z h
      contradiction
  · obtain ⟨B⟩ := withB
    have meetsP := twoBlockHit lo C cv size jne B.tripleMono A.pairMono B.tripleSize A.pairSize
    have hit2 (i k : Fin 3) (h : i ≠ k) : core i ∈ B.triple ∨ core k ∈ B.triple := by
      let T : Coll q := {core i,core k}
      have sub : T ⊆ A.triple := by
        rw [← eq]
        intro x hx
        simp only [T,Finset.mem_insert,Finset.mem_singleton] at hx
        obtain rfl | rfl := hx <;> simp
      have htwo : T.card = 2 := by simp [T,core.injective.ne h]
      have notD := twoBlockHit lo C cv size jne B.tripleMono (monoSubset A.tripleMono sub)
        B.tripleSize htwo
      rw [Finset.disjoint_left] at notD
      push Not at notD
      obtain ⟨u,hu,hT⟩ := notD
      simp only [T,Finset.mem_insert,Finset.mem_singleton] at hT
      exact hT.elim (fun e => Or.inl (e ▸ hu)) (fun e => Or.inr (e ▸ hu))
    obtain ⟨miss,z,w,hit,slots,zm,zout,opposite,wout,pairEq⟩ :=
      triangleLayout core B.triple B.pair A.pair B.tripleSize B.pairSize B.separate
        (by rw [eq]; exact A.separate.symm) meetsP (hitCore _ B.pairMono B.pairSize) hit2
    let label (i : Fin 3) := if i = miss then w else z
    have cross (i : Fin 3) : HasPair C j (core i) (label i) := by
      by_cases mi : i = miss
      · subst i
        simp only [label,ite_eq_left rfl]
        exact edgeOfMono C j B.pair B.pairMono (by simp [pairEq]) (by simp [pairEq]) (wout miss).symm
      · simp only [label,ite_eq_right mi]
        exact edgeOfMono C j B.triple B.tripleMono ((hit i).2 mi) zm (zout i).symm
    have outside (i k : Fin 3) : label i ≠ core k := by
      unfold label
      split
      · exact wout k
      · exact zout k
    refine ⟨⟨label,cross,outside,some (miss,z),?_,?_⟩⟩
    · intro h
      contradiction
    · intro m y tag
      simp only [Option.some.injEq,Prod.mk.injEq] at tag
      rcases tag with ⟨rfl,rfl⟩
      refine ⟨by simp [label,opposite],fun i h => by simp [label,h],B.triple,
        B.tripleMono,B.tripleSize,hit,slots⟩

theorem lowerExact {q : Nat} (lo : 7 ≤ q) (C : Coll q) (cv : Covers C) :
    q+4 ≤ C.card := by
  classical
  by_contra! cap
  obtain ⟨D,inc,sz⟩ := pad lo C (by omega)
  have dv := coverMono C D inc cv
  by_cases all : ∀ j : Fin q, Nonempty (MatchConfig D j)
  · let emb (c : Fin 7) := Fin.castLE lo c
    have inj : Function.Injective emb := fun _ _ eq => Fin.ext (congrArg (fun j : Fin q => j.val) eq)
    let cfg (j : Fin q) : MatchConfig D j := Classical.choice (all j)
    let E (c : Fin 7) := (cfg (emb c)).blocks
    obtain ⟨cols,pick,cinj,sep⟩ := sevenPairs E (fun c i => (cfg (emb c)).size i)
      (fun c => (cfg (emb c)).separate)
    exact fromThree lo D dv sz.le (emb ∘ cols) (inj.comp cinj) pick cfg sep
  · push Not at all
    obtain ⟨base,notMatch⟩ := all
    obtain ⟨A⟩ := (configurations lo D dv sz base).resolve_left (fun h => notMatch.false h.some)
    let er := (Finset.univ : Finset (Fin q)).erase base
    have enough : 6 ≤ er.card := by simp [er]; omega
    let cols := er.orderEmbOfCardLe enough
    have avoids (i : Fin 6) : cols i ≠ base := (Finset.mem_erase.mp (er.orderEmbOfCardLe_mem enough i)).1
    let eqCore := A.triple.equivFinOfCardEq A.tripleSize
    let core : Fin 3 ↪ Word q := eqCore.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    have coreEq : Finset.univ.map core = A.triple := by
      ext x
      constructor
      · intro h
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
        exact (eqCore.symm i).property
      · intro h
        refine Finset.mem_map.mpr ⟨eqCore ⟨x,h⟩,Finset.mem_univ _,?_⟩
        exact congrArg Subtype.val (eqCore.symm_apply_apply ⟨x,h⟩)
    let V (i : Fin 6) := Classical.choice (viewConfig lo D dv sz (avoids i) A core coreEq)
    let triangles := Finset.univ.filter fun i : Fin 6 => (V i).tag.isSome
    let info (i : Fin 6) : Fin 3 × Word q := (V i).tag.getD (0,core 0)
    let miss (i : Fin 6) := (info i).1
    let target (i : Fin 6) := (info i).2
    let labels (i : Fin 6) := (V i).label
    have tag (i : Fin 6) (hi : i ∈ triangles) : (V i).tag = some (miss i,target i) := by
      have present := (Finset.mem_filter.mp hi).2
      dsimp [miss,target,info]
      cases h : (V i).tag with
      | none => simp [h] at present
      | some p => simp [h]
    have mine (i : Fin 6) (hi : i ∈ triangles) : labels i (miss i) ≠ target i :=
      ((V i).tagged _ _ (tag i hi)).1
    have same (i : Fin 6) (hi : i ∈ triangles) (j : Fin 6) (ji : j ≠ i) :
        labels j (miss i) = target i := by
      by_contra different
      obtain ⟨_,_,B,Bm,Bc,Bhit,Bshape⟩ := (V i).tagged _ _ (tag i hi)
      let pair : Coll q := {core (miss i),labels j (miss i)}
      have no := twoBlockHit lo D dv sz (cols.injective.ne ji.symm) Bm
        (pairMono ((V j).cross (miss i))) Bc (by simp [pair,((V j).out (miss i) (miss i)).symm])
      apply no
      rw [Finset.disjoint_left]
      intro u bu pu
      simp only [pair,Finset.mem_insert,Finset.mem_singleton] at pu
      rcases pu with rfl | rfl
      · exact (Bhit (miss i)).1 bu rfl
      · rcases Bshape _ bu with h | ⟨k,h⟩
        · exact different h
        · exact (V j).out _ _ h.symm
    have share (i : Fin 6) (hi : i ∈ triangles) (j : Fin 6) (hj : j ∈ triangles)
        (ne : miss i ≠ miss j) : target i = target j := by
      have col : j ≠ i := fun h => ne (congrArg miss h.symm)
      exact (same i hi j col).symm.trans (((V j).tagged _ _ (tag j hj)).2.1 _ ne)
    have matching (j : Fin 6) (hj : j ∉ triangles) : Function.Injective (labels j) := by
      apply (V j).noneInj
      cases eq : (V j).tag with
      | none => rfl
      | some p => exact False.elim (hj (by simp [triangles,eq]))
    obtain ⟨a,b,c,i,j,k,⟨ab,ac,bc⟩,⟨ij,ik,jk⟩,⟨u,v,w⟩⟩ :=
      manyMatching triangles miss target labels mine same share matching
    have apart {s t : Fin 6} {x y : Fin 3} (ne : x ≠ y) (hne : labels s x ≠ labels t y) :
        Disjoint ({core x,labels s x} : Coll q) {core y,labels t y} := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl
      · exact h2.elim (core.injective.ne ne) (fun e => (V t).out _ _ e.symm)
      · exact h2.elim ((V s).out _ _) hne
    let color : Fin 3 → Fin q := ![cols a,cols b,cols c]
    let left : Fin 3 → Word q := ![core i,core j,core k]
    let right : Fin 3 → Word q := ![labels a i,labels b j,labels c k]
    apply threePairs lo D dv sz.le color ?_ left right ?_ ?_
    · have ab' := cols.injective.ne ab
      have ac' := cols.injective.ne ac
      have bc' := cols.injective.ne bc
      intro s t h
      fin_cases s <;> fin_cases t <;> simp [color,ab',ac',bc',ab'.symm,ac'.symm,bc'.symm] at *
    · intro s
      fin_cases s
      · exact (V a).cross i
      · exact (V b).cross j
      · exact (V c).cross k
    · have dij := apart ij u
      have dik := apart ik v
      have djk := apart jk w
      intro s t h
      fin_cases s <;> fin_cases t <;> simp [left,right,dij,dik,djk,dij.symm,dik.symm,djk.symm] at *

end Finish577

end PEqualNP.Outside.L_lib_577

theorem PEqualNP.Outside.L_lib_577 : (
  ∀ q : Nat, 7 ≤ q →
    let W := Fin q → Fin q
    let covers := fun (C : Finset W) => ∀ x : W, ∃ y ∈ C, ∀ j, x j ≠ y j
    (∀ C : Finset W, covers C → q+4 ≤ C.card) ∧
    (∀ d : Nat, 0 < d → q ≤ Nat.choose (2*d-1) (d-1) →
      ∃ C : Finset W, covers C ∧ C.card ≤ q-2+2*d) ∧
    (q ≤ 10 → ∃ C : Finset W, covers C ∧ C.card = q+4)
  ) := by
  intro q lo
  dsimp only
  refine ⟨fun C cov => PEqualNP.Outside.L_lib_577.Finish577.lowerExact lo C cov, ?_, ?_⟩
  · intro d pos enough
    exact PEqualNP.Outside.L_lib_577.Upper577.coverBound q d (by omega) pos enough
  · intro limit
    have enough : q ≤ Nat.choose (2*3-1) (3-1) := by
      change q ≤ 10
      exact limit
    obtain ⟨C,cv,bound⟩ := PEqualNP.Outside.L_lib_577.Upper577.coverBound q 3 (by omega) (by decide) enough
    have loC := PEqualNP.Outside.L_lib_577.Finish577.lowerExact lo C cv
    exact ⟨C,cv,by omega⟩
