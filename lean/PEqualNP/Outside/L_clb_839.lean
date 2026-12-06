import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_839_aux

open Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def reaches (N : V → Finset V) (U : Finset V) (x y : V) : Prop :=
  ∀ Q : V → Prop, Q x → (∀ a b, a ∈ U → b ∈ U → b ∈ N a → Q a → Q b) → Q y

theorem rrefl (N : V → Finset V) (U : Finset V) (x : V) : reaches N U x x :=
  fun _ hx _ => hx

theorem rtrans {N : V → Finset V} {U : Finset V} {a b c : V}
    (h : reaches N U a b) (k : reaches N U b c) : reaches N U a c :=
  fun Q ha step => k Q (h Q ha step) step

theorem redge {N : V → Finset V} {U : Finset V} {a b : V}
    (ha : a ∈ U) (hb : b ∈ U) (e : b ∈ N a) : reaches N U a b :=
  fun _ h s => s a b ha hb e h

theorem rmono {N : V → Finset V} {U Z : Finset V} {a b : V}
    (sub : U ⊆ Z) (h : reaches N U a b) : reaches N Z a b :=
  fun Q ha step => h Q ha (fun i j hi hj => step i j (sub hi) (sub hj))

theorem rsymm {N : V → Finset V} (sym : ∀ a b, b ∈ N a → a ∈ N b)
    {U : Finset V} {x y : V} (h : reaches N U x y) : reaches N U y x :=
  h (fun z => reaches N U z x) (rrefl _ _ _)
    (fun a b ha hb e hr => rtrans (redge hb ha (sym a b e)) hr)

def part (N : V → Finset V) (U : Finset V) (x : V) : Finset V := by
  classical
  exact univ.filter (reaches N U x)

theorem mem_part {N : V → Finset V} {U : Finset V} {x y : V} :
    y ∈ part N U x ↔ reaches N U x y := by classical simp [part]

theorem mem_own (N : V → Finset V) (U : Finset V) (x : V) : x ∈ part N U x :=
  mem_part.mpr (rrefl _ _ _)

theorem same_part {N : V → Finset V} (sym : ∀ a b, b ∈ N a → a ∈ N b)
    {U : Finset V} {x y : V} (h : reaches N U x y) : part N U x = part N U y := by
  ext b
  simp only [mem_part]
  exact ⟨rtrans (rsymm sym h), rtrans h⟩

def core (N : V → Finset V) (x : V) (S : Finset V) : Prop :=
  x ∈ S ∧ ∀ z ∈ S, reaches N S x z

theorem part_core (N : V → Finset V) (U : Finset V) (x : V) : core N x (part N U x) := by
  refine ⟨mem_own _ _ _, ?_⟩
  intro z hz
  have h := mem_part.mp hz
  apply (h (fun t => reaches N U x t ∧ reaches N (part N U x) x t) ⟨rrefl _ _ _, rrefl _ _ _⟩ ?_).2
  intro a b ha hb he hpair
  have rb := rtrans hpair.1 (redge ha hb he)
  exact ⟨rb,rtrans hpair.2 (redge (mem_part.mpr hpair.1) (mem_part.mpr rb) he)⟩

theorem part_small (N : V → Finset V) (U : Finset V) (x : V) :
    (part N U x).card ≤ U.card + 1 := by
  classical
  have sub : part N U x ⊆ insert x U := by
    intro y hy
    exact (mem_part.mp hy) (fun z => z ∈ insert x U) (mem_insert_self _ _) (fun _ _ _ hb _ _ => mem_insert_of_mem hb)
  exact (card_le_card sub).trans (card_insert_le _ _)

def zone (N : V → Finset V) (S : Finset V) := S.biUnion N

theorem mem_zone {N : V → Finset V} {S : Finset V} {x y : V}
    (hx : x ∈ S) (hy : y ∈ N x) : y ∈ zone N S := mem_biUnion.mpr ⟨x,hx,hy⟩

theorem zone_card (N : V → Finset V) (D : ℕ) (hn : ∀ x, (N x).card ≤ D) (S : Finset V) :
    (zone N S).card ≤ S.card * D := by
  classical
  calc
    _ ≤ ∑ a ∈ S, (N a).card := card_biUnion_le
    _ ≤ ∑ _a ∈ S, D := sum_le_sum fun x _ => hn x
    _ = _ := by simp

theorem recover {N : V → Finset V} {x : V} {S H : Finset V}
    (hc : core N x S) (hd : Disjoint H (zone N S)) :
    part N (S ∪ H) x = S := by
  classical
  ext y
  rw [mem_part]
  constructor
  · intro h
    apply h (fun t => t ∈ S) hc.1
    intro a b _ hb edge ha
    rcases mem_union.mp hb with hs|hh
    · exact hs
    · exact False.elim (Finset.disjoint_left.mp hd hh (mem_zone ha edge))
  · intro hy
    exact rmono (fun _ h => mem_union_left _ h) (hc.2 y hy)

def catalog (N : V → Finset V) (k : ℕ) (x : V) : Finset (Finset V) := by
  classical
  exact univ.filter fun S => core N x S ∧ S.card ≤ k

theorem in_catalog (N : V → Finset V) (U : Finset V) (x : V) (k : ℕ) (hk : U.card+1≤k) :
    part N U x ∈ catalog N k x := by
  classical
  simpa [catalog] using And.intro (part_core N U x) ((part_small N U x).trans hk)

def encs (N : V → Finset V) (S : Finset V) : Finset (Finset V) :=
  ((univ \ zone N S).powerset).image (S ∪ ·)

theorem decoded {N : V → Finset V} {S U : Finset V} {x : V} (hc : core N x S)
    (h : U ∈ encs N S) : part N U x = S := by
  classical
  obtain ⟨H,hH,rfl⟩ := mem_image.mp h
  exact recover hc (Finset.disjoint_left.mpr fun z hz he => (mem_sdiff.mp ((mem_powerset.mp hH) hz)).2 he)

theorem enc_count (N : V → Finset V) (S : Finset V) (self : ∀ x, x ∈ N x) :
    (encs N S).card = 2 ^ (Fintype.card V - (zone N S).card) := by
  classical
  have sub : S ⊆ zone N S := fun x hx => mem_zone hx (self x)
  have inj : Set.InjOn (S ∪ ·) (↑((univ \ zone N S).powerset) : Set (Finset V)) := by
    intro a ha b hb h
    have da := mem_powerset.mp ha
    have db := mem_powerset.mp hb
    ext i
    by_cases hi : i ∈ S
    · have na : i ∉ a := fun h => (mem_sdiff.mp (da h)).2 (sub hi)
      have nb : i ∉ b := fun h => (mem_sdiff.mp (db h)).2 (sub hi)
      simp [na,nb]
    · have e := congrArg (fun t : Finset V => i ∈ t) h
      simpa [hi] using Iff.of_eq e
  rw [encs, Finset.card_image_of_injOn inj, card_powerset, card_sdiff_of_subset (subset_univ _),card_univ]

theorem catalog_count (N : V → Finset V) (D k : ℕ) (hn : ∀ x, (N x).card ≤ D)
    (self : ∀ x, x ∈ N x) (x : V) : (catalog N k x).card ≤ 2^(k*D) := by
  classical
  let ca := catalog N k x
  have hc (s : Finset V) (hs : s ∈ ca) : core N x s ∧ s.card ≤ k := by simpa [ca,catalog] using hs
  have d : ∀ a ∈ ca, ∀ b ∈ ca, a ≠ b → Disjoint (encs N a) (encs N b) := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro i ia ib
    exact ne ((decoded (hc a ha).1 ia).symm.trans (decoded (hc b hb).1 ib))
  have packed : ∑ s ∈ ca, (encs N s).card ≤ 2^Fintype.card V := by
    rw [←Finset.card_biUnion]
    · calc
        _ ≤ (univ : Finset (Finset V)).card := card_le_card (subset_univ _)
        _ = _ := by simp
    · intro a ha b hb ne
      exact d a ha b hb ne
  have mass : ca.card * 2^(Fintype.card V-k*D) ≤ 2^Fintype.card V := by
    apply le_trans _ packed
    calc
      _ = ∑ _s ∈ ca, 2^(Fintype.card V-k*D) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro s hs
        rw [enc_count N s self]
        apply Nat.pow_le_pow_right (by decide)
        have hz := (zone_card N D hn s).trans (Nat.mul_le_mul_right D (hc s hs).2)
        omega
  by_cases le : k*D ≤ Fintype.card V
  · have split : k*D + (Fintype.card V-k*D) = Fintype.card V := by omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(Fintype.card V-k*D) by positivity)
    simpa only [←Nat.pow_add,split] using mass
  · have h := card_le_card (subset_univ (catalog N k x))
    calc
      _ ≤ 2^Fintype.card V := by simpa using h
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

open PEqualNP.ReadOnceFormula

variable {α : Type*} {n m : ℕ}

def allTree (L : List α) (f : α → Formula n) (z : Formula n) : Formula n :=
  L.foldr (fun a t => .node .and (f a) t) z

def anyTree (L : List α) (f : α → Formula n) (z : Formula n) : Formula n :=
  L.foldr (fun a t => .node .or (f a) t) z

theorem eval_all (L : List α) (f : α → Formula n) (z : Formula n) (y : Fin n → Bool)
    (hz : z.eval y = true) : (allTree L f z).eval y = true ↔ ∀ a ∈ L, (f a).eval y = true := by
  induction L with
  | nil => simp [allTree,hz]
  | cons a L ih =>
    change ((f a).eval y && (allTree L f z).eval y) = true ↔ _
    simp [ih]

theorem eval_any (L : List α) (f : α → Formula n) (z : Formula n) (y : Fin n → Bool)
    (hz : z.eval y = false) : (anyTree L f z).eval y = true ↔ ∃ a ∈ L, (f a).eval y = true := by
  induction L with
  | nil => simp [anyTree,hz]
  | cons a L ih =>
    change ((f a).eval y || (anyTree L f z).eval y) = true ↔ _
    simp [ih]

theorem len_all (L : List α) (f : α → Formula n) (z : Formula n) (B : ℕ)
    (h : ∀ a ∈ L, (f a).leaves.length ≤ B) :
    (allTree L f z).leaves.length ≤ L.length * B + z.leaves.length := by
  induction L with
  | nil => simp [allTree]
  | cons a L ih =>
    have ha := h a (List.mem_cons_self)
    have hb := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change ((f a).leaves ++ (allTree L f z).leaves).length ≤ _
    simp only [List.length_append,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem len_any (L : List α) (f : α → Formula n) (z : Formula n) (B : ℕ)
    (h : ∀ a ∈ L, (f a).leaves.length ≤ B) :
    (anyTree L f z).leaves.length ≤ L.length * B + z.leaves.length := by
  induction L with
  | nil => simp [anyTree]
  | cons a L ih =>
    have ha := h a (List.mem_cons_self)
    have hb := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change ((f a).leaves ++ (anyTree L f z).leaves).length ≤ _
    simp only [List.length_append,List.length_cons,Nat.add_mul,one_mul]
    omega

def pos (b : Fin m) (v : Bool) : Fin (2*m) :=
  ⟨2*b.val + (if v = true then 1 else 0), by have := b.isLt; split <;> omega⟩

def widthU (y : Fin (2*m) → Bool) : Finset (Fin m) :=
  univ.filter fun b => y (pos b false) = true ∧ y (pos b true) = true

def bitsEquiv (m : ℕ) : (Fin m × Bool) ≃ Fin (2*m) where
  toFun p := pos p.1 p.2
  invFun i := (⟨i.val / 2,by have := i.isLt;omega⟩,decide (i.val % 2 = 1))
  left_inv := by
    rintro ⟨b,v⟩
    apply Prod.ext
    · apply Fin.ext
      cases v <;> simp [pos] <;> omega
    · cases v <;> simp [pos] <;> omega
  right_inv := by
    intro i
    apply Fin.ext
    simp only [pos,decide_eq_true_eq]
    split <;> omega

theorem width_bound (y : Fin (2*m) → Bool) (w : ℕ)
    (available : ∀ b, ∃ v, y (pos b v) = true)
    (band : (univ.filter (fun i => y i = true)).card ≤ m+w) : (widthU y).card ≤ w := by
  classical
  have per (b : Fin m) :
      (∑ v : Bool, if y (pos b v) = true then 1 else 0) =
      1 + (if y (pos b false) = true ∧ y (pos b true) = true then 1 else 0 : ℕ) := by
    obtain ⟨v,hv⟩ := available b
    rw [Fintype.sum_bool]
    cases v <;> cases h : y (pos b true) <;> cases h' : y (pos b false) <;> simp_all
  have eq : (univ.filter fun i => y i = true).card = m+(widthU y).card := by
    rw [Finset.card_filter, ← (bitsEquiv m).sum_comp, Fintype.sum_prod_type]
    change (∑ b : Fin m, ∑ v : Bool, if y (pos b v) = true then 1 else 0) = _
    simp_rw [per]
    rw [Finset.sum_add_distrib]
    rw [widthU, Finset.card_filter]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] <;> first | rfl | norm_cast | simp
  omega

def wideTrue (i : Fin n) : Formula n := anyTree (List.finRange n) Formula.leaf (.leaf i)
def wideFalse (i : Fin n) : Formula n := allTree (List.finRange n) Formula.leaf (.leaf i)

theorem wideTrue_ok (i : Fin n) (y : Fin n → Bool)
    (hp : 0 < (univ.filter fun a => y a = true).card) : (wideTrue i).eval y = true := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hp
  have hy := (mem_filter.mp ha).2
  by_cases hi : y i = true
  · have go (l : List (Fin n)) : (anyTree l Formula.leaf (Formula.leaf i)).eval y = true := by
      induction l with
      | nil => exact hi
      | cons b l ih => exact Bool.or_eq_true_iff.mpr (Or.inr ih)
    exact go _
  · apply (eval_any _ _ _ _ (show (Formula.leaf i).eval y = false by change y i = false; simpa using hi)).2
    exact ⟨a,by simp,hy⟩

theorem wideFalse_ok (i : Fin n) (y : Fin n → Bool)
    (hp : (univ.filter fun a => y a = true).card < n) : (wideFalse i).eval y = false := by
  apply Bool.eq_false_iff.mpr
  intro alltrue
  have every (b : Fin n) : y b = true := by
    by_cases hi : y i = true
    · exact (eval_all (List.finRange n) Formula.leaf (Formula.leaf i) y hi).1 alltrue b (by simp)
    · have go (l : List (Fin n)) : (allTree l Formula.leaf (Formula.leaf i)).eval y = false := by
        induction l with
        | nil => change y i = false; simpa using hi
        | cons a l ih => change (y a && (allTree l Formula.leaf (Formula.leaf i)).eval y) = false; rw [ih]; cases y a <;> rfl
      have := go (List.finRange n)
      change (wideFalse i).eval y = false at this
      simp [alltrue] at this
  simp [every] at hp

theorem wideTrue_len (i : Fin n) : (wideTrue i).leaves.length ≤ n+1 := by
  simpa [wideTrue,Formula.leaves] using len_any (List.finRange n) Formula.leaf (.leaf i) 1 (fun _ _ => by rfl)
theorem wideFalse_len (i : Fin n) : (wideFalse i).leaves.length ≤ n+1 := by
  simpa [wideFalse,Formula.leaves] using len_all (List.finRange n) Formula.leaf (.leaf i) 1 (fun _ _ => by rfl)

def acceptsRegion (Good : (Fin m → Bool) → Prop) (y : Fin (2*m) → Bool) (S : Finset (Fin m)) :=
  ∃ s, Good s ∧ ∀ b ∈ S, y (pos b (s b)) = true

def patterns (Good : (Fin m → Bool) → Prop) (S : Finset (Fin m)) : Finset (Finset (Fin m)) := by
  classical
  exact S.powerset.filter fun A => ∃ s, Good s ∧ ∀ b ∈ S, s b = decide (b ∈ A)

def regionFormula (Good : (Fin m → Bool) → Prop) (S : Finset (Fin m)) (i : Fin (2*m)) : Formula (2*m) := by
  classical
  exact anyTree (patterns Good S).toList
    (fun A => allTree S.toList (fun b => .leaf (pos b (decide (b ∈ A)))) (wideTrue i)) (wideFalse i)

theorem region_ok (Good : (Fin m → Bool) → Prop) (S : Finset (Fin m)) (i : Fin (2*m))
    (y : Fin (2*m) → Bool) (hi : (wideTrue i).eval y = true) (lo : (wideFalse i).eval y = false) :
    (regionFormula Good S i).eval y = true ↔ acceptsRegion Good y S := by
  classical
  rw [regionFormula, eval_any _ _ _ _ lo]
  simp only [Finset.mem_toList, patterns,Finset.mem_filter,Finset.mem_powerset,eval_all _ _ _ _ hi,Formula.eval]
  constructor
  · rintro ⟨A,⟨_,s,hs,agree⟩,ha⟩
    exact ⟨s,hs,fun b hb => by rw [agree b hb];exact ha b hb⟩
  · rintro ⟨s,hs,ha⟩
    let A := S.filter fun b => s b = true
    have eq (b : Fin m) (hb : b ∈ S) : s b = decide (b ∈ A) := by
      cases e : s b <;> simp [A,hb,e]
    exact ⟨A,⟨filter_subset _ _,s,hs,eq⟩,fun b hb => by rw [←eq b hb];exact ha b hb⟩

theorem region_len (Good : (Fin m → Bool) → Prop) (S : Finset (Fin m)) (i : Fin (2*m)) (B : ℕ)
    (hs : S.card ≤ B) :
    (regionFormula Good S i).leaves.length ≤ 2^B * (B + (2*m+1)) + (2*m+1) := by
  classical
  have bound (A : Finset (Fin m)) : (allTree S.toList (fun b => Formula.leaf (pos b (decide (b ∈ A)))) (wideTrue i)).leaves.length ≤ B+(2*m+1) := by
    have h := len_all S.toList (fun b => Formula.leaf (pos b (decide (b ∈ A)))) (wideTrue i) 1 (fun _ _ => by rfl)
    simp only [length_toList,Nat.mul_one] at h
    have := wideTrue_len i
    omega
  have count : (patterns Good S).card ≤ 2^B := by
    exact (card_le_card (Finset.filter_subset _ _)).trans ((card_powerset S).le.trans (Nat.pow_le_pow_right (by decide) hs))
  have h := len_any (patterns Good S).toList _ (wideFalse i) _ (fun a _ => bound a)
  change _ ≤ _ at h
  rw [length_toList] at h
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_right _ count) (wideFalse_len i))

variable {m P : ℕ}

def edgeSet (T : Fin m → Finset (Fin P)) (q : Fin P) : Finset (Fin m) :=
  univ.filter fun b => q ∈ T b

def nbr (T : Fin m → Finset (Fin P)) (a : Fin m) : Finset (Fin m) :=
  insert a ((T a).biUnion (edgeSet T))

theorem nbr_self (T : Fin m → Finset (Fin P)) (a : Fin m) : a ∈ nbr T a := mem_insert_self _ _

theorem nbr_pair {T : Fin m → Finset (Fin P)} {a b : Fin m} {q : Fin P}
    (ha : q ∈ T a) (hb : q ∈ T b) : b ∈ nbr T a :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨q,ha,mem_filter.mpr ⟨mem_univ _,hb⟩⟩)

theorem nbr_sym (T : Fin m → Finset (Fin P)) (a b : Fin m) (h : b ∈ nbr T a) : a ∈ nbr T b := by
  rcases mem_insert.mp h with rfl|h
  · exact nbr_self T _
  · obtain ⟨q,hq,hb⟩ := mem_biUnion.mp h
    exact nbr_pair (mem_filter.mp hb).2 hq

theorem nbr_card (T : Fin m → Finset (Fin P)) (r : ℕ) (ht : ∀ b, (T b).card = 3)
    (hr : ∀ q, (edgeSet T q).card ≤ r) (a : Fin m) : (nbr T a).card ≤ 3*r+1 := by
  have ho : ((T a).biUnion (edgeSet T)).card ≤ 3*r := calc
    _ ≤ ∑ q ∈ T a, (edgeSet T q).card := card_biUnion_le
    _ ≤ ∑ _q ∈ T a, r := sum_le_sum fun q _ => hr q
    _ = 3*r := by simp [ht]
  exact (card_insert_le _ _).trans (by omega)

def covers (T : Fin m → Finset (Fin P)) (s : Fin m → Bool) : Prop :=
  ∀ q : Fin P, (univ.filter fun b : Fin m => s b = true ∧ q ∈ T b).card = 1

def queryOK (T : Fin m → Finset (Fin P)) (w : ℕ) (y : Fin (2*m) → Bool) : Prop :=
  ∀ x : Fin m, ∀ S ∈ catalog (nbr T) (w+1) x, acceptsRegion (covers T) y (zone (nbr T) S)

theorem can_glue (T : Fin m → Finset (Fin P)) (hm : 1 ≤ m) (w : ℕ) (y : Fin (2*m) → Bool)
    (upper : (univ.filter (fun i => y i = true)).card ≤ m+w) :
    queryOK T w y ↔ ∃ s, covers T s ∧ ∀ b, y (pos b (s b)) = true := by
  classical
  constructor
  · intro checks
    have any (b : Fin m) : ∃ v, y (pos b v) = true := by
      have hc := in_catalog (nbr T) (∅ : Finset (Fin m)) b (w+1) (by simp)
      obtain ⟨s,_,h⟩ := checks b _ hc
      exact ⟨s b,h _ (mem_zone (mem_own _ _ _) (nbr_self T b))⟩
    let U := widthU y
    have bound : U.card ≤ w := width_bound y w any upper
    let S := part (nbr T) U
    let chooseAt (R : Finset (Fin m)) : Fin m → Bool :=
      if h : acceptsRegion (covers T) y (zone (nbr T) R) then h.choose else fun _ => false
    have witness (b : Fin m) : covers T (chooseAt (S b)) ∧ ∀ c ∈ zone (nbr T) (S b), y (pos c (chooseAt (S b) c)) = true := by
      have h := checks b (S b) (in_catalog (nbr T) U b (w+1) (by omega))
      simpa only [chooseAt,dif_pos h] using h.choose_spec
    let s := fun b => chooseAt (S b) b
    have allowed (b : Fin m) : y (pos b (s b)) = true :=
      (witness b).2 _ (mem_zone (mem_own _ _ _) (nbr_self T b))
    refine ⟨s,?_,allowed⟩
    intro q
    let v0 : Fin m := ⟨0,by omega⟩
    by_cases empty : ¬∃ c : Fin m, q ∈ T c
    · have e := (witness v0).1 q
      simp only [not_exists] at empty
      simp [empty] at e
    obtain ⟨v,hv⟩ := Classical.not_not.mp empty
    have root : ∃ a : Fin m, q ∈ T a ∧ ((∃ b : Fin m, q ∈ T b ∧ b ∈ U) → a ∈ U) := by
      by_cases h : ∃ b : Fin m, q ∈ T b ∧ b ∈ U
      · obtain ⟨a,ha,hu⟩ := h
        exact ⟨a,ha,fun _ => hu⟩
      · exact ⟨v,hv,fun he => (h he).elim⟩
    obtain ⟨a,ha,hu⟩ := root
    have agree (c : Fin m) (hc : q ∈ T c) : s c = chooseAt (S a) c := by
      have adj := nbr_pair ha hc
      by_cases free : c ∈ U
      · have e : S a = S c := same_part (nbr_sym T) (redge (hu ⟨c,hc,free⟩) free adj)
        change chooseAt (S c) c = chooseAt (S a) c
        rw [e]
      · have h1 := allowed c
        have h2 := (witness a).2 c (mem_zone (mem_own _ _ _) adj)
        by_contra ne
        apply free
        change c ∈ widthU y
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        cases e1 : s c <;> cases e2 : chooseAt (S a) c <;> simp_all
    have same : (univ.filter fun b : Fin m => s b = true ∧ q ∈ T b) =
        (univ.filter fun b : Fin m => chooseAt (S a) b = true ∧ q ∈ T b) := by
      ext b
      by_cases h : q ∈ T b
      · simp [h,agree b h]
      · simp [h]
    rw [same]
    exact (witness a).1 q
  · rintro ⟨s,hs,h⟩ x S _
    exact ⟨s,hs,fun b _ => h b⟩

def fullTree (T : Fin m → Finset (Fin P)) (w : ℕ) (i : Fin (2*m)) : Formula (2*m) :=
  allTree (List.finRange m)
    (fun x => allTree (catalog (nbr T) (w+1) x).toList
      (fun S => regionFormula (covers T) (zone (nbr T) S) i) (wideTrue i)) (wideTrue i)

theorem full_ok (T : Fin m → Finset (Fin P)) (hm : 1 ≤ m) (w : ℕ) (hw : w<m)
    (i : Fin (2*m)) (y : Fin (2*m) → Bool)
    (hl : m ≤ (univ.filter (fun a => y a = true)).card)
    (hu : (univ.filter (fun a => y a = true)).card ≤ m+w) :
    (fullTree T w i).eval y = true ↔ ∃ s, covers T s ∧ ∀ b, y (pos b (s b)) = true := by
  have ht := wideTrue_ok i y (by omega)
  have hf := wideFalse_ok i y (by omega)
  rw [←can_glue T hm w y hu]
  simp only [fullTree,eval_all _ _ _ _ ht,Finset.mem_toList,region_ok _ _ _ _ ht hf,queryOK]
  simp

def estimate (m w r : ℕ) : ℕ :=
  let B := (w+1)*(3*r+1)
  m*(2^B*(2^B*(B+(2*m+1))+(2*m+1))+(2*m+1))+(2*m+1)

theorem full_len (T : Fin m → Finset (Fin P)) (w r : ℕ) (i : Fin (2*m))
    (ht : ∀ b, (T b).card = 3) (hr : ∀ q, (edgeSet T q).card ≤ r) :
    (fullTree T w i).leaves.length ≤ estimate m w r := by
  classical
  let B := (w+1)*(3*r+1)
  let A := 2^B*(B+(2*m+1))+(2*m+1)
  have wn := wideTrue_len i
  have hc (x : Fin m) : (catalog (nbr T) (w+1) x).card ≤ 2^B :=
    catalog_count (nbr T) _ _ (nbr_card T r ht hr) (nbr_self T) x
  have region (x : Fin m) (S : Finset (Fin m)) (h : S ∈ (catalog (nbr T) (w+1) x).toList) :
      (regionFormula (covers T) (zone (nbr T) S) i).leaves.length ≤ A := by
    have hs : core (nbr T) x S ∧ S.card ≤ w+1 := by simpa [catalog] using h
    exact region_len _ _ _ _ ((zone_card _ _ (nbr_card T r ht hr) S).trans (Nat.mul_le_mul_right _ hs.2))
  have group (x : Fin m) : (allTree (catalog (nbr T) (w+1) x).toList
      (fun S => regionFormula (covers T) (zone (nbr T) S) i) (wideTrue i)).leaves.length ≤ 2^B*A+(2*m+1) := by
    have h := len_all _ _ (wideTrue i) A (region x)
    rw [length_toList] at h
    exact h.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (hc x)) wn)
  have h := len_all (List.finRange m) _ (wideTrue i) _ (fun x _ => group x)
  rw [List.length_finRange] at h
  exact h.trans (Nat.add_le_add_left wn _)

theorem estimate_le (m w r : ℕ) (hm : 1≤m) (hw : w<m) :
    estimate m w r ≤ 2^((3*(3*r+1)+6)*w) * (m+2)^(3*(3*r+1)+6) := by
  let d := 3*r+1
  let B := (w+1)*d
  let x := 2^B
  let v := 2*m+1
  have hp : 0<x := by dsimp only [x]; positivity
  have hx : 1≤x := hp
  have hv : 1≤v := by dsimp [v];omega
  have hB : B≤x := Nat.le_of_lt (Nat.lt_two_pow_self)
  have add : B+v ≤ 2*x*v := by nlinarith [Nat.mul_le_mul_left x hv,Nat.mul_le_mul_right v hx]
  have level1 : x*(B+v)+v ≤ 3*x^2*v := by
    have a := Nat.mul_le_mul_left x add
    have hv' := Nat.mul_le_mul_right v (show 1≤x^2 from pow_pos hp 2)
    nlinarith
  have level2 : x*(x*(B+v)+v)+v ≤ 4*x^3*v := by
    have a := Nat.mul_le_mul_left x level1
    have hv' := Nat.mul_le_mul_right v (show 1≤x^3 from pow_pos hp 3)
    nlinarith
  have level3 : m*(x*(x*(B+v)+v)+v)+v ≤ 5*x^3*v*m := by
    have a := Nat.mul_le_mul_left m level2
    have hv' := Nat.mul_le_mul_right v (show 1≤x^3*m from Nat.mul_pos (pow_pos hp 3) hm)
    nlinarith
  have poly : 5*v*m ≤ (m+2)^6 := by dsimp [v]; nlinarith [Nat.zero_le (m^3),Nat.zero_le (m^4),Nat.zero_le (m^5),Nat.zero_le (m^6)]
  have small : 2^(3*d) ≤ (m+2)^(3*d) := Nat.pow_le_pow_left (by omega) _
  have expo : 2^(3*d*w) ≤ 2^((3*d+6)*w) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  change m*(x*(x*(B+v)+v)+v)+v ≤ _
  calc
    _ ≤ 5*x^3*v*m := level3
    _ = (2^(3*d*w)*2^(3*d))*(5*v*m) := by
      dsimp only [x,B]
      rw [←Nat.pow_mul,←Nat.pow_add]
      rw [show (w+1)*d*3 = 3*d*w+3*d by ring]
      ring
    _ ≤ (2^((3*d+6)*w)*(m+2)^(3*d))*(m+2)^6 := Nat.mul_le_mul (Nat.mul_le_mul expo small) poly
    _ = _ := by rw [Nat.pow_add]; ring


end
end PEqualNP.Outside.L_clb_839_aux

theorem PEqualNP.Outside.L_clb_839 : ∀ r : ℕ, ∃ C : ℕ, ∀ (m w P : ℕ) (T : Fin m → Finset (Fin P)),
  1 ≤ m → w < m →
  (∀ b : Fin m, (T b).card = 3) →
  (∀ q : Fin P, (Finset.univ.filter (fun b : Fin m => q ∈ T b)).card ≤ r) →
  ∃ φ : PEqualNP.ReadOnceFormula.Formula (2 * m),
    φ.leaves.length ≤ 2 ^ (C * w) * (m + 2) ^ C ∧
    ∀ y : Fin (2 * m) → Bool,
      m ≤ (Finset.univ.filter (fun i : Fin (2 * m) => y i = true)).card →
      (Finset.univ.filter (fun i : Fin (2 * m) => y i = true)).card ≤ m + w →
      (φ.eval y = true ↔
        ∃ s : Fin m → Bool,
          (∀ q : Fin P, (Finset.univ.filter (fun b : Fin m => s b = true ∧ q ∈ T b)).card = 1) ∧
          ∀ b : Fin m,
            (List.ofFn y).getD (2 * (b : ℕ) + (if s b = true then 1 else 0)) false = true) := by
  intro r
  refine ⟨3*(3*r+1)+6, ?_⟩
  intro m w P T hm hw ht hr
  let i : Fin (2*m) := ⟨0,by omega⟩
  refine ⟨PEqualNP.Outside.L_clb_839_aux.fullTree T w i,
    (PEqualNP.Outside.L_clb_839_aux.full_len T w r i ht hr).trans
      (PEqualNP.Outside.L_clb_839_aux.estimate_le m w r hm hw), ?_⟩
  intro y hl hu
  rw [PEqualNP.Outside.L_clb_839_aux.full_ok T hm w hw i y hl hu]
  have bit (b : Fin m) (v : Bool) :
      (List.ofFn y).getD (2*b.val + (if v = true then 1 else 0)) false =
        y (PEqualNP.Outside.L_clb_839_aux.pos b v) := by
    let z := PEqualNP.Outside.L_clb_839_aux.pos b v
    change (List.ofFn y).getD z.val false = y z
    rw [List.getD_eq_getElem _ _ (by simpa using z.isLt)]
    simp
  simp only [bit,PEqualNP.Outside.L_clb_839_aux.covers]
