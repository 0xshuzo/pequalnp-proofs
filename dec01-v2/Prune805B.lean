import Mathlib

namespace PEqualNP.Outside.L_clb_805_aux.TraceBand
abbrev V := Fin 12
abbrev S := Finset V
abbrev Pick := Fin 4 → Fin 3
def word (s : Pick) : S := Finset.univ.image (fun b => finProdFinEquiv (b,s b))
def legal (s : Pick) : Prop := (∑ b, (s b : ℕ))%3=0
def Good (A : S) : Prop := ∃ s : Pick, legal s ∧ word s ⊆ A
def input (A : S) (v : V) := decide (v∈A)

def firstBlock : S := {0, 1, 2}
def toggle (X M : S) : S := (X \ M) ∪ (M \ X)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem geometry : ∀ s : Pick,
    (toggle (word s) firstBlock).card = 5 ∧
    (Good (toggle (word s) firstBlock) ↔ ¬ legal s) := by
  unfold Good toggle firstBlock word legal
  decide

inductive Tree where
  | lit (i : V) (sign : Bool)
  | both (l r : Tree)
  | either (l r : Tree)

def Holds : Tree → S → Prop
  | .lit i true, X => i ∈ X
  | .lit i false, X => i ∉ X
  | .both l r, X => Holds l X ∧ Holds r X
  | .either l r, X => Holds l X ∨ Holds r X

def cost : Tree → ℕ
  | .lit _ _ => 1
  | .both l r | .either l r => cost l + cost r

def dual : Tree → Tree
  | .lit i sign => .lit i (!sign)
  | .both l r => .either (dual l) (dual r)
  | .either l r => .both (dual l) (dual r)

def flip : Tree → Tree
  | .lit i sign => .lit i (if i ∈ firstBlock then !sign else sign)
  | .both l r => .both (flip l) (flip r)
  | .either l r => .either (flip l) (flip r)

theorem dual_holds (f : Tree) (X : S) : Holds (dual f) X ↔ ¬Holds f X := by
  classical
  induction f with
  | lit i sign => cases sign <;> simp [dual, Holds]
  | both l r il ir => simp only [dual, Holds, il, ir]; tauto
  | either l r il ir => simp only [dual, Holds, il, ir]; tauto

theorem flip_holds (f : Tree) (X : S) : Holds (flip f) X ↔ Holds f (toggle X firstBlock) := by
  induction f with
  | lit i sign => by_cases hi : i ∈ firstBlock <;> cases sign <;> simp [flip, Holds, toggle, hi]
  | both l r il ir => exact and_congr il ir
  | either l r il ir => exact or_congr il ir

theorem dual_cost (f : Tree) : cost (dual f) = cost f := by
  induction f <;> simp_all [cost, dual]

theorem flip_cost (f : Tree) : cost (flip f) = cost f := by
  induction f <;> simp_all [cost, flip]

def Oriented (f : Tree) :=
  (∀ s : Pick, legal s → Holds f (word s)) ∧
  (∀ s : Pick, (∑ b, (s b : ℕ)) % 3 = 1 → ¬ Holds f (word s))

theorem five_to_oriented (f : Tree) (fits : ∀ X : S, X.card = 5 → (Holds f X ↔ Good X)) :
    ∃ g : Tree, cost g = cost f ∧ Oriented g := by
  classical
  refine ⟨dual (flip f), (dual_cost _).trans (flip_cost _), ?_⟩
  have truth (s : Pick) : Holds (dual (flip f)) (word s) ↔ legal s := by
    rw [dual_holds, flip_holds, fits _ (geometry s).1, (geometry s).2, not_not]
  constructor
  · intro s hs
    exact (truth s).mpr hs
  · intro s hs hg
    have h := (truth s).mp hg
    unfold legal at h
    omega

def negSupport : Tree → S
  | .lit i false => {i}
  | .lit _ true => ∅
  | .both l r | .either l r => negSupport l ∪ negSupport r

theorem support_price (f : Tree) : (negSupport f).card ≤ cost f := by
  induction f with
  | lit i sign => cases sign <;> simp [negSupport, cost]
  | both l r il ir => exact (Finset.card_union_le _ _).trans (Nat.add_le_add il ir)
  | either l r il ir => exact (Finset.card_union_le _ _).trans (Nat.add_le_add il ir)

theorem grow (f : Tree) {X Y : S} (sub : X ⊆ Y) :
    (∀ i ∈ negSupport f, i ∈ Y → i ∈ X) → Holds f X → Holds f Y := by
  induction f with
  | lit i sign =>
    cases sign
    · exact fun a h hy => h (a i (Finset.mem_singleton_self _) hy)
    · exact fun _ h => sub h
  | both l r il ir =>
    intro a h
    exact ⟨il (fun i hi => a i (Finset.mem_union_left _ hi)) h.1,
      ir (fun i hi => a i (Finset.mem_union_right _ hi)) h.2⟩
  | either l r il ir =>
    intro a h
    exact h.elim (fun hl => Or.inl (il (fun i hi => a i (Finset.mem_union_left _ hi)) hl))
      (fun hr => Or.inr (ir (fun i hi => a i (Finset.mem_union_right _ hi)) hr))

theorem isolated_cost (f : Tree) {X : S} (size : X.card = 4) (hit : Holds f X)
    (miss : ∀ Y : S, Y.card = 5 → ¬Holds f Y) : 8 ≤ cost f := by
  have included : Finset.univ \ X ⊆ negSupport f := by
    intro i hi
    have hx := (Finset.mem_sdiff.mp hi).2
    by_contra hn
    apply miss (insert i X) (by simp [hx, size])
    apply grow f (Finset.subset_insert i X) _ hit
    intro j hj h
    rcases Finset.mem_insert.mp h with e|h
    · exact False.elim (hn (e ▸ hj))
    · exact h
  have full : (Finset.univ : S).card = 12 := by decide
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
  have bound := (Finset.card_le_card included).trans (support_price f)
  omega

theorem or_cost {k : ℕ} (floor : ∀ t : Tree, Oriented t → k ≤ cost t) (f g : Tree)
    (fits : ∀ Y : S, Y.card = 5 → (Holds (.either f g) Y ↔ Good Y))
    (isolated : ∃ X : S, X.card = 4 ∧ Holds f X)
    (miss : ∀ Y : S, Y.card = 5 → ¬Holds f Y) :
    8 + k ≤ cost (.either f g) := by
  obtain ⟨X, cx, hx⟩ := isolated
  have five (Y : S) (cy : Y.card = 5) : Holds g Y ↔ Good Y := by
    have h := fits Y cy
    change (Holds f Y ∨ Holds g Y) ↔ Good Y at h
    simpa [miss Y cy] using h
  obtain ⟨t, tc, ht⟩ := five_to_oriented g five
  have cg := floor t ht
  rw [tc] at cg
  exact Nat.add_le_add (isolated_cost f cx hx miss) cg

inductive Reduced where
  | val (b : Bool)
  | tree (t : Tree)

def evalR : Reduced → S → Prop
  | .val b, _ => b = true
  | .tree t, X => Holds t X

def priceR : Reduced → ℕ
  | .val _ => 0
  | .tree t => cost t

def andR : Reduced → Reduced → Reduced
  | .val true, h => h
  | .val false, _ => .val false
  | l, .val true => l
  | _, .val false => .val false
  | .tree l, .tree r => .tree (.both l r)

def orR : Reduced → Reduced → Reduced
  | .val false, h => h
  | .val true, _ => .val true
  | l, .val false => l
  | _, .val true => .val true
  | .tree l, .tree r => .tree (.either l r)

theorem andR_spec (l r : Reduced) (X : S) :
    (evalR (andR l r) X ↔ evalR l X ∧ evalR r X) ∧ priceR (andR l r) ≤ priceR l + priceR r := by
  rcases l with ⟨b⟩|l <;> rcases r with ⟨c⟩|r <;>
    (try cases b) <;> (try cases c) <;> simp [evalR, andR, priceR, Holds, cost]

theorem orR_spec (l r : Reduced) (X : S) :
    (evalR (orR l r) X ↔ evalR l X ∨ evalR r X) ∧ priceR (orR l r) ≤ priceR l + priceR r := by
  rcases l with ⟨b⟩|l <;> rcases r with ⟨c⟩|r <;>
    (try cases b) <;> (try cases c) <;> simp [evalR, orR, priceR, Holds, cost]

/-- Every marked occurrence is a complete subtree, disjoint from all other marks. -/
inductive Marked where
  | keep (t : Tree)
  | mark (t : Tree) (b : Bool)
  | both (l r : Marked)
  | either (l r : Marked)

def original : Marked → Tree
  | .keep t | .mark t _ => t
  | .both l r => .both (original l) (original r)
  | .either l r => .either (original l) (original r)

def removed : Marked → ℕ
  | .keep _ => 0
  | .mark t _ => cost t
  | .both l r | .either l r => removed l + removed r

def valid : Marked → Prop
  | .keep _ => True
  | .mark t b => ∀ X : S, X.card = 5 → (Holds t X ↔ b = true)
  | .both l r | .either l r => valid l ∧ valid r

def reduce : Marked → Reduced
  | .keep t => .tree t
  | .mark _ b => .val b
  | .both l r => andR (reduce l) (reduce r)
  | .either l r => orR (reduce l) (reduce r)

theorem prune_eval (s : Marked) (X : S) (cx : X.card = 5) :
    valid s → (evalR (reduce s) X ↔ Holds (original s) X) := by
  induction s with
  | keep t => exact fun _ => Iff.rfl
  | mark t b => exact fun h => (h X cx).symm
  | both l r il ir => exact fun h => (andR_spec _ _ _).1.trans (and_congr (il h.1) (ir h.2))
  | either l r il ir => exact fun h => (orR_spec _ _ _).1.trans (or_congr (il h.1) (ir h.2))

theorem prune_price (s : Marked) : priceR (reduce s) + removed s ≤ cost (original s) := by
  induction s with
  | keep t => simp [reduce, priceR, removed, original]
  | mark t b => simp [reduce, priceR, removed, original]
  | both l r il ir =>
    have h := (andR_spec (reduce l) (reduce r) ∅).2
    change priceR (andR (reduce l) (reduce r)) + (removed l + removed r) ≤ cost (original l) + cost (original r)
    omega
  | either l r il ir =>
    have h := (orR_spec (reduce l) (reduce r) ∅).2
    change priceR (orR (reduce l) (reduce r)) + (removed l + removed r) ≤ cost (original l) + cost (original r)
    omega

theorem five_nonconstant :
    (∃ X : S, X.card = 5 ∧ Good X) ∧ (∃ Y : S, Y.card = 5 ∧ ¬Good Y) := by
  let p : Pick := fun _ => 0
  let n : Pick := fun b => if b = 0 then 1 else 0
  have hp : legal p := by unfold legal p; decide
  have hn : ¬legal n := by unfold legal n; decide
  exact ⟨⟨_,(geometry n).1,(geometry n).2.mpr hn⟩,
    ⟨_,(geometry p).1,fun h => (geometry p).2.mp h hp⟩⟩

theorem marked_cost {k : ℕ} (floor : ∀ t : Tree, Oriented t → k ≤ cost t) (s : Marked)
    (ok : valid s) (fits : ∀ X : S, X.card = 5 → (Holds (original s) X ↔ Good X)) :
    k + removed s ≤ cost (original s) := by
  have ev (X : S) (h : X.card = 5) := (prune_eval s X h ok).trans (fits X h)
  have size := prune_price s
  cases h : reduce s with
  | val b =>
    obtain ⟨⟨X,hx,gx⟩,⟨Y,hy,gy⟩⟩ := five_nonconstant
    have e := (ev X hx).mpr gx
    have f := (ev Y hy).mp
    rw [h] at e f
    exact (gy (f e)).elim
  | tree t =>
    have exactT (X : S) (cx : X.card = 5) : Holds t X ↔ Good X := by
      simpa only [h, evalR] using ev X cx
    obtain ⟨a,ca,ha⟩ := five_to_oriented t exactT
    have lb := floor a ha
    rw [ca] at lb
    rw [h] at size
    exact (Nat.add_le_add_right lb (removed s)).trans size

end PEqualNP.Outside.L_clb_805_aux.TraceBand
