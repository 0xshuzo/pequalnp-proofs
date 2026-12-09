import Mathlib

namespace MaskRoundTrip
def pairIdx (u v : Nat) := max u v * (max u v - 1) / 2 + min u v
def adj (m u v : Nat) := (u != v) && m.testBit (pairIdx u v)

private theorem adj_comm (m i j : ℕ) : adj m i j = adj m j i := by
  by_cases h : i = j
  · subst j; rfl
  · unfold adj pairIdx
    have h₁ : (i != j) = true := bne_iff_ne.mpr h
    have h₂ : (j != i) = true := bne_iff_ne.mpr (Ne.symm h)
    rw [h₁,h₂,min_comm i j,max_comm i j]

def graph (n m : ℕ) : SimpleGraph (Fin n) where
  Adj i j := adj m i.val j.val = true
  symm := ⟨fun i j h => (adj_comm m i.val j.val).symm.trans h⟩
  loopless := ⟨fun x => by simp [adj]⟩

private def edgeIdx (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

private theorem tri_succ (j : ℕ) : (j + 1) * j / 2 = j * (j - 1) / 2 + j := by
  cases j with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel]
    have h : (r + 1 + 1) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
    rw [h, Nat.add_mul_div_left _ _ (by omega)]

private theorem tri_mono {a b : ℕ} (hab : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))

private theorem edgeIdx_inj {i1 j1 i2 j2 : ℕ} (h1 : i1 < j1) (h2 : i2 < j2)
    (heq : edgeIdx i1 j1 = edgeIdx i2 j2) : i1 = i2 ∧ j1 = j2 := by
  unfold edgeIdx at heq
  by_cases hj : j1 = j2
  · subst hj; exact ⟨by omega, rfl⟩
  · rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
    · have hle : (j1 + 1) * j1 / 2 ≤ j2 * (j2 - 1) / 2 := by
        have := tri_mono (a := j1 + 1) (b := j2) (by omega)
        simpa using this
      rw [tri_succ] at hle
      omega
    · have hle : (j2 + 1) * j2 / 2 ≤ j1 * (j1 - 1) / 2 := by
        have := tri_mono (a := j2 + 1) (b := j1) (by omega)
        simpa using this
      rw [tri_succ] at hle
      omega

private theorem idx {u v : ℕ} (h : u ≤ v) : pairIdx u v = edgeIdx u v := by
  simp [pairIdx,edgeIdx,min_eq_left h,max_eq_right h]

private theorem idx_lt_of_lt {i j n : ℕ} (h : i < j) (hn : j < n) :
    edgeIdx i j < n*(n-1)/2 := by
  have h₁ : edgeIdx i j < (j+1)*j/2 := by rw [tri_succ]; unfold edgeIdx; omega
  have h₂ := tri_mono (a:=j+1) (b:=n) (by omega)
  exact h₁.trans_le (by simpa using h₂)

instance (n m : ℕ) : DecidableRel (graph n m).Adj :=
  fun i j => inferInstanceAs (Decidable (adj m i.val j.val = true))

private def listMask : List ℕ → ℕ
  | [] => 0
  | i :: is => 2^i ||| listMask is

private theorem bit_listMask (xs : List ℕ) (k : ℕ) :
    (listMask xs).testBit k = true ↔ k ∈ xs := by
  induction xs with
  | nil => simp [listMask]
  | cons a xs ih =>
    simp only [listMask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq,ih,List.mem_cons]
    grind

/-- Enumerate the strictly upper triangular edges and set their bits. -/
def encodeGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  listMask ((List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i < j ∧ G.Adj i j)).map fun j => edgeIdx i.val j.val)

private theorem bit_encode {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    (encodeGraph G).testBit k = true ↔
      ∃ i j : Fin n, i < j ∧ G.Adj i j ∧ edgeIdx i.val j.val = k := by
  simp only [encodeGraph,bit_listMask,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,
    List.mem_filter,decide_eq_true_eq]
  constructor <;> rintro ⟨i,j,h⟩ <;> exact ⟨i,j,by tauto⟩

private theorem sortedEdge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {i j : Fin n} (lt : i < j) : (graph n (encodeGraph G)).Adj i j ↔ G.Adj i j := by
  change adj _ i.val j.val = true ↔ _
  have hne : (i.val != j.val) = true := bne_iff_ne.mpr (Nat.ne_of_lt lt)
  simp only [adj,hne,Bool.true_and,idx (Nat.le_of_lt lt),bit_encode]
  constructor
  · rintro ⟨a,b,hab,edge,e⟩
    obtain ⟨h1,h2⟩ := edgeIdx_inj hab lt e
    have ha : a = i := Fin.ext h1
    have hb : b = j := Fin.ext h2
    simpa only [ha,hb] using edge
  · intro e
    exact ⟨i,j,lt,e,rfl⟩

theorem decode_encode {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graph n (encodeGraph G) = G := by
  ext i j
  rcases lt_trichotomy i j with ij | eq | ji
  · exact sortedEdge G ij
  · subst j; simp
  · constructor
    · intro h
      exact G.adj_symm ((sortedEdge G ji).mp ((graph n (encodeGraph G)).adj_symm h))
    · intro h
      exact (graph n (encodeGraph G)).adj_symm ((sortedEdge G ji).mpr (G.adj_symm h))

private theorem position {n k : ℕ} (small : k < n*(n-1)/2) :
    ∃ i j : Fin n, i < j ∧ edgeIdx i.val j.val = k := by
  induction n with
  | zero => simp at small
  | succ n ih =>
    have top : k < n*(n-1)/2 + n := by simpa only [Nat.add_sub_cancel,tri_succ] using small
    by_cases h : k < n*(n-1)/2
    · obtain ⟨i,j,ij,hit⟩ := ih h
      exact ⟨i.castSucc,j.castSucc,ij,hit⟩
    · refine ⟨⟨k - n*(n-1)/2,by omega⟩,⟨n,by omega⟩,?_,?_⟩
      · change k - n*(n-1)/2 < n
        omega
      · change n*(n-1)/2 + (k - n*(n-1)/2) = k
        omega

theorem encode_decode (n m : ℕ) : encodeGraph (graph n m) = m % 2^(n*(n-1)/2) := by
  apply Nat.eq_of_testBit_eq
  intro k
  have test : (encodeGraph (graph n m)).testBit k = true ↔
      k < n*(n-1)/2 ∧ m.testBit k = true := by
    rw [bit_encode]
    constructor
    · rintro ⟨i,j,lt,e,rfl⟩
      refine ⟨idx_lt_of_lt lt j.isLt,?_⟩
      have ne : (i.val != j.val) = true := bne_iff_ne.mpr (Nat.ne_of_lt lt)
      change adj m i.val j.val = true at e
      simpa only [adj,ne,Bool.true_and,idx (Nat.le_of_lt lt)] using e
    · rintro ⟨small,bit⟩
      obtain ⟨i,j,lt,hit⟩ := position small
      refine ⟨i,j,lt,?_,hit⟩
      have ne : (i.val != j.val) = true := bne_iff_ne.mpr (Nat.ne_of_lt lt)
      change adj m i.val j.val = true
      simpa only [adj,ne,Bool.true_and,idx (Nat.le_of_lt lt),hit] using bit
  by_cases small : k < n*(n-1)/2 <;>
    cases a : (encodeGraph (graph n m)).testBit k <;> cases b : m.testBit k <;>
    simp_all [Nat.testBit_mod_two_pow]

end MaskRoundTrip

namespace MaskRoundTrip

/-- Vertices in this presentation are read in the order specified by σ. -/
def pull {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (graph n m).Adj (σ i) (σ j)
  symm := ⟨fun _ _ h => (graph n m).adj_symm h⟩
  loopless := ⟨fun i => (graph n m).loopless.irrefl (σ i)⟩

instance {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ) : DecidableRel (pull σ m).Adj :=
  fun i j => inferInstanceAs (Decidable ((graph n m).Adj (σ i) (σ j)))

def relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ) : ℕ := encodeGraph (pull σ m)

theorem relabel_adj {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ) (i j : Fin n) :
    (graph n (relabel σ m)).Adj i j ↔ (graph n m).Adj (σ i) (σ j) := by
  unfold relabel
  rw [decode_encode]
  rfl

private theorem same_encoding {n : ℕ} {G H : SimpleGraph (Fin n)}
    [i : DecidableRel G.Adj] [j : DecidableRel H.Adj] (h : G = H) :
    encodeGraph G = encodeGraph H := by
  subst H
  cases Subsingleton.elim i j
  rfl

theorem compose_relabel {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (m : ℕ) :
    relabel τ (relabel σ m) = relabel (τ.trans σ) m := by
  apply same_encoding
  ext i j
  exact relabel_adj σ m (τ i) (τ j)

theorem inverse_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ) :
    relabel σ.symm (relabel σ m) = m % 2^(n*(n-1)/2) := by
  rw [← encode_decode n m]
  apply same_encoding
  ext i j
  change (graph n (relabel σ m)).Adj (σ.symm i) (σ.symm j) ↔ (graph n m).Adj i j
  simpa using relabel_adj σ m (σ.symm i) (σ.symm j)

def properMaps (q n m : ℕ) := {c : Fin n → Fin q // ∀ i j, (graph n m).Adj i j → c i ≠ c j}

/-- Pulling colourings along σ gives a bijection even for an empty vertex set or palette. -/
def relabelColorings {n : ℕ} (σ : Equiv.Perm (Fin n)) (q m : ℕ) :
    properMaps q n m ≃ properMaps q n (relabel σ m) where
  toFun c := ⟨fun i => c.val (σ i), fun i j h => c.property _ _ ((relabel_adj σ m i j).mp h)⟩
  invFun c := ⟨fun i => c.val (σ.symm i), fun i j h => c.property _ _
    ((relabel_adj σ m (σ.symm i) (σ.symm j)).mpr (by simpa using h))⟩
  left_inv c := by apply Subtype.ext; funext i; simp
  right_inv c := by apply Subtype.ext; funext i; simp

theorem relabel_count {n : ℕ} (σ : Equiv.Perm (Fin n)) (q m : ℕ) :
    Nat.card (properMaps q n m) = Nat.card (properMaps q n (relabel σ m)) :=
  Nat.card_congr (relabelColorings σ q m)

end MaskRoundTrip

namespace MaskRoundTrip.DeleteContract

private abbrev Good {V : Type} (q : ℕ) (H : SimpleGraph V) :=
  {f : V → Fin q // ∀ i j, H.Adj i j → f i ≠ f j}

def collapse {n : ℕ} (v : Fin n) : Fin (n+1) → Fin n := Fin.lastCases v id

private theorem fibre_colour {n q : ℕ} (v : Fin n) (f : Fin (n+1) → Fin q)
    (eq : f v.castSucc = f (Fin.last n)) (i : Fin (n+1)) :
    f (collapse v i).castSucc = f i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [collapse] using eq
  · simp [collapse]

private theorem distinct_at_edge {n : ℕ} (H : SimpleGraph (Fin (n+1))) (v : Fin n)
    (free : ¬ H.Adj v.castSucc (Fin.last n)) (i j : Fin (n+1)) (e : H.Adj i j) :
    collapse v i ≠ collapse v j := by
  revert e
  refine Fin.lastCases ?_ (fun a => ?_) i
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · simp
    · intro edge h
      have vb : v = b := by simpa [collapse] using h
      subst b
      exact free (H.adj_symm edge)
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · intro edge h
      have av : a = v := by simpa [collapse] using h
      subst a
      exact free edge
    · intro edge h
      have ab : a = b := by simpa [collapse] using h
      subst b
      exact H.loopless.irrefl _ edge

def contracted {n : ℕ} (H : SimpleGraph (Fin (n+1))) (v : Fin n) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ∃ a b, H.Adj a b ∧ collapse v a = i ∧ collapse v b = j
  symm := ⟨by rintro i j ⟨ne,a,b,e,rfl,rfl⟩; exact ⟨ne.symm,b,a,H.adj_symm e,rfl,rfl⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def inserted {n : ℕ} (H : SimpleGraph (Fin (n+1))) (v : Fin n) : SimpleGraph (Fin (n+1)) where
  Adj i j := H.Adj i j ∨ (i = v.castSucc ∧ j = Fin.last n) ∨ (i = Fin.last n ∧ j = v.castSucc)
  symm := ⟨by rintro i j (e | e | e); exact Or.inl (H.adj_symm e); exact Or.inr (Or.inr e.symm); exact Or.inr (Or.inl e.symm)⟩
  loopless := ⟨by
    intro i h
    rcases h with h | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact H.loopless.irrefl _ h
    · exact Fin.castSucc_ne_last v (h1.symm.trans h2)
    · exact Fin.castSucc_ne_last v (h2.symm.trans h1)⟩

private def same {n q : ℕ} {H : SimpleGraph (Fin (n+1))} (v : Fin n) (f : Good q H) :=
  f.val v.castSucc = f.val (Fin.last n)

private def collapsedColour {n q : ℕ} (H : SimpleGraph (Fin (n+1))) (v : Fin n)
    (free : ¬ H.Adj v.castSucc (Fin.last n)) :
    {f : Good q H // same v f} ≃ Good q (contracted H v) where
  toFun s := ⟨fun i => s.val.val i.castSucc, by
    rintro i j ⟨_,a,b,e,rfl,rfl⟩
    change s.val.val (collapse v a).castSucc ≠ s.val.val (collapse v b).castSucc
    rw [fibre_colour v s.val.val s.property a,fibre_colour v s.val.val s.property b]
    exact s.val.property _ _ e⟩
  invFun f := ⟨⟨fun i => f.val (collapse v i),fun i j e => f.property _ _
    ⟨distinct_at_edge H v free i j e,i,j,e,rfl,rfl⟩⟩,by simp [same,collapse]⟩
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact fibre_colour v s.val.val s.property i
  right_inv f := by
    apply Subtype.ext
    funext i
    simp [collapse]

private def insertedColour {n q : ℕ} (H : SimpleGraph (Fin (n+1))) (v : Fin n) :
    {f : Good q H // ¬ same v f} ≃ Good q (inserted H v) where
  toFun s := ⟨s.val.val,by
    rintro i j (e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact s.val.property _ _ e
    · exact s.property
    · exact Ne.symm s.property⟩
  invFun f := ⟨⟨f.val,fun i j e => f.property i j (Or.inl e)⟩,f.property _ _ (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def partition (α : Type) (P : α → Prop) : α ≃ ({a // P a} ⊕ {a // ¬P a}) := by
  classical
  exact {
    toFun := fun a => if h : P a then Sum.inl ⟨a,h⟩ else Sum.inr ⟨a,h⟩
    invFun := Sum.elim Subtype.val Subtype.val
    left_inv := by intro a; by_cases h : P a <;> simp [h]
    right_inv := by rintro (⟨a,ha⟩ | ⟨a,ha⟩) <;> simp [ha] }

theorem graph_count {n q : ℕ} (H : SimpleGraph (Fin (n+1))) (v : Fin n)
    (free : ¬ H.Adj v.castSucc (Fin.last n)) :
    Nat.card (Good q H) = Nat.card (Good q (contracted H v)) + Nat.card (Good q (inserted H v)) := by
  let e := (partition (Good q H) (same v)).trans
    (Equiv.sumCongr (collapsedColour H v free) (insertedColour H v))
  simpa only [Nat.card_sum] using Nat.card_congr e

instance {n m : ℕ} (v : Fin n) : DecidableRel (contracted (graph (n+1) m) v).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ ∃ a b, (graph (n+1) m).Adj a b ∧ collapse v a = i ∧ collapse v b = j))

instance {n m : ℕ} (v : Fin n) : DecidableRel (inserted (graph (n+1) m) v).Adj :=
  fun i j => inferInstanceAs (Decidable ((graph (n+1) m).Adj i j ∨ (i = v.castSucc ∧ j = Fin.last n) ∨ (i = Fin.last n ∧ j = v.castSucc)))

def contractMask {n : ℕ} (v : Fin n) (m : ℕ) := encodeGraph (contracted (graph (n+1) m) v)
def insertMask {n : ℕ} (v : Fin n) (m : ℕ) := encodeGraph (inserted (graph (n+1) m) v)
noncomputable def count (q n m : ℕ) := Nat.card (Good q (graph n m))

theorem mask_count {n : ℕ} (v : Fin n) (q m : ℕ) (free : ¬ (graph (n+1) m).Adj v.castSucc (Fin.last n)) :
    count q (n+1) m = count q n (contractMask v m) + count q (n+1) (insertMask v m) := by
  unfold count contractMask insertMask
  rw [decode_encode,decode_encode]
  exact graph_count (graph (n+1) m) v free

end MaskRoundTrip.DeleteContract

namespace MaskRoundTrip.DeleteContract

/-- Move an arbitrary endpoint to the distinguished last position. -/
def moveLast {n : ℕ} (b : Fin (n+1)) := Equiv.swap b (Fin.last n)

private theorem target_last {n : ℕ} (b : Fin (n+1)) : moveLast b (Fin.last n) = b := by
  simp [moveLast]

private theorem endpoint_pos {n : ℕ} {a b : Fin (n+1)} (h : a ≠ b) :
    ((moveLast b).symm a).val < n := by
  let i := (moveLast b).symm a
  have ne : i ≠ Fin.last n := by
    intro e
    apply h
    calc a = moveLast b i := ((moveLast b).apply_symm_apply a).symm
         _ = b := (congrArg (moveLast b) e).trans (target_last b)
  change i.val < n
  have hn := i.isLt
  by_contra nl
  apply ne
  apply Fin.ext
  change i.val = n
  omega

def otherPosition {n : ℕ} {a b : Fin (n+1)} (h : a ≠ b) : Fin n :=
  ⟨((moveLast b).symm a).val,endpoint_pos h⟩

private theorem source_at {n : ℕ} {a b : Fin (n+1)} (h : a ≠ b) :
    moveLast b (otherPosition h).castSucc = a := by
  have e : (otherPosition h).castSucc = (moveLast b).symm a := Fin.ext rfl
  rw [e,Equiv.apply_symm_apply]

/-- The labels of the contraction follow the swap that moves b into the last slot. -/
def contractAt {n : ℕ} {a b : Fin (n+1)} (h : a ≠ b) (m : ℕ) : ℕ :=
  contractMask (otherPosition h) (relabel (moveLast b) m)

/-- The insertion branch restores the original physical vertex labels. -/
def insertAt {n : ℕ} {a b : Fin (n+1)} (h : a ≠ b) (m : ℕ) : ℕ :=
  relabel (moveLast b).symm (insertMask (otherPosition h) (relabel (moveLast b) m))

private theorem count_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (q m : ℕ) :
    count q n m = count q n (relabel σ m) := relabel_count σ q m

theorem count_arbitrary {n : ℕ} (a b : Fin (n+1)) (h : a ≠ b) (q m : ℕ)
    (free : ¬ (graph (n+1) m).Adj a b) :
    count q (n+1) m = count q n (contractAt h m) + count q (n+1) (insertAt h m) := by
  let σ := moveLast b
  let v := otherPosition h
  have free' : ¬ (graph (n+1) (relabel σ m)).Adj v.castSucc (Fin.last n) := by
    intro e
    apply free
    simpa only [σ,v,source_at h,target_last] using (relabel_adj σ m v.castSucc (Fin.last n)).mp e
  exact (count_relabel σ q m).trans <| (mask_count v q (relabel σ m) free').trans <|
    congrArg (fun x => count q n (contractAt h m) + x) (count_relabel σ.symm q (insertMask v (relabel σ m)))

theorem insertAt_adj {n : ℕ} (a b : Fin (n+1)) (h : a ≠ b) (m : ℕ) (i j : Fin (n+1)) :
    (graph (n+1) (insertAt h m)).Adj i j ↔
      (graph (n+1) m).Adj i j ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  let σ := moveLast b
  let v := otherPosition h
  have left (k : Fin (n+1)) : σ.symm k = v.castSucc ↔ k = a := by
    rw [← σ.apply_eq_iff_eq,Equiv.apply_symm_apply]
    exact Iff.rfl.trans (by rw [show σ v.castSucc = a from source_at h])
  have right (k : Fin (n+1)) : σ.symm k = Fin.last n ↔ k = b := by
    rw [← σ.apply_eq_iff_eq,Equiv.apply_symm_apply]
    exact Iff.rfl.trans (by rw [show σ (Fin.last n) = b from target_last b])
  change (graph (n+1) (relabel σ.symm (insertMask v (relabel σ m)))).Adj i j ↔ _
  rw [relabel_adj]
  unfold insertMask
  rw [decode_encode]
  change ((graph (n+1) (relabel σ m)).Adj (σ.symm i) (σ.symm j) ∨
    (σ.symm i = v.castSucc ∧ σ.symm j = Fin.last n) ∨ (σ.symm i = Fin.last n ∧ σ.symm j = v.castSucc)) ↔ _
  simp only [relabel_adj,Equiv.apply_symm_apply,left,right]

end MaskRoundTrip.DeleteContract

namespace MaskRoundTrip.DeleteContract

def holes (n m : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ ¬ (graph n m).Adj p.1 p.2

private theorem hole_iff {n m : ℕ} {a b : Fin n} :
    (a,b) ∈ holes n m ↔ a < b ∧ ¬ (graph n m).Adj a b := by simp [holes]


end MaskRoundTrip.DeleteContract

namespace MaskRoundTrip.DeleteContract

private def forbidden {q n m : ℕ} (S : Finset (Fin n)) (c : Good q (graph n m)) : Finset (Fin q) :=
  S.image c.val

private def smallerColour {n m s q : ℕ}
    (restrict : ∀ i j : Fin n, (graph n s).Adj i j ↔ (graph (n+1) m).Adj i.castSucc j.castSucc)
    (c : Good q (graph (n+1) m)) : Good q (graph n s) :=
  ⟨fun i => c.val i.castSucc,fun i j h => c.property _ _ ((restrict i j).mp h)⟩

private theorem sigmaSubExt {A B : Type} (P : A → B → Prop)
    {u v : Σ a : A, {x : B // P a x}} (h : u.1 = v.1) (val : u.2.val = v.2.val) :
    u = v := by
  rcases u with ⟨a,x⟩
  rcases v with ⟨b,y⟩
  dsimp only at h val
  subst b
  exact congrArg (Sigma.mk a) (Subtype.ext val)

private def extensionEquiv {n m s q : ℕ} (S : Finset (Fin n))
    (restrict : ∀ i j : Fin n, (graph n s).Adj i j ↔ (graph (n+1) m).Adj i.castSucc j.castSucc)
    (last : ∀ i : Fin n, i ∈ S ↔ (graph (n+1) m).Adj i.castSucc (Fin.last n)) :
    Good q (graph (n+1) m) ≃ (Σ c : Good q (graph n s), ↥((forbidden S c)ᶜ)) where
  toFun c := ⟨smallerColour restrict c,⟨c.val (Fin.last n),by
    simp only [Finset.mem_compl,forbidden,Finset.mem_image]
    rintro ⟨i,hi,e⟩
    exact c.property _ _ ((last i).mp hi) e⟩⟩
  invFun p := ⟨Fin.lastCases p.2.val p.1.val,by
    have avoid (i : Fin n) (h : i ∈ S) : p.1.val i ≠ p.2.val := by
      intro eqn
      exact (Finset.mem_compl.mp p.2.property) (Finset.mem_image.mpr ⟨i,h,eqn⟩)
    intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i
    · refine Fin.lastCases ?_ (fun b => ?_) j
      · simp
      · intro e
        simpa using (avoid b ((last b).mpr ((graph _ _).adj_symm e))).symm
    · refine Fin.lastCases ?_ (fun b => ?_) j
      · intro e
        simpa using avoid a ((last a).mpr e)
      · intro e
        simpa using p.1.property a b ((restrict a b).mpr e)⟩
  left_inv c := by
    apply Subtype.ext
    funext i
    exact Fin.lastCases (by simp) (fun j => by simp [smallerColour]) i
  right_inv p := by
    apply sigmaSubExt (fun c x => x ∈ (forbidden S c)ᶜ)
    · apply Subtype.ext
      funext j
      simp [smallerColour]
    · simp

/-- Removing a vertex whose neighbors form a clique multiplies the remaining
colouring count by exactly the number of unused neighbor colours. -/
theorem simplicial_price {n m s : ℕ} (q : ℕ) (S : Finset (Fin n))
    (restrict : ∀ i j : Fin n, (graph n s).Adj i j ↔ (graph (n+1) m).Adj i.castSucc j.castSucc)
    (last : ∀ i : Fin n, i ∈ S ↔ (graph (n+1) m).Adj i.castSucc (Fin.last n))
    (clique : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (graph n s).Adj i j) :
    count q (n+1) m = count q n s * (q-S.card) := by
  classical
  letI := Fintype.ofFinite (Good q (graph n s))
  have sz (c : Good q (graph n s)) : Fintype.card ↥((forbidden S c)ᶜ) = q - S.card := by
    have inj : Set.InjOn c.val (↑S : Set (Fin n)) := by
      intro a ha b hb eqn
      by_contra ne
      exact c.property _ _ (clique _ ha _ hb ne) eqn
    rw [Fintype.card_coe,Finset.card_compl,Fintype.card_fin]
    rw [forbidden,Finset.card_image_of_injOn inj]
  unfold count
  rw [Nat.card_congr (extensionEquiv (q:=q) S restrict last),
    Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [sz,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  congr 1

end MaskRoundTrip.DeleteContract

namespace MaskRoundTrip.DeleteContract

private theorem rename_price {n m s : ℕ} (q : ℕ) (f g : Fin n → Fin n)
    (li : ∀ i, g (f i) = i) (ri : ∀ i, f (g i) = i)
    (edges : ∀ i j, (graph n s).Adj i j ↔ (graph n m).Adj (f i) (f j)) :
    count q n m = count q n s := by
  let σ : Equiv.Perm (Fin n) := ⟨f,g,li,ri⟩
  have matchG : graph n (relabel σ m) = graph n s := by
    ext i j
    exact (relabel_adj σ m i j).trans (edges i j).symm
  unfold count
  rw [← matchG]
  exact relabel_count σ q m

private theorem left_rename (q : ℕ) : count q 8 237816259 = count q 8 11556727 :=
  rename_price q ![0,1,4,5,7,6,3,2] ![0,1,7,6,2,3,5,4] (by decide) (by decide) (by decide)

private theorem left_6 (q : ℕ) : count q 6 22391 = count q 5 887 * (q-3) := by
  have h := simplicial_price (m:=22391) (s:=887) q ({0,2,4} : Finset (Fin 5)) (by decide) (by decide) (by decide)
  simpa using h

private theorem left_7 (q : ℕ) : count q 7 1070967 = count q 6 22391 * (q-1) := by
  have h := simplicial_price (m:=1070967) (s:=22391) q ({5} : Finset (Fin 6)) (by decide) (by decide) (by decide)
  simpa using h

private theorem left_8 (q : ℕ) : count q 8 11556727 = count q 7 1070967 * (q-2) := by
  have h := simplicial_price (m:=11556727) (s:=1070967) q ({0,2} : Finset (Fin 7)) (by decide) (by decide) (by decide)
  simpa using h

private theorem right_rename (q : ℕ) : count q 8 30619196 = count q 8 21045111 :=
  rename_price q ![1,3,2,5,6,7,4,0] ![7,0,2,1,6,3,4,5] (by decide) (by decide) (by decide)

private theorem right_6 (q : ℕ) : count q 6 8055 = count q 5 887 * (q-3) := by
  have h := simplicial_price (m:=8055) (s:=887) q ({0,1,2} : Finset (Fin 5)) (by decide) (by decide) (by decide)
  simpa using h

private theorem right_7 (q : ℕ) : count q 7 73591 = count q 6 8055 * (q-1) := by
  have h := simplicial_price (m:=73591) (s:=8055) q ({1} : Finset (Fin 6)) (by decide) (by decide) (by decide)
  simpa using h

private theorem right_8 (q : ℕ) : count q 8 21045111 = count q 7 73591 * (q-2) := by
  have h := simplicial_price (m:=21045111) (s:=73591) q ({1,3} : Finset (Fin 7)) (by decide) (by decide) (by decide)
  simpa using h

theorem eight_equal (q : ℕ) : count q 8 237816259 = count q 8 30619196 := by
  rw [left_rename,right_rename,left_8,left_7,left_6,right_8,right_7,right_6]

private def leafAtBig (m : ℕ) : Prop :=
  ∃ i j : Fin 8, (graph 8 m).Adj i j ∧
    (∀ x : Fin 8, (graph 8 m).Adj i x → x = j) ∧
    5 ≤ (Finset.univ.filter (fun x => (graph 8 m).Adj j x)).card

private instance (m : ℕ) : Decidable (leafAtBig m) := by unfold leafAtBig; infer_instance

private theorem leaf_transport {a b : ℕ} (e : graph 8 a ≃g graph 8 b) :
    leafAtBig a → leafAtBig b := by
  rintro ⟨i,j,hij,uniq,large⟩
  refine ⟨e i,e j,e.map_rel_iff.mpr hij,?_,?_⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := e.surjective x
    exact congrArg e (uniq y (e.map_rel_iff.mp hx))
  · let S := Finset.univ.filter fun x => (graph 8 a).Adj j x
    let T := Finset.univ.filter fun x => (graph 8 b).Adj (e j) x
    have sub : S.map e.toEquiv.toEmbedding ⊆ T := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.map_rel_iff.mpr (Finset.mem_filter.mp hy).2⟩
    exact large.trans (by simpa [S,T] using Finset.card_le_card sub)

theorem eight_nonisomorphic : IsEmpty (graph 8 237816259 ≃g graph 8 30619196) := by
  refine ⟨fun e => ?_⟩
  exact (by decide : ¬ leafAtBig 237816259) (leaf_transport e.symm (by decide : leafAtBig 30619196))

theorem eight_are_complements : graph 8 30619196 = (graph 8 237816259)ᶜ := by
  ext i j
  exact ((by decide : ∀ i j : Fin 8,
    (graph 8 30619196).Adj i j ↔ i ≠ j ∧ ¬ (graph 8 237816259).Adj i j) i j)

end MaskRoundTrip.DeleteContract

namespace MaskRoundTrip.DeleteContract
namespace Nine
private theorem alpha_rename (q : ℕ) : count q 9 4028733375 = count q 9 4055995519 :=
  rename_price q ![0,1,2,3,7,5,6,4,8] ![0,1,2,3,7,5,6,4,8] (by decide) (by decide) (by decide)
private theorem alpha_6 (q : ℕ) : count q 6 5247 = count q 5 127 * (q-2) := by
  have h := simplicial_price (m:=5247) (s:=127) q ({0,2} : Finset (Fin 5)) (by decide) (by decide) (by decide)
  have card : ({0,2} : Finset (Fin 5)).card = 2 := by decide
  rwa [card] at h
private theorem alpha_7 (q : ℕ) : count q 7 103551 = count q 6 5247 * (q-2) := by
  have h := simplicial_price (m:=103551) (s:=5247) q ({0,1} : Finset (Fin 6)) (by decide) (by decide) (by decide)
  have card : ({0,1} : Finset (Fin 6)).card = 2 := by decide
  rwa [card] at h
private theorem alpha_8 (q : ℕ) : count q 8 29463679 = count q 7 103551 * (q-3) := by
  have h := simplicial_price (m:=29463679) (s:=103551) q ({1,2,3} : Finset (Fin 7)) (by decide) (by decide) (by decide)
  have card : ({1,2,3} : Finset (Fin 7)).card = 3 := by decide
  rwa [card] at h
private theorem alpha_9 (q : ℕ) : count q 9 4055995519 = count q 8 29463679 * (q-4) := by
  have h := simplicial_price (m:=4055995519) (s:=29463679) q ({0,1,2,3} : Finset (Fin 8)) (by decide) (by decide) (by decide)
  have card : ({0,1,2,3} : Finset (Fin 8)).card = 4 := by decide
  rwa [card] at h
private theorem beta_rename (q : ℕ) : count q 9 64690743360 = count q 9 4056295551 :=
  rename_price q ![4,5,6,7,0,1,2,3,8] ![4,5,6,7,0,1,2,3,8] (by decide) (by decide) (by decide)
private theorem beta_6 (q : ℕ) : count q 6 10367 = count q 5 127 * (q-2) := by
  have h := simplicial_price (m:=10367) (s:=127) q ({1,3} : Finset (Fin 5)) (by decide) (by decide) (by decide)
  have card : ({1,3} : Finset (Fin 5)).card = 2 := by decide
  rwa [card] at h
private theorem beta_7 (q : ℕ) : count q 7 403583 = count q 6 10367 * (q-2) := by
  have h := simplicial_price (m:=403583) (s:=10367) q ({2,3} : Finset (Fin 6)) (by decide) (by decide) (by decide)
  have card : ({2,3} : Finset (Fin 6)).card = 2 := by decide
  rwa [card] at h
private theorem beta_8 (q : ℕ) : count q 8 29763711 = count q 7 403583 * (q-3) := by
  have h := simplicial_price (m:=29763711) (s:=403583) q ({1,2,3} : Finset (Fin 7)) (by decide) (by decide) (by decide)
  have card : ({1,2,3} : Finset (Fin 7)).card = 3 := by decide
  rwa [card] at h
private theorem beta_9 (q : ℕ) : count q 9 4056295551 = count q 8 29763711 * (q-4) := by
  have h := simplicial_price (m:=4056295551) (s:=29763711) q ({0,1,2,3} : Finset (Fin 8)) (by decide) (by decide) (by decide)
  have card : ({0,1,2,3} : Finset (Fin 8)).card = 4 := by decide
  rwa [card] at h
theorem nine_equal (q : ℕ) : count q 9 4028733375 = count q 9 64690743360 := by
  rw [alpha_rename,beta_rename,alpha_9,alpha_8,alpha_7,alpha_6,beta_9,beta_8,beta_7,beta_6]
private def leafAtBig (m : ℕ) : Prop :=
  ∃ i j : Fin 9, (graph 9 m).Adj i j ∧
    (∀ x : Fin 9, (graph 9 m).Adj i x → x = j) ∧
    6 ≤ (Finset.univ.filter (fun x => (graph 9 m).Adj j x)).card

private instance (m : ℕ) : Decidable (leafAtBig m) := by unfold leafAtBig; infer_instance

private theorem leaf_transport {a b : ℕ} (e : graph 9 a ≃g graph 9 b) :
    leafAtBig a → leafAtBig b := by
  rintro ⟨i,j,hij,uniq,large⟩
  refine ⟨e i,e j,e.map_rel_iff.mpr hij,?_,?_⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := e.surjective x
    exact congrArg e (uniq y (e.map_rel_iff.mp hx))
  · let S := Finset.univ.filter fun x => (graph 9 a).Adj j x
    let T := Finset.univ.filter fun x => (graph 9 b).Adj (e j) x
    have sub : S.map e.toEquiv.toEmbedding ⊆ T := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.map_rel_iff.mpr (Finset.mem_filter.mp hy).2⟩
    exact large.trans (by simpa [S,T] using Finset.card_le_card sub)

theorem nine_nonisomorphic : IsEmpty (graph 9 64690743360 ≃g graph 9 4028733375) := by
  refine ⟨fun e => ?_⟩
  exact (by decide : ¬ leafAtBig 64690743360) (leaf_transport e.symm (by decide : leafAtBig 4028733375))

theorem nine_are_complements : graph 9 4028733375 = (graph 9 64690743360)ᶜ := by
  ext i j
  exact ((by decide : ∀ i j : Fin 9,
    (graph 9 4028733375).Adj i j ↔ i ≠ j ∧ ¬ (graph 9 64690743360).Adj i j) i j)

end Nine
end MaskRoundTrip.DeleteContract


namespace ComplementPath

def path : SimpleGraph (Fin 4) where
  Adj i j := i.val+1 = j.val ∨ j.val+1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by rcases h with h|h <;> omega⟩

private def middle (i : Fin 4) := i = 1 ∨ i = 2

private instance : DecidableRel path.Adj := fun i j =>
  inferInstanceAs (Decidable (i.val+1=j.val ∨ j.val+1=i.val))
private instance (i : Fin 4) : Decidable (middle i) :=
  inferInstanceAs (Decidable (i=1 ∨ i=2))

variable {V W K K' : Type}

def rel (G : SimpleGraph V) : V ⊕ Fin 4 → V ⊕ Fin 4 → Prop
  | .inl v,.inl w => G.Adj v w
  | .inl _,.inr j | .inr j,.inl _ => middle j
  | .inr i,.inr j => path.Adj i j

def lift (G : SimpleGraph V) : SimpleGraph (V ⊕ Fin 4) where
  Adj := rel G
  symm := ⟨by rintro (v|i) (w|j) h
              · exact G.adj_symm h
              · exact h
              · exact h
              · exact path.adj_symm h⟩
  loopless := ⟨by rintro (v|i) h
                  · exact G.loopless.irrefl v h
                  · exact path.loopless.irrefl i h⟩

private def perm : Equiv.Perm (Fin 4) :=
  ⟨![2,0,3,1],![1,3,0,2],by decide,by decide⟩

private theorem path_comp (i j : Fin 4) :
    (perm i ≠ perm j ∧ ¬ path.Adj (perm i) (perm j)) ↔ path.Adj i j :=
  (by decide : ∀ i j : Fin 4,
    (perm i ≠ perm j ∧ ¬ ((perm i).val+1=(perm j).val ∨ (perm j).val+1=(perm i).val)) ↔
       (i.val+1=j.val ∨ j.val+1=i.val)) i j

private theorem midd_comp (i : Fin 4) : ¬middle (perm i) ↔ middle i :=
  (by decide : ∀ i : Fin 4, ¬(perm i=1 ∨ perm i=2) ↔ i=1 ∨ i=2) i

def complementIso (G : SimpleGraph V) : lift Gᶜ ≃g (lift G)ᶜ where
  toEquiv := Equiv.sumCongr (Equiv.refl V) perm
  map_rel_iff' := by
    rintro (v|i) (w|j)
    · change (Sum.inl v ≠ (Sum.inl w : V ⊕ Fin 4) ∧ ¬ G.Adj v w) ↔ v ≠ w ∧ ¬ G.Adj v w
      simp
    · change (Sum.inl v ≠ (Sum.inr (perm j) : V ⊕ Fin 4) ∧ ¬ middle (perm j)) ↔ middle j
      simpa using midd_comp j
    · change (Sum.inr (perm i) ≠ (Sum.inl w : V ⊕ Fin 4) ∧ ¬ middle (perm i)) ↔ middle i
      simpa using midd_comp i
    · change (Sum.inr (perm i) ≠ (Sum.inr (perm j) : V ⊕ Fin 4) ∧ ¬ path.Adj (perm i) (perm j)) ↔ path.Adj i j
      simpa using path_comp i j

def Colour (G : SimpleGraph V) (K : Type) :=
  {c : V → K // ∀ i j, G.Adj i j → c i ≠ c j}

private def palette (G : SimpleGraph V) (e : K ≃ K') : Colour G K ≃ Colour G K' where
  toFun c := ⟨e ∘ c.val,fun i j hij eqn => c.property i j hij (e.injective eqn)⟩
  invFun c := ⟨e.symm ∘ c.val,fun i j hij eqn => c.property i j hij (e.symm.injective eqn)⟩
  left_inv c := by apply Subtype.ext;funext x;simp
  right_inv c := by apply Subtype.ext;funext x;simp

private def free (s : Colour path K) := {x : K // x ≠ s.val 1 ∧ x ≠ s.val 2}

private def pathColour (G : SimpleGraph V) (c : Colour (lift G) K) : Colour path K :=
  ⟨fun i => c.val (.inr i),fun i j h => c.property _ _ h⟩

private def pieces (G : SimpleGraph V) :
    Colour (lift G) K ≃ (Σ s : Colour path K, Colour G (free s)) where
  toFun c := ⟨pathColour G c,⟨fun v => ⟨c.val (.inl v),
    c.property _ _ (show (lift G).Adj (.inl v) (.inr 1) from Or.inl rfl),
    c.property _ _ (show (lift G).Adj (.inl v) (.inr 2) from Or.inr rfl)⟩,
    fun i j h eqn => c.property _ _ (show (lift G).Adj (.inl i) (.inl j) from h) (congrArg Subtype.val eqn)⟩⟩
  invFun p := ⟨Sum.elim (fun v => (p.2.val v).val) p.1.val,by
    rintro (v|i) (w|j) h
    · exact fun eqn => p.2.property _ _ h (Subtype.ext eqn)
    · rcases h with h|h <;> subst j
      · exact (p.2.val v).property.1
      · exact (p.2.val v).property.2
    · rcases h with h|h <;> subst i
      · exact (p.2.val w).property.1.symm
      · exact (p.2.val w).property.2.symm
    · exact p.1.property _ _ h⟩
  left_inv c := by apply Subtype.ext;funext x;cases x <;> rfl
  right_inv p := by rcases p with ⟨⟨s,h⟩,⟨c,hc⟩⟩;rfl

def SameCounts (G : SimpleGraph V) (J : SimpleGraph W) :=
  ∀ q : ℕ, Nat.card (Colour G (Fin q)) = Nat.card (Colour J (Fin q))

private instance finiteColour (G : SimpleGraph V) (K : Type) [Finite V] [Finite K] :
    Finite (Colour G K) := inferInstanceAs (Finite {c : V → K // ∀ i j, G.Adj i j → c i ≠ c j})

private instance finiteFree [Finite K] (s : Colour path K) : Finite (free s) :=
  inferInstanceAs (Finite {x : K // x ≠ s.val 1 ∧ x ≠ s.val 2})

theorem lift_counts [Finite V] [Finite W] (G : SimpleGraph V) (J : SimpleGraph W) (same : SameCounts G J) :
    SameCounts (lift G) (lift J) := by
  classical
  intro q
  letI (s : Colour path (Fin q)) : Fintype (free s) := Fintype.ofFinite _
  have each (s : Colour path (Fin q)) : Nat.card (Colour G (free s)) = Nat.card (Colour J (free s)) := by
    let e := Fintype.equivFin (free s)
    exact (Nat.card_congr (palette G e)).trans
      ((same _).trans (Nat.card_congr (palette J e)).symm)
  rw [Nat.card_congr (pieces (K:=Fin q) G),Nat.card_congr (pieces (K:=Fin q) J)]
  letI : Fintype (Colour path (Fin q)) := Fintype.ofFinite _
  rw [Nat.card_sigma,Nat.card_sigma]
  exact Finset.sum_congr rfl (fun s _ => each s)

def Leaf (G : SimpleGraph V) (i : V) :=
  ∃ j, G.Adj i j ∧ ∀ w, G.Adj i w → w=j

def Old (G : SimpleGraph V) (i : V) :=
  ¬ Leaf G i ∧ ∀ j, G.Adj i j → ¬ Leaf G j

private theorem inl_many (G : SimpleGraph V) (v : V) : ¬ Leaf (lift G) (.inl v) := by
  rintro ⟨j,_,only⟩
  have h := (only (.inr 1) (Or.inl rfl)).trans (only (.inr 2) (Or.inr rfl)).symm
  exact (by decide : (1 : Fin 4) ≠ 2) (Sum.inr.inj h)

private theorem middle_many (G : SimpleGraph V) (i : Fin 4) (h : middle i) : ¬ Leaf (lift G) (.inr i) := by
  rintro ⟨j,_,only⟩
  rcases h with h|h <;> subst i
  · have eqn := (only (.inr 0) (Or.inr rfl)).trans (only (.inr 2) (Or.inl rfl)).symm
    exact (by decide : (0 : Fin 4) ≠ 2) (Sum.inr.inj eqn)
  · have eqn := (only (.inr 1) (Or.inr rfl)).trans (only (.inr 3) (Or.inl rfl)).symm
    exact (by decide : (1 : Fin 4) ≠ 3) (Sum.inr.inj eqn)

private theorem inl_old (G : SimpleGraph V) (v : V) : Old (lift G) (.inl v) := by
  refine ⟨inl_many G v,?_⟩
  rintro (w|j) h
  · exact inl_many G w
  · exact middle_many G j h

private theorem endpoint (G : SimpleGraph V) (i j : Fin 4) (cold : ¬ middle i)
    (adj : path.Adj i j) (uniq : ∀ k, path.Adj i k → k=j) : Leaf (lift G) (.inr i) := by
  refine ⟨.inr j,adj,?_⟩
  rintro (v|k) h
  · exact (cold h).elim
  · exact congrArg Sum.inr (uniq k h)

private theorem no_new_old (G : SimpleGraph V) (i : Fin 4) : ¬ Old (lift G) (.inr i) := by
  have a := endpoint G 0 1 (by decide) (Or.inl rfl) (by decide)
  have d := endpoint G 3 2 (by decide) (Or.inr rfl) (by decide)
  intro h
  fin_cases i
  · exact h.1 a
  · exact h.2 (.inr 0) (Or.inr rfl) a
  · exact h.2 (.inr 3) (Or.inl rfl) d
  · exact h.1 d

private theorem leafMap {G : SimpleGraph V} {J : SimpleGraph W} (e : G ≃g J) {i : V} :
    Leaf G i → Leaf J (e i) := by
  rintro ⟨j,h,only⟩
  refine ⟨e j,e.map_rel_iff.mpr h,?_⟩
  intro w hw
  obtain ⟨v,rfl⟩ := e.surjective w
  exact congrArg e (only v (e.map_rel_iff.mp hw))

private theorem oldMap {G : SimpleGraph V} {J : SimpleGraph W} (e : G ≃g J) {i : V}
    (h : Old G i) : Old J (e i) := by
  constructor
  · intro leaf
    exact h.1 (by simpa using leafMap e.symm leaf)
  · intro j adj leaf
    obtain ⟨v,rfl⟩ := e.surjective j
    exact h.2 v (e.map_rel_iff.mp adj) (by simpa using leafMap e.symm leaf)

private def extractOld (G : SimpleGraph V) (x : V ⊕ Fin 4) (old : Old (lift G) x) : V :=
  match x with
  | .inl v => v
  | .inr i => (no_new_old G i old).elim

private theorem putBack (G : SimpleGraph V) (x : V ⊕ Fin 4) (old : Old (lift G) x) :
    Sum.inl (extractOld G x old) = x := by
  cases x with
  | inl => rfl
  | inr i => exact (no_new_old G i old).elim

/-- Every isomorphism of the lifted graphs restricts to one of the original graphs. -/
def recoverIso (G : SimpleGraph V) (J : SimpleGraph W) (e : lift G ≃g lift J) : G ≃g J := by
  let f (v : V) := extractOld J (e (.inl v)) (oldMap e (inl_old G v))
  let g (w : W) := extractOld G (e.symm (.inl w)) (oldMap e.symm (inl_old J w))
  have fpos (v : V) : Sum.inl (f v) = e (.inl v) := putBack _ _ _
  have gpos (w : W) : Sum.inl (g w) = e.symm (.inl w) := putBack _ _ _
  let p : V ≃ W := ⟨f,g,fun v => Sum.inl.inj (by rw [gpos,fpos];simp),
                          fun w => Sum.inl.inj (by rw [fpos,gpos];simp)⟩
  refine { toEquiv := p, map_rel_iff' := ?_ }
  intro v w
  change (lift J).Adj (.inl (f v)) (.inl (f w)) ↔ (lift G).Adj (.inl v) (.inl w)
  rw [fpos,fpos,e.map_rel_iff]

end ComplementPath

namespace ComplementPath

variable {V W K : Type} {G : SimpleGraph V} {J : SimpleGraph W}

private def colourIso (e : G ≃g J) (K : Type) : Colour G K ≃ Colour J K where
  toFun c := ⟨c.val ∘ e.symm,fun i j h => c.property _ _ (e.symm.map_rel_iff.mpr h)⟩
  invFun c := ⟨c.val ∘ e,fun i j h => c.property _ _ (e.map_rel_iff.mpr h)⟩
  left_inv c := by apply Subtype.ext;funext x;simp
  right_inv c := by apply Subtype.ext;funext x;simp

def AtOrder (n : Nat) : Prop :=
  ∃ (X : Type) (t : Fintype X) (G : SimpleGraph X),
    @Fintype.card X t = n ∧ SameCounts G Gᶜ ∧ IsEmpty (G ≃g Gᶜ)

theorem four_more {n : Nat} (one : AtOrder n) : AtOrder (n+4) := by
  obtain ⟨X,t,G,card,counts,no⟩ := one
  letI := t
  refine ⟨X ⊕ Fin 4,inferInstance,lift G,?_,?_,?_⟩
  · simpa [card] using Fintype.card_sum (α:=X) (β:=Fin 4)
  · intro q
    exact (lift_counts G Gᶜ counts q).trans (Nat.card_congr (colourIso (complementIso G) (Fin q)))
  · refine ⟨fun e => no.false (recoverIso _ _ (e.trans (complementIso G).symm))⟩

theorem progression {n : Nat} (seed : AtOrder n) (k : Nat) : AtOrder (n+4*k) := by
  induction k with
  | zero => simpa using seed
  | succ k ih => simpa [Nat.mul_succ,Nat.add_assoc] using four_more ih

end ComplementPath

namespace ComplementPath

open MaskRoundTrip MaskRoundTrip.DeleteContract

private theorem seed {n m c : ℕ}
    (full : graph n c = (graph n m)ᶜ)
    (same : ∀ q, count q n m = count q n c)
    (no : IsEmpty (graph n m ≃g graph n c)) : AtOrder n := by
  refine ⟨Fin n,inferInstance,graph n m,Fintype.card_fin n,?_,?_⟩
  · intro q
    rw [← full]
    exact same q
  · rwa [← full]

theorem all_admissible (N : ℕ) (large : 8 ≤ N) (admit : N%4=0 ∨ N%4=1) : AtOrder N := by
  rcases admit with zero | one
  · have start : AtOrder 8 := seed eight_are_complements eight_equal eight_nonisomorphic
    have eqn : N = 8+4*((N-8)/4) := by omega
    rw [eqn];exact progression start _
  · have start : AtOrder 9 := seed
      Nine.nine_are_complements (fun q => (Nine.nine_equal q).symm) Nine.nine_nonisomorphic
    have eqn : N = 9+4*((N-9)/4) := by omega
    rw [eqn];exact progression start _

end ComplementPath

namespace MaskRoundTrip.DeleteContract
private theorem insert_holes {n m : ℕ} {a b : Fin (n+1)} (lt : a < b) :
    holes (n+1) (insertAt lt.ne m) = (holes (n+1) m).erase (a,b) := by
  ext ⟨i,j⟩
  simp only [hole_iff,Finset.mem_erase,insertAt_adj]
  have opp : i < j → i = b → j = a → False := by
    rintro ij rfl rfl
    exact (not_lt_of_ge lt.le) ij
  constructor
  · rintro ⟨ij,no⟩
    refine ⟨?_,ij,fun e => no (Or.inl e)⟩
    intro p
    exact no (Or.inr (Or.inl ⟨congrArg Prod.fst p,congrArg Prod.snd p⟩))
  · rintro ⟨diff,ij,no⟩
    refine ⟨ij,?_⟩
    rintro (e | ⟨h1,h2⟩ | ⟨h1,h2⟩)
    · exact no e
    · exact diff (Prod.ext h1 h2)
    · exact opp ij h1 h2

private theorem fewer_holes {n m : ℕ} {a b : Fin (n+1)} (lt : a < b) (free : ¬ (graph (n+1) m).Adj a b) :
    (holes (n+1) (insertAt lt.ne m)).card < (holes (n+1) m).card := by
  rw [insert_holes lt]
  exact Finset.card_erase_lt_of_mem (hole_iff.mpr ⟨lt,free⟩)

private def scanHoles (n m : ℕ) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i,j)).filter
    fun p => decide (p ∈ holes n m)

private theorem scan_mem {n m : ℕ} (p : Fin n × Fin n) : p ∈ scanHoles n m ↔ p ∈ holes n m := by
  rcases p with ⟨i,j⟩
  simp [scanHoles]

private theorem complete_price {n q m : ℕ} (full : scanHoles n m = []) :
    count q n m = q.descFactorial n := by
  have dense (a b : Fin n) (ne : a ≠ b) : (graph n m).Adj a b := by
    have forward (x y : Fin n) (xl : x < y) : (graph n m).Adj x y := by
      by_contra no
      have h := (scan_mem (m:=m) (x,y)).mpr (hole_iff.mpr ⟨xl,no⟩)
      simp [full] at h
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact forward a b lt
    · exact (graph n m).adj_symm (forward b a gt)
  let e : Good q (graph n m) ≃ (Fin n ↪ Fin q) := {
    toFun := fun c => ⟨c.val,fun a b eq => by
      by_contra ne
      exact c.property a b (dense a b ne) eq⟩
    invFun := fun f => ⟨f,fun a b edge eq => (graph n m).ne_of_adj edge (f.injective eq)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  unfold count
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_embedding_eq]
  simp

/-- A verified deletion–contraction evaluator. Its recursive calls either remove
one vertex or remove one missing edge from the current graph. -/
def certified (q : ℕ) : (n m : ℕ) → {c : ℕ // c = count q n m}
  | 0,m => ⟨1,by simpa only [Nat.descFactorial_zero] using (complete_price (q:=q) (n:=0) (m:=m) (by rfl)).symm⟩
  | n+1,m =>
    if h : scanHoles (n+1) m = [] then ⟨q.descFactorial (n+1),(complete_price h).symm⟩
    else
      let p := (scanHoles (n+1) m).head h
      have mem : p ∈ holes (n+1) m := (scan_mem p).mp (List.head_mem h)
      have info := hole_iff.mp mem
      let small := certified q n (contractAt info.1.ne m)
      let more := certified q (n+1) (insertAt info.1.ne m)
      ⟨small.val + more.val,by
        rw [small.property,more.property]
        exact (count_arbitrary p.1 p.2 info.1.ne q m info.2).symm⟩
termination_by n m => (n,(holes n m).card)
decreasing_by
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  · exact Prod.Lex.right _ (fewer_holes info.1 info.2)

def fastCount (q n m : ℕ) : ℕ := (certified q n m).val

theorem fastCount_correct (q n m : ℕ) : fastCount q n m = count q n m := (certified q n m).property

end MaskRoundTrip.DeleteContract

namespace MaskRoundTrip.DeleteContract

def evaluateBasis (q : ℕ) (levels : List ℕ) : ℕ :=
  (levels.map (fun d => q.descFactorial d)).sum

private theorem evaluate_append (q : ℕ) (a b : List ℕ) :
    evaluateBasis q (a++b) = evaluateBasis q a + evaluateBasis q b := by
  simp [evaluateBasis]

def BasisCertificate (n m : ℕ) := {levels : List ℕ //
    (∀ q, evaluateBasis q levels = count q n m) ∧
    (∀ d ∈ levels, d ≤ n) ∧ levels.count n = 1}

private theorem no_count (a : ℕ) (xs : List ℕ) (h : a ∉ xs) : xs.count a = 0 := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have different : b ≠ a := by intro e; subst b; exact h (by simp)
    have absent : a ∉ bs := fun ha => h (List.mem_cons_of_mem _ ha)
    simp [different,ih absent]

private def completeBasis (n m : ℕ) (h : scanHoles n m = []) : BasisCertificate n m :=
  ⟨[n],fun q => by simpa [evaluateBasis] using (complete_price (q:=q) h).symm,
    by simp,by simp⟩

def chromaticBasis : (n m : ℕ) → BasisCertificate n m
  | 0,m => completeBasis 0 m (by rfl)
  | n+1,m =>
    if full : scanHoles (n+1) m = [] then completeBasis _ _ full
    else
      let p := (scanHoles (n+1) m).head full
      have mem : p ∈ holes (n+1) m := (scan_mem p).mp (List.head_mem full)
      have info := hole_iff.mp mem
      let small := chromaticBasis n (contractAt info.1.ne m)
      let more := chromaticBasis (n+1) (insertAt info.1.ne m)
      have absent : n+1 ∉ small.val := by
        intro h
        have bound := small.property.2.1 _ h
        omega
      ⟨small.val ++ more.val, by
        intro q
        rw [evaluate_append,small.property.1,more.property.1]
        exact (count_arbitrary p.1 p.2 info.1.ne q m info.2).symm, by
        intro d hd
        rcases List.mem_append.mp hd with left | right
        · exact Nat.le_trans (small.property.2.1 _ left) (Nat.le_succ _)
        · exact more.property.2.1 _ right, by
        rw [List.count_append,no_count (n+1) small.val absent,more.property.2.2,Nat.zero_add]⟩
termination_by n m => (n,(holes n m).card)
decreasing_by
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  · exact Prod.Lex.right _ (fewer_holes info.1 info.2)

theorem chromaticBasis_correct (n m : ℕ) :
    (∀ q, evaluateBasis q (chromaticBasis n m).val = count q n m) ∧
    (∀ d ∈ (chromaticBasis n m).val, d ≤ n) ∧ (chromaticBasis n m).val.count n = 1 :=
  (chromaticBasis n m).property

end MaskRoundTrip.DeleteContract

namespace MaskRoundTrip.DeleteContract

private theorem count_cons_delta (a d : ℕ) (xs : List ℕ) :
    (a::xs).count d = xs.count d + (if a=d then 1 else 0) := by
  by_cases h : a=d
  · subst d; simp
  · simp [h]

theorem evaluate_by_counts (q : ℕ) (xs : List ℕ) :
    evaluateBasis q xs = ∑ d ∈ Finset.range (q+1), xs.count d * q.descFactorial d := by
  induction xs with
  | nil => simp [evaluateBasis]
  | cons a xs ih =>
    change q.descFactorial a + evaluateBasis q xs = _
    simp_rw [count_cons_delta,Nat.add_mul]
    rw [Finset.sum_add_distrib,← ih]
    have extra : (∑ d ∈ Finset.range (q+1), (if a=d then 1 else 0) * q.descFactorial d) =
        q.descFactorial a := by
      simp_rw [ite_mul,one_mul,zero_mul]
      by_cases small : a ≤ q
      · simp [Finset.sum_ite_eq,small]
      · have z := Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge small)
        simp [Finset.sum_ite_eq,small,z]
    rw [extra,Nat.add_comm]

/-- The n palette sizes strictly below n suffice, since the top coefficient is fixed. -/
theorem sample_complete (n a b : ℕ) (samples : ∀ q<n, count q n a = count q n b) :
    (∀ d, (chromaticBasis n a).val.count d = (chromaticBasis n b).val.count d) ∧
    (∀ q, count q n a = count q n b) := by
  let A := (chromaticBasis n a).val
  let B := (chromaticBasis n b).val
  have ac := (chromaticBasis n a).property
  have bc := (chromaticBasis n b).property
  have first (d : ℕ) : d<n → A.count d = B.count d := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd
      have eqn : evaluateBasis d A = evaluateBasis d B :=
        (ac.1 d).trans ((samples d hd).trans (bc.1 d).symm)
      rw [evaluate_by_counts,evaluate_by_counts,Finset.sum_range_succ,Finset.sum_range_succ] at eqn
      have same : (∑ i ∈ Finset.range d, A.count i * d.descFactorial i) =
          (∑ i ∈ Finset.range d, B.count i * d.descFactorial i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have lt := Finset.mem_range.mp hi
        rw [ih i lt (lt.trans hd)]
      rw [same] at eqn
      exact Nat.eq_of_mul_eq_mul_right (Nat.descFactorial_pos.mpr (Nat.le_refl d)) (Nat.add_left_cancel eqn)
  have allCounts (d : ℕ) : A.count d = B.count d := by
    rcases lt_trichotomy d n with small | eqn | big
    · exact first d small
    · subst d; exact ac.2.2.trans bc.2.2.symm
    · have noA : d ∉ A := fun h => (Nat.not_le_of_lt big) (ac.2.1 _ h)
      have noB : d ∉ B := fun h => (Nat.not_le_of_lt big) (bc.2.1 _ h)
      rw [no_count d A noA,no_count d B noB]
  refine ⟨allCounts,?_⟩
  intro q
  rw [← ac.1 q,← bc.1 q,evaluate_by_counts,evaluate_by_counts]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun c : ℕ => c * q.descFactorial i) (allCounts i)

end MaskRoundTrip.DeleteContract

namespace MaskRoundTrip.DeleteContract

private theorem empty_of_scan_empty {n m : ℕ} (h : scanHoles n m = []) : holes n m = ∅ := by
  ext p
  constructor
  · intro hp
    have seen := (scan_mem p).mpr hp
    simp [h] at seen
  · simp

private def RefinedBasis (n m : ℕ) := {data : BasisCertificate n m //
    ∀ d, n=d+1 → data.val.count d = (holes n m).card}

private def refined (n m : ℕ) : RefinedBasis n m :=
  match n with
  | 0 => ⟨completeBasis 0 m (by rfl),by intro d h; omega⟩
  | n+1 =>
    if full : scanHoles (n+1) m = [] then
      ⟨completeBasis _ _ full,by
        intro d eqn
        have val : d=n := by omega
        subst d
        rw [empty_of_scan_empty full]
        change [n+1].count n = 0
        simp⟩
    else by
      let p := (scanHoles (n+1) m).head full
      have mem : p ∈ holes (n+1) m := (scan_mem p).mp (List.head_mem full)
      have info : p.1 < p.2 ∧ ¬(graph (n+1) m).Adj p.1 p.2 := hole_iff.mp mem
      let small := chromaticBasis n (contractAt info.1.ne m)
      let large := refined (n+1) (insertAt info.1.ne m)
      let more := large.val
      have absent : n+1 ∉ small.val := by
        intro h
        have bound := small.property.2.1 _ h
        omega
      refine ⟨⟨small.val ++ more.val,?_,?_,?_⟩,?_⟩
      · intro q
        rw [evaluate_append,small.property.1,more.property.1]
        exact (count_arbitrary p.1 p.2 info.1.ne q m info.2).symm
      · intro d hd
        rcases List.mem_append.mp hd with left | right
        · exact Nat.le_trans (small.property.2.1 _ left) (Nat.le_succ _)
        · exact more.property.2.1 _ right
      · rw [List.count_append,no_count (n+1) small.val absent,more.property.2.2,Nat.zero_add]
      · intro d e
        have t : d=n := by omega
        subst d
        change (small.val ++ more.val).count n = _
        rw [List.count_append,small.property.2.2]
        have hmore : more.val.count n = _ := large.property n rfl
        rw [hmore,insert_holes info.1,Nat.add_comm 1]
        change ((holes (n+1) m).erase (p.1,p.2)).card + 1 = _
        exact Finset.card_erase_add_one mem
termination_by (holes n m).card
decreasing_by exact fewer_holes info.1 info.2

private theorem unique_basis (A B : List ℕ) (same : ∀ q, evaluateBasis q A = evaluateBasis q B) (d : ℕ) :
    A.count d = B.count d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have eqn := same d
    rw [evaluate_by_counts,evaluate_by_counts,Finset.sum_range_succ,Finset.sum_range_succ] at eqn
    have sides : (∑ i ∈ Finset.range d, A.count i * d.descFactorial i) =
          (∑ i ∈ Finset.range d, B.count i * d.descFactorial i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih i (Finset.mem_range.mp hi)]
    rw [sides] at eqn
    exact Nat.eq_of_mul_eq_mul_right (Nat.descFactorial_pos.mpr (Nat.le_refl d)) (Nat.add_left_cancel eqn)

theorem near_top (n m : ℕ) :
    (chromaticBasis (n+1) m).val.count n = (holes (n+1) m).card := by
  let T := refined (n+1) m
  have price (q : ℕ) := ((chromaticBasis (n+1) m).property.1 q).trans (T.val.property.1 q).symm
  exact (unique_basis _ _ price n).trans (T.property n rfl)

theorem holes_of_equal_samples (n a b : ℕ)
    (samples : ∀ q<n+1, count q (n+1) a = count q (n+1) b) :
    (holes (n+1) a).card = (holes (n+1) b).card := by
  rw [← near_top n a,← near_top n b]
  exact (sample_complete (n+1) a b samples).1 n

end MaskRoundTrip.DeleteContract

namespace MaskRoundTrip.DeleteContract

def complementMask (n m : ℕ) : ℕ := encodeGraph ((graph n m)ᶜ)

private theorem complement_adj (n m : ℕ) (u v : Fin n) :
    (graph n (complementMask n m)).Adj u v ↔ u ≠ v ∧ ¬(graph n m).Adj u v := by
  unfold complementMask
  rw [decode_encode]
  rfl

def slots (n : ℕ) := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2

private theorem slots_mem {n : ℕ} (p : Fin n × Fin n) : p ∈ slots n ↔ p.1 < p.2 := by simp [slots]

private def slotsEquiv (n : ℕ) : ↥(slots n) ≃ (Σ j : Fin n, Fin j.val) where
  toFun p := ⟨p.val.2, ⟨p.val.1.val,(slots_mem _).mp p.property⟩⟩
  invFun p := ⟨(⟨p.2.val,p.2.isLt.trans p.1.isLt⟩,p.1), (slots_mem _).mpr p.2.isLt⟩
  left_inv p := by rcases p with ⟨⟨x,y⟩,h⟩; rfl
  right_inv p := by rcases p with ⟨j,i⟩; rfl

private theorem choose_step (n : ℕ) : (n+1).choose 2 = n.choose 2 + n := by
  simpa only [Nat.choose_one_right,Nat.add_comm] using Nat.choose_succ_succ n 1

theorem slots_card (n : ℕ) : (slots n).card = n.choose 2 := by
  classical
  have h := Fintype.card_congr (slotsEquiv n)
  simp only [Fintype.card_coe,Fintype.card_sigma,Fintype.card_fin] at h
  rw [h,Fin.sum_univ_eq_sum_range (fun i : Nat => i) n]
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ,ih,choose_step]

private theorem complementary_sets (n m : ℕ) :
    holes n (complementMask n m) = slots n \ holes n m := by
  classical
  ext ⟨i,j⟩
  simp only [hole_iff,Finset.mem_sdiff,slots_mem,complement_adj]
  constructor
  · rintro ⟨lt,no⟩
    exact ⟨lt,fun h => no ⟨lt.ne,h.2⟩⟩
  · rintro ⟨lt,no⟩
    exact ⟨lt,fun h => no ⟨lt,h.2⟩⟩

theorem complementary_count (n m : ℕ) :
    (holes n m).card + (holes n (complementMask n m)).card = n.choose 2 := by
  have sub : holes n m ⊆ slots n := by
    intro p hp
    exact (slots_mem _).mpr (hole_iff.mp hp).1
  have le := Finset.card_le_card sub
  rw [complementary_sets,Finset.card_sdiff_of_subset sub,← slots_card]
  omega

theorem compare_complement (n m : ℕ) (oddPairs : (n+1).choose 2 % 2 = 1) :
    ∃ q<n+1, count q (n+1) m ≠ count q (n+1) (complementMask (n+1) m) := by
  by_contra! same
  have eqn := holes_of_equal_samples n m (complementMask (n+1) m) same
  have total := complementary_count (n+1) m
  omega

private theorem plus_four (n : ℕ) : (n+4).choose 2 = n.choose 2 + 4*n+6 := by
  calc (n+4).choose 2 = (n+3).choose 2 + (n+3) := choose_step _
       _ = ((n+2).choose 2 + (n+2)) + (n+3) := by rw [choose_step (n+2)]
       _ = (((n+1).choose 2 + (n+1)) + (n+2)) + (n+3) := by rw [choose_step (n+1)]
       _ = n.choose 2 + 4*n+6 := by rw [choose_step n]; omega

private theorem periodic (k a : ℕ) : (4*k+a).choose 2 % 2 = a.choose 2 % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have off : 4*(k+1)+a = (4*k+a)+4 := by omega
    rw [off,plus_four]
    omega

theorem compare_mod_four (N m : ℕ) (bad : N%4=2 ∨ N%4=3) :
    ∃ q<N, count q N m ≠ count q N (complementMask N m) := by
  cases N with
  | zero => omega
  | succ n =>
    apply compare_complement n m
    have div := Nat.mod_add_div (n+1) 4
    rcases bad with h | h
    · have eqn : n+1 = 4*((n+1)/4)+2 := by omega
      calc (n+1).choose 2 % 2 = (4*((n+1)/4)+2).choose 2 % 2 := congrArg (fun v : ℕ => v.choose 2 % 2) eqn
           _ = (2 : ℕ).choose 2 % 2 := periodic _ 2
           _ = 1 := by decide
    · have eqn : n+1 = 4*((n+1)/4)+3 := by omega
      calc (n+1).choose 2 % 2 = (4*((n+1)/4)+3).choose 2 % 2 := congrArg (fun v : ℕ => v.choose 2 % 2) eqn
           _ = (3 : ℕ).choose 2 % 2 := periodic _ 3
           _ = 1 := by decide

end MaskRoundTrip.DeleteContract


namespace ComplementPath

open MaskRoundTrip MaskRoundTrip.DeleteContract

theorem necessary_order {n : ℕ} (existsG : AtOrder n) : n%4 = 0 ∨ n%4 = 1 := by
  classical
  obtain ⟨X,t,G,card,counts,_⟩ := existsG
  letI := t
  let e : Fin n ≃ X := (Fintype.equivFinOfCardEq card).symm
  let J := G.comap e
  let iso : J ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  let coiso : Jᶜ ≃g Gᶜ := { toEquiv := e, map_rel_iff' := by
    intro v w
    change (e v ≠ e w ∧ ¬ G.Adj (e v) (e w)) ↔ v ≠ w ∧ ¬ G.Adj (e v) (e w)
    simp }
  let m := encodeGraph J
  have reconstruct : graph n m = J := decode_encode J
  have co : graph n (complementMask n m) = Jᶜ := by
    rw [complementMask,decode_encode,reconstruct]
  by_contra bad
  have parity : n%4 = 2 ∨ n%4 = 3 := by omega
  obtain ⟨q,_,diff⟩ := compare_mod_four n m parity
  apply diff
  change Nat.card (Colour (graph n m) (Fin q)) = Nat.card (Colour (graph n (complementMask n m)) (Fin q))
  rw [reconstruct,co]
  exact (Nat.card_congr (colourIso iso (Fin q))).trans
    ((counts q).trans (Nat.card_congr (colourIso coiso (Fin q))).symm)

theorem admissible_iff (n : ℕ) (large : 8 ≤ n) : AtOrder n ↔ n%4 = 0 ∨ n%4 = 1 :=
  ⟨necessary_order,all_admissible n large⟩

end ComplementPath
