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

end MaskRoundTrip.DeleteContract
