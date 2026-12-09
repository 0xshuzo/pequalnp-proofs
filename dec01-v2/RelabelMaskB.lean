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
