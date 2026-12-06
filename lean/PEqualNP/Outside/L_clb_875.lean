import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_875

open PEqualNP.CircuitLowerBounds

inductive WireImage where
  | wire (idx : Nat)
  | fixed (val : Bool)

def neutralBit : GateOp → Bool
  | .and => true
  | _ => false

def restrictInputs (a : Nat) (f : Nat → WireImage) (op : GateOp) : List Nat → List Nat
  | [] => []
  | i :: is =>
    let tail := restrictInputs a f op is
    match f i with
    | .wire j => j :: tail
    | .fixed b => if b = neutralBit op then tail else 0 :: a :: tail

def restrictGate (a : Nat) (f : Nat → WireImage) (g : Gate) : Gate :=
  ⟨g.op, restrictInputs a f g.op g.inputs⟩

theorem restrictGate_val (a : Nat) (f : Nat → WireImage) (g : Gate) (v w : Nat → Bool)
    (hop : g.op = .and ∨ g.op = .or) (hc : w 0 = !(w a))
    (hv : ∀ i, v i = (match f i with | .wire j => w j | .fixed b => b)) :
    (restrictGate a f g).op.eval ((restrictGate a f g).inputs.map w) =
      g.op.eval (g.inputs.map v) := by
  obtain ⟨op, ins⟩ := g
  change op = .and ∨ op = .or at hop
  change op.eval ((restrictInputs a f op ins).map w) = op.eval (ins.map v)
  rcases hop with rfl | rfl <;> induction ins with
  | nil => rfl
  | cons i is ih =>
    have hi := hv i
    cases h : f i with
    | wire j =>
      simp only [h] at hi
      simp [restrictInputs, h, GateOp.eval, hi] at ih ⊢
      simp only [ih]
    | fixed b =>
      simp only [h] at hi
      cases b <;> cases hb : w a <;>
        simp_all [restrictInputs, GateOp.eval, neutralBit]

theorem restrictGate_depth (a : Nat) (f : Nat → WireImage) (g : Gate) (d e : Nat → Nat)
    (h0 : e 0 = 0) (ha : e a = 0) (hw : ∀ i j, f i = .wire j → e j ≤ d i) :
    (((restrictGate a f g).inputs.map e).foldr max 0) ≤ ((g.inputs.map d).foldr max 0) := by
  obtain ⟨op, ins⟩ := g
  change ((restrictInputs a f op ins).map e).foldr max 0 ≤ (ins.map d).foldr max 0
  induction ins with
  | nil => rfl
  | cons i is ih =>
    cases h : f i with
    | wire j =>
      simpa [restrictInputs, h] using max_le_max (hw i j h) ih
    | fixed b =>
      by_cases hb : b = neutralBit op <;>
        simpa [restrictInputs, h, hb, h0, ha] using
          ih.trans (Nat.le_max_right (d i) ((is.map d).foldr max 0))

def image (a b i : Nat) : WireImage :=
  if i < b then
    if i < a then .wire i else .fixed true
  else if i < 2 * b then
    if i - b < a then .wire (a + (i - b)) else .fixed false
  else .wire (2 * a + (i - 2 * b))

theorem imageGate {a b i : Nat} (hi : 2 * b ≤ i) :
    image a b i = .wire (2 * a + (i - 2 * b)) := by
  simp [image, show ¬ i < b by omega, show ¬ i < 2 * b by omega]

theorem imageInput {a b i j : Nat} (hi : i < 2 * b)
    (hj : image a b i = .wire j) : j < 2 * a := by
  unfold image at hj
  split_ifs at hj <;> simp_all <;> omega

def restrictCircuit (a b : Nat) (C : Circuit) : Circuit :=
  ⟨C.gates.map (restrictGate a (image a b)), 2 * a + (C.output - 2 * b)⟩

def readImage {α : Type} (w : Nat → α) (fixed : Bool → α) : WireImage → α
  | .wire j => w j
  | .fixed v => fixed v

theorem getD_pushOne {α : Type} (w : List α) (z v : α) (i : Nat) :
    (w ++ [v]).getD i z = if i = w.length then v else w.getD i z := by
  by_cases h : i < w.length
  · rw [List.getD_append _ _ _ _ h, ite_eq_right (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    by_cases he : i = w.length
    · simp [he]
    · rw [ite_eq_right he, List.getD_eq_default w z (by omega)]
      apply List.getD_eq_default
      simp
      omega

theorem foldSim {α : Type} (z : α) (fixed : Bool → α) (R : α → α → Prop)
    (P : α → α → Prop) (step : List α → Gate → α) (a b : Nat)
    (ha : 0 < a) (gs : List Gate)
    (hstep : ∀ g ∈ gs, ∀ (v w : List α),
      P (w.getD 0 z) (w.getD a z) →
      (∀ i, R (v.getD i z) (readImage (fun j => w.getD j z) fixed (image a b i))) →
      R (step v g) (step w (restrictGate a (image a b) g)))
    (v w : List α) (t : Nat) (hv : v.length = 2 * b + t) (hw : w.length = 2 * a + t)
    (hp : P (w.getD 0 z) (w.getD a z))
    (hs : ∀ i, R (v.getD i z) (readImage (fun j => w.getD j z) fixed (image a b i))) :
    ∀ i, R ((gs.foldl (fun l g => l ++ [step l g]) v).getD i z)
      (readImage
        (fun j => ((gs.map (restrictGate a (image a b))).foldl
          (fun l g => l ++ [step l g]) w).getD j z) fixed (image a b i)) := by
  induction gs generalizing v w t with
  | nil => exact hs
  | cons g gs ih =>
    simp only [List.foldl_cons, List.map_cons]
    apply ih (fun q hq => hstep q (by simp [hq])) _ _ (t + 1)
    · simp [hv, Nat.add_assoc]
    · simp [hw, Nat.add_assoc]
    · simpa only [getD_pushOne, ite_eq_right (show 0 ≠ w.length by omega),
        ite_eq_right (show a ≠ w.length by omega)] using hp
    · intro i
      have hiRel := hs i
      by_cases h : i = v.length
      · have hgate : 2 * b ≤ i := by omega
        have hnew : 2 * a + (i - 2 * b) = w.length := by omega
        rw [imageGate hgate]
        dsimp only [readImage]
        rw [getD_pushOne, getD_pushOne, ite_eq_left h, ite_eq_left hnew]
        exact hstep g (by simp) v w hp hs
      · rw [getD_pushOne, ite_eq_right h]
        cases hi : image a b i with
        | fixed d => simpa only [hi, readImage] using hiRel
        | wire j =>
          have hn : j ≠ w.length := by
            by_cases hm : i < 2 * b
            · have hj := imageInput hm hi
              omega
            · rw [imageGate (by omega)] at hi
              injection hi with hj
              omega
          simpa only [hi, readImage, getD_pushOne, ite_eq_right hn] using hiRel

def boolStep (v : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => v.getD i false)

theorem restrictEval {a b : Nat} (C : Circuit) (old new : List Bool)
    (ha : 0 < a)
    (hop : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or)
    (hout : 2 * b ≤ C.output)
    (ho : old.length = 2 * b) (hn : new.length = 2 * a)
    (hc : new.getD 0 false = !(new.getD a false))
    (hv : ∀ i, i < 2 * b → old.getD i false =
      (match image a b i with | .wire j => new.getD j false | .fixed v => v)) :
    (restrictCircuit a b C).eval new = C.eval old := by
  have hs : ∀ i, old.getD i false =
      readImage (fun j => new.getD j false) id (image a b i) := by
    intro i
    by_cases hi : i < 2 * b
    · exact hv i hi
    · rw [imageGate (by omega)]
      dsimp only [readImage]
      rw [List.getD_eq_default old false (show old.length ≤ i by omega),
        List.getD_eq_default new false (show new.length ≤ 2 * a + (i - 2 * b) by omega)]
  have hstep : ∀ g ∈ C.gates, ∀ v w : List Bool,
      w.getD 0 false = !(w.getD a false) →
      (∀ i, v.getD i false = readImage (fun j => w.getD j false) id (image a b i)) →
      boolStep v g = boolStep w (restrictGate a (image a b) g) := by
    intro g hg v w hc' h
    exact (restrictGate_val a (image a b) g _ _ (hop _ hg) hc' h).symm
  have h := foldSim false id Eq (fun l r => l = !r) boolStep a b ha C.gates hstep
    old new 0 (by simpa using ho) (by simpa using hn) hc hs C.output
  rw [imageGate hout] at h
  exact h.symm

def depthStep (v : List Nat) (g : Gate) : Nat :=
  (g.inputs.map fun i => v.getD i 0).foldr max 0 + 1

theorem restrictDepth {a b : Nat} (C : Circuit) (ha : 0 < a) (hout : 2 * b ≤ C.output) :
    (restrictCircuit a b C).depth (2 * a) ≤ C.depth (2 * b) := by
  let fixed := fun _ : Bool => (0 : Nat)
  have hs : ∀ i, readImage (fun j => (List.replicate (2 * a) 0).getD j 0) fixed (image a b i)
      ≤ (List.replicate (2 * b) 0).getD i 0 := by
    intro i
    cases image a b i <;> simp [readImage, fixed]
  have hstep : ∀ g ∈ C.gates, ∀ v w : List Nat,
      (w.getD 0 0 = 0 ∧ w.getD a 0 = 0) →
      (∀ i, readImage (fun j => w.getD j 0) fixed (image a b i) ≤ v.getD i 0) →
      depthStep w (restrictGate a (image a b) g) ≤ depthStep v g := by
    intro g _ v w hc h
    apply Nat.succ_le_succ
    apply restrictGate_depth a (image a b) g (fun i => v.getD i 0) (fun i => w.getD i 0) hc.1 hc.2
    intro i j hj
    simpa only [hj, readImage] using h i
  have h := foldSim 0 fixed (fun l r => r ≤ l) (fun l r => l = 0 ∧ r = 0)
    depthStep a b ha C.gates hstep (List.replicate (2 * b) 0) (List.replicate (2 * a) 0)
    0 (by simp) (by simp) (by simp) hs C.output
  rw [imageGate hout] at h
  exact h

theorem restrictSize (a b : Nat) (C : Circuit) : (restrictCircuit a b C).size = C.size := by
  simp [restrictCircuit, Circuit.size]

theorem restrictOps (a b : Nat) (C : Circuit)
    (hop : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or) :
    ∀ g ∈ (restrictCircuit a b C).gates, g.op = .and ∨ g.op = .or := by
  intro g hg
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
  exact hop q hq

theorem restrictOutput (a b : Nat) (C : Circuit)
    (hout : 2 * b ≤ C.output ∧ ∃ g : Gate, C.gates[C.output - 2 * b]? = some g ∧ g.op = .or) :
    2 * a ≤ (restrictCircuit a b C).output ∧ ∃ g : Gate,
      (restrictCircuit a b C).gates[(restrictCircuit a b C).output - 2 * a]? = some g ∧
      g.op = .or := by
  obtain ⟨_, g, hg, hgo⟩ := hout
  refine ⟨Nat.le_add_right _ _, restrictGate a (image a b) g, ?_, hgo⟩
  simp [restrictCircuit, List.getElem?_map, hg]

def literals (x : List Bool) := x ++ x.map (fun b => !b)

theorem literals_length (x : List Bool) : (literals x).length = 2 * x.length := by
  simp [literals, two_mul]

theorem literals_pos (x : List Bool) {i : ℕ} (hi : i < x.length) :
    (literals x).getD i false = x.getD i false :=
  List.getD_append _ _ _ _ hi

theorem literals_neg (x : List Bool) {i : ℕ} (hi : i < x.length) :
    (literals x).getD (x.length + i) false = !(x.getD i false) := by
  rw [literals, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getD_eq_getElem _ _ hi]

theorem literals_pair (x : List Bool) (hx : 0 < x.length) :
    (literals x).getD 0 false = !((literals x).getD x.length false) := by
  have h := literals_neg x (i := 0) hx
  simp only [Nat.add_zero] at h
  rw [literals_pos x hx, h, Bool.not_not]

theorem literals_image {a b : Nat} (hab : a ≤ b) (x : List Bool) (hx : x.length = a)
    (i : Nat) (hi : i < 2 * b) :
    (literals (x ++ List.replicate (b-a) true)).getD i false =
      (match image a b i with
       | .wire j => (literals x).getD j false
       | .fixed t => t) := by
  let y := x ++ List.replicate (b-a) true
  have hy : y.length = b := by simp [y, hx, Nat.add_sub_of_le hab]
  have active (j : ℕ) (hj : j < a) : y.getD j false = x.getD j false :=
    List.getD_append _ _ _ _ (by omega)
  have fixed (j : ℕ) (hl : a ≤ j) (hu : j < b) : y.getD j false = true := by
    dsimp only [y]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    exact List.getD_replicate _ (by omega)
  change (literals y).getD i false = _
  by_cases hpos : i < b
  · rw [literals_pos y (by omega)]
    by_cases h : i < a
    · simpa only [image, ite_eq_left hpos, ite_eq_left h, literals_pos x (by omega : i < x.length)]
        using active i h
    · simpa only [image, ite_eq_left hpos, ite_eq_right h] using fixed i (by omega) hpos
  · have hi' : i - b < y.length := by omega
    have hn := literals_neg y (i := i-b) hi'
    rw [show y.length + (i-b) = i by omega] at hn
    rw [hn]
    by_cases h : i-b < a
    · have hn' := literals_neg x (i := i-b) (by omega)
      rw [hx] at hn'
      simp only [image, ite_eq_right hpos, ite_eq_left hi, ite_eq_left h, hn', active _ h]
    · simp only [image, ite_eq_right hpos, ite_eq_left hi, ite_eq_right h, fixed _ (by omega : a ≤ i-b)
        (by omega : i-b < b), Bool.not_true]

def FinClique (n k : ℕ) (x : List Bool) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
    x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true

private def NatClique (n k : ℕ) (x : List Bool) : Prop :=
  ∃ S : Finset ℕ, (∀ i ∈ S, i < n) ∧ S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i < j →
    x.getD (j * (j - 1) / 2 + i) false = true

private theorem finClique_iff (n k : ℕ) (x : List Bool) :
    FinClique n k x ↔ NatClique n k x := by
  constructor
  · rintro ⟨S, hS, hE⟩
    refine ⟨S.map Fin.valEmbedding, ?_, by simpa using hS, ?_⟩
    · intro i hi
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
      exact a.isLt
    · intro i hi j hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hj
      exact hE a ha b hb
  · rintro ⟨S, hb, hS, hE⟩
    refine ⟨S.attachFin hb, by simpa using hS, ?_⟩
    intro i hi j hj
    exact hE _ ((Finset.mem_attachFin hb).mp hi) _ ((Finset.mem_attachFin hb).mp hj)

private theorem edgeIndex_lt {i j n : ℕ} (hij : i < j) (hjn : j < n) :
    j * (j - 1) / 2 + i < n.choose 2 := by
  have h := Nat.choose_le_choose 2 hjn
  change (j + 1).choose 2 ≤ n.choose 2 at h
  rw [Nat.choose_succ_succ j 1, Nat.choose_one_right, Nat.choose_two_right j] at h
  omega

theorem cliqueExtend {m n k : ℕ} (hmn : m ≤ n) (hk : k = 3 + (n - m))
    (x : List Bool) (hx : x.length = m.choose 2) :
    FinClique n k (x ++ List.replicate (n.choose 2 - m.choose 2) true) ↔ FinClique m 3 x := by
  rw [finClique_iff, finClique_iff]
  let U := Finset.Ico m n
  have hU : U.card = n - m := Nat.card_Ico m n
  have hOld (i j : ℕ) (hij : i < j) (hj : j < m) :
      (x ++ List.replicate (n.choose 2 - m.choose 2) true).getD (j * (j - 1) / 2 + i) false =
        x.getD (j * (j - 1) / 2 + i) false :=
    List.getD_append _ _ _ _ (hx ▸ edgeIndex_lt hij hj)
  constructor
  · rintro ⟨S, hb, hS, hE⟩
    have hCard := Finset.le_card_sdiff U S
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (s := S \ U) (n := 3) (by omega)
    have hTm (i : ℕ) (hi : i ∈ T) : i < m := by
      obtain ⟨hs, hu⟩ := Finset.mem_sdiff.mp (hT hi)
      exact lt_of_not_ge fun h => hu (Finset.mem_Ico.mpr ⟨h, hb i hs⟩)
    refine ⟨T, hTm, hTc, ?_⟩
    intro i hi j hj hij
    rw [← hOld i j hij (hTm j hj)]
    exact hE i (Finset.mem_sdiff.mp (hT hi)).1 j (Finset.mem_sdiff.mp (hT hj)).1 hij
  · rintro ⟨T, hTm, hTc, hE⟩
    have hd : Disjoint T U := Finset.disjoint_left.mpr fun i ht hu =>
      Nat.not_le_of_gt (hTm i ht) (Finset.mem_Ico.mp hu).1
    have hb (i : ℕ) (hi : i ∈ T ∪ U) : i < n := by
      rcases Finset.mem_union.mp hi with ht | hu
      · exact lt_of_lt_of_le (hTm i ht) hmn
      · exact (Finset.mem_Ico.mp hu).2
    refine ⟨T ∪ U, hb, by rw [Finset.card_union_of_disjoint hd, hTc, hU, hk], ?_⟩
    intro i hi j hj hij
    by_cases hjm : j < m
    · have inT (a : ℕ) (ha : a ∈ T ∪ U) (ham : a < m) : a ∈ T :=
        (Finset.mem_union.mp ha).resolve_right fun hu =>
          Nat.not_le_of_gt ham (Finset.mem_Ico.mp hu).1
      rw [hOld i j hij hjm]
      exact hE i (inT i hi (hij.trans hjm)) j (inT j hj hjm) hij
    · have hlo := Nat.choose_le_choose 2 (Nat.le_of_not_gt hjm)
      rw [Nat.choose_two_right j] at hlo
      have hhi := edgeIndex_lt hij (hb j hj)
      rw [List.getD_append_right _ _ _ _ (by omega)]
      apply List.getD_replicate
      omega

end PEqualNP.Outside.L_clb_875

open PEqualNP.Outside.L_clb_875

theorem PEqualNP.Outside.L_clb_875 : (
  (∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 3 ≤ n →
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    C.depth (2 * n.choose 2) ≤ 3 →
    (2 * n.choose 2 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * n.choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    (∀ x : List Bool, x.length = n.choose 2 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin n), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
    n.choose 2 ≤ 53 * C.size) →
  ∀ (n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 3 ≤ k → k ≤ n →
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    C.depth (2 * n.choose 2) ≤ 3 →
    (2 * n.choose 2 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * n.choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    (∀ x : List Bool, x.length = n.choose 2 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
    (n - k + 3).choose 2 ≤ 53 * C.size
  ) := by
  intro hTri n k C hk hkn hop hdepth hout hclique
  let m := n - k + 3
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hmn : m ≤ n := by dsimp [m]; omega
  have hk' : k = 3 + (n - m) := by dsimp [m]; omega
  let a := m.choose 2
  let b := n.choose 2
  have ha : 0 < a := Nat.choose_pos (by omega : 2 ≤ m)
  have hab : a ≤ b := Nat.choose_le_choose 2 hmn
  rw [← restrictSize a b C]
  apply hTri m (restrictCircuit a b C) hm (restrictOps a b C hop)
    ((restrictDepth C ha hout.1).trans hdepth) (restrictOutput a b C hout)
  intro x hx
  change x.length = a at hx
  let y := x ++ List.replicate (b - a) true
  have hy : y.length = b := by simp [y, hx, Nat.add_sub_of_le hab]
  have hv := restrictEval C (literals y) (literals x) ha hop hout.1
    (by rw [literals_length, hy])
    (by rw [literals_length, hx])
    (by simpa only [hx] using literals_pair x (by omega))
    (literals_image hab x hx)
  change (restrictCircuit a b C).eval (literals x) = true ↔ FinClique m 3 x
  rw [hv]
  exact (hclique y hy).trans (cliqueExtend hmn hk' x hx)
