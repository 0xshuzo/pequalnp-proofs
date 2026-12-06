import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_818_aux

open PEqualNP.CircuitLowerBounds

/-! ## Generic facts about the wire and depth folds -/

/-- The fold that appends one value per gate. -/
def snocFold {β : Type} (F : List β → Gate → β) (G : List Gate) (w0 : List β) : List β :=
  G.foldl (fun w g => w ++ [F w g]) w0

/-- Value of a gate on the wires so far. -/
def wF (w : List Bool) (g : Gate) : Bool := g.op.eval (g.inputs.map fun i => w.getD i false)

/-- Depth of a gate given the depths so far. -/
def dF (d : List ℕ) (g : Gate) : ℕ := (g.inputs.map fun i => d.getD i 0).foldr max 0 + 1

theorem wires_snoc (C : Circuit) (x : List Bool) : C.wires x = snocFold wF C.gates x := rfl

theorem depths_snoc (C : Circuit) (n : ℕ) :
    C.depths n = snocFold dF C.gates (List.replicate n 0) := rfl

theorem snocFold_snoc {β : Type} (F : List β → Gate → β) (G : List Gate) (g : Gate)
    (w0 : List β) : snocFold F (G ++ [g]) w0 = snocFold F G w0 ++ [F (snocFold F G w0) g] := by
  simp [snocFold, List.foldl_append]

theorem foldl_snoc {β : Type} (F : List β → Gate → β) (dflt : β)
    (hF : ∀ w w' g, (∀ i ∈ g.inputs, w.getD i dflt = w'.getD i dflt) → F w g = F w' g) :
    ∀ (G : List Gate) (w0 : List β),
    (∀ j (hj : j < G.length), ∀ i ∈ (G[j]).inputs, i < w0.length + j) →
    (snocFold F G w0).length = w0.length + G.length ∧
    (∀ i < w0.length, (snocFold F G w0).getD i dflt = w0.getD i dflt) ∧
    (∀ j (hj : j < G.length), (snocFold F G w0).getD (w0.length + j) dflt
        = F (snocFold F G w0) G[j]) := by
  intro G
  induction G using List.reverseRecOn with
  | nil => intro w0 _; simp [snocFold]
  | append_singleton G g ih =>
    intro w0 hwf
    have hwf' : ∀ j (hj : j < G.length), ∀ i ∈ (G[j]).inputs, i < w0.length + j := by
      intro j hj i hi
      have := hwf j (by simp; omega) i (by rwa [List.getElem_append_left hj])
      exact this
    obtain ⟨h1, h2, h3⟩ := ih w0 hwf'
    rw [snocFold_snoc]
    set W := snocFold F G w0 with hW
    have hget : ∀ i < W.length, (W ++ [F W g]).getD i dflt = W.getD i dflt := by
      intro i hi
      rw [List.getD_append _ _ _ _ hi]
    have hlast : ∀ i ∈ g.inputs, i < W.length := by
      intro i hi
      have := hwf G.length (by simp) i (by simpa using hi)
      omega
    have hF' : F W g = F (W ++ [F W g]) g := hF _ _ _ (fun i hi => (hget i (hlast i hi)).symm)
    refine ⟨by simp only [List.length_append, List.length_singleton, h1]; omega, ?_, ?_⟩
    · intro i hi
      rw [hget i (by omega)]
      exact h2 i hi
    · intro j hj
      by_cases hjG : j < G.length
      · rw [hget _ (by omega), h3 j hjG, List.getElem_append_left hjG]
        apply hF
        intro i hi
        exact (hget i (by have := hwf' j hjG i hi; omega)).symm
      · have hj' : j = G.length := by simp at hj; omega
        subst hj'
        rw [List.getElem_append_right (by omega)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [← hF', show w0.length + G.length = W.length by omega]
        simp

theorem foldr_max_le (l : List ℕ) (b : ℕ) (h : ∀ a ∈ l, a ≤ b) : l.foldr max 0 ≤ b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih (fun c hc => h c (by simp [hc])))

/-! ## Compiling an abstract layered DAG into a circuit -/

section Compile
variable {α : Type} [DecidableEq α]

/-- The wire of a reference: an input wire, or the wire of a node. -/
def wref (n : ℕ) (N : List α) : ℕ ⊕ α → ℕ
  | Sum.inl i => i
  | Sum.inr c => n + N.idxOf c

/-- The value of a reference. -/
def kv (y : List Bool) (val : α → Bool) : ℕ ⊕ α → Bool
  | Sum.inl i => y.getD i false
  | Sum.inr c => val c

/-- The circuit with one gate per node of `N`, output the node `a0`. -/
def mkCirc (n : ℕ) (N : List α) (op : α → GateOp) (kids : α → List (ℕ ⊕ α)) (a0 : α) :
    Circuit :=
  ⟨N.map (fun a => (⟨op a, (kids a).map (wref n N)⟩ : Gate)), n + N.idxOf a0⟩

/-- Children are inputs or nodes of strictly smaller level. -/
def KidOK (n : ℕ) (N : List α) (lev : α → ℕ) (a : α) : ℕ ⊕ α → Prop
  | Sum.inl i => i < n
  | Sum.inr c => c ∈ N ∧ lev c < lev a

theorem idx_lt (n : ℕ) (N : List α) (kids : α → List (ℕ ⊕ α)) (lev : α → ℕ)
    (hsort : N.Pairwise (fun a b => lev a ≤ lev b))
    (hk : ∀ a ∈ N, ∀ k ∈ kids a, KidOK n N lev a k)
    (j : ℕ) (hj : j < N.length) (k : ℕ ⊕ α) (hkm : k ∈ kids N[j]) : wref n N k < n + j := by
  have := hk N[j] (List.getElem_mem hj) k hkm
  cases k with
  | inl i => simp only [wref]; simp only [KidOK] at this; omega
  | inr c =>
    simp only [KidOK] at this
    obtain ⟨hcN, hlev⟩ := this
    simp only [wref]
    have hci : N.idxOf c < N.length := List.idxOf_lt_length_iff.mpr hcN
    have hNc : N[N.idxOf c] = c := List.getElem_idxOf hci
    by_contra hcon
    have hle : j ≤ N.idxOf c := by omega
    rcases Nat.eq_or_lt_of_le hle with h | h
    · subst h
      rw [hNc] at hlev
      omega
    · have := List.pairwise_iff_getElem.mp hsort j (N.idxOf c) hj hci h
      rw [hNc] at this
      omega

theorem compile_eval (n : ℕ) (N : List α) (op : α → GateOp) (kids : α → List (ℕ ⊕ α))
    (lev : α → ℕ) (val : α → Bool) (x : List Bool) (hx : x.length = n)
    (hsort : N.Pairwise (fun a b => lev a ≤ lev b))
    (hk : ∀ a ∈ N, ∀ k ∈ kids a, KidOK n N lev a k)
    (hval : ∀ a ∈ N, val a = (op a).eval ((kids a).map (kv x val)))
    (a0 : α) (ha0 : a0 ∈ N) : (mkCirc n N op kids a0).eval x = val a0 := by
  subst hx
  set G := N.map (fun a => (⟨op a, (kids a).map (wref x.length N)⟩ : Gate)) with hG
  have hGl : G.length = N.length := by simp [hG]
  have hwf : ∀ j (hj : j < G.length), ∀ i ∈ (G[j]).inputs, i < x.length + j := by
    intro j hj i hi
    simp only [hG, List.getElem_map, List.mem_map] at hi
    obtain ⟨k, hk', rfl⟩ := hi
    exact idx_lt x.length N kids lev hsort hk j (by omega) k hk'
  obtain ⟨_, h2, h3⟩ := foldl_snoc wF false
    (by intro w w' g h; simp only [wF]; congr 1; exact List.map_congr_left h) G x hwf
  have hW : (mkCirc x.length N op kids a0).wires x = snocFold wF G x := rfl
  have key : ∀ j (hj : j < N.length),
      (snocFold wF G x).getD (x.length + j) false = val N[j] := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rw [h3 j (by omega), hval N[j] (List.getElem_mem hj)]
      simp only [wF, hG, List.getElem_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro k hkm
      have hko := hk N[j] (List.getElem_mem hj) _ hkm
      cases k with
      | inl i =>
        simp only [KidOK] at hko
        simp only [Function.comp, wref, kv]
        rw [h2 i hko]
      | inr c =>
        have hlt := idx_lt x.length N kids lev hsort hk j hj _ hkm
        simp only [wref] at hlt
        simp only [KidOK] at hko
        have hci : N.idxOf c < N.length := List.idxOf_lt_length_iff.mpr hko.1
        have := ih (N.idxOf c) (by omega) hci
        rw [List.getElem_idxOf hci] at this
        simp only [Function.comp, wref, kv]
        exact this
  have hci : N.idxOf a0 < N.length := List.idxOf_lt_length_iff.mpr ha0
  show ((mkCirc x.length N op kids a0).wires x).getD (x.length + N.idxOf a0) false = val a0
  rw [hW, key _ hci, List.getElem_idxOf hci]

theorem compile_depth (n : ℕ) (N : List α) (op : α → GateOp) (kids : α → List (ℕ ⊕ α))
    (lev : α → ℕ) (hsort : N.Pairwise (fun a b => lev a ≤ lev b))
    (hk : ∀ a ∈ N, ∀ k ∈ kids a, KidOK n N lev a k)
    (hlev : ∀ a ∈ N, 1 ≤ lev a) (a0 : α) (ha0 : a0 ∈ N) :
    (mkCirc n N op kids a0).depth n ≤ lev a0 := by
  set G := N.map (fun a => (⟨op a, (kids a).map (wref n N)⟩ : Gate)) with hG
  have hGl : G.length = N.length := by simp [hG]
  have hrl : (List.replicate n 0).length = n := List.length_replicate
  have hwf : ∀ j (hj : j < G.length), ∀ i ∈ (G[j]).inputs,
      i < (List.replicate n 0).length + j := by
    intro j hj i hi
    simp only [hG, List.getElem_map, List.mem_map] at hi
    obtain ⟨k, hk', rfl⟩ := hi
    rw [hrl]
    exact idx_lt n N kids lev hsort hk j (by omega) k hk'
  obtain ⟨_, h2, h3⟩ := foldl_snoc dF 0
    (by intro w w' g h; simp only [dF]; congr 2; exact List.map_congr_left h) G
    (List.replicate n 0) hwf
  rw [hrl] at h2 h3
  have hD : (mkCirc n N op kids a0).depths n = snocFold dF G (List.replicate n 0) := rfl
  have key : ∀ j (hj : j < N.length),
      (snocFold dF G (List.replicate n 0)).getD (n + j) 0 ≤ lev N[j] := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have hGj : G[j]'(by omega) = (⟨op N[j], (kids N[j]).map (wref n N)⟩ : Gate) := by
        simp [hG]
      rw [h3 j (by omega), hGj]
      simp only [dF, List.map_map]
      have h1 := hlev N[j] (List.getElem_mem hj)
      suffices hs : ∀ a ∈ (kids N[j]).map
          ((fun i => (snocFold dF G (List.replicate n 0)).getD i 0) ∘ wref n N),
          a ≤ lev N[j] - 1 by
        have := foldr_max_le _ _ hs
        omega
      intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨k, hkm, rfl⟩ := ha
      have hko := hk N[j] (List.getElem_mem hj) _ hkm
      cases k with
      | inl i =>
        simp only [KidOK] at hko
        simp only [Function.comp, wref]
        rw [h2 i hko]
        simp [List.getD_eq_getElem?_getD, hko]
      | inr c =>
        have hlt := idx_lt n N kids lev hsort hk j hj _ hkm
        simp only [wref] at hlt
        simp only [KidOK] at hko
        have hci : N.idxOf c < N.length := List.idxOf_lt_length_iff.mpr hko.1
        have := ih (N.idxOf c) (by omega) hci
        rw [List.getElem_idxOf hci] at this
        simp only [Function.comp, wref]
        omega
  have hci : N.idxOf a0 < N.length := List.idxOf_lt_length_iff.mpr ha0
  show ((mkCirc n N op kids a0).depths n).getD (n + N.idxOf a0) 0 ≤ lev a0
  rw [hD]
  have := key _ hci
  rw [List.getElem_idxOf hci] at this
  exact this

theorem compile_size (n : ℕ) (N : List α) (op : α → GateOp) (kids : α → List (ℕ ⊕ α))
    (a0 : α) : (mkCirc n N op kids a0).size = N.length := by
  simp [mkCirc, Circuit.size]

theorem compile_ops (n : ℕ) (N : List α) (op : α → GateOp) (kids : α → List (ℕ ⊕ α))
    (a0 : α) (hop : ∀ a, op a = GateOp.and ∨ op a = GateOp.or) :
    ∀ g ∈ (mkCirc n N op kids a0).gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  simp only [mkCirc, List.mem_map] at hg
  obtain ⟨a, _, rfl⟩ := hg
  exact hop a

end Compile

/-! ## Vectors of block thresholds -/

/-- All lists choosing one element from each list. -/
def secs : List (List ℕ) → List (List ℕ)
  | [] => [[]]
  | l :: L => (secs L).flatMap (fun s => l.map (fun a => a :: s))

theorem mem_secs_nil (v : List ℕ) : v ∈ secs [] ↔ v = [] := by simp [secs]

theorem mem_secs_cons (l : List ℕ) (L : List (List ℕ)) (v : List ℕ) :
    v ∈ secs (l :: L) ↔ ∃ a ∈ l, ∃ s ∈ secs L, v = a :: s := by
  simp only [secs, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨s, hs, a, ha, rfl⟩; exact ⟨a, ha, s, hs, rfl⟩
  · rintro ⟨a, ha, s, hs, rfl⟩; exact ⟨s, hs, a, ha, rfl⟩

theorem length_secs_le (B : ℕ) : ∀ L : List (List ℕ), (∀ l ∈ L, l.length ≤ B) →
    (secs L).length ≤ B ^ L.length := by
  intro L
  induction L with
  | nil => intro _; simp [secs]
  | cons l L ih =>
    intro h
    simp only [secs, List.length_flatMap, List.length_map, List.length_cons]
    have h1 := ih (fun l' hl' => h l' (by simp [hl']))
    have h2 := List.sum_le_length_nsmul ((secs L).map (fun _ => l.length)) B
      (by intro a ha; simp only [List.mem_map] at ha; obtain ⟨_, _, rfl⟩ := ha; exact h l (by simp))
    simp only [List.length_map, smul_eq_mul] at h2
    calc _ ≤ (secs L).length * B := h2
      _ ≤ B ^ L.length * B := Nat.mul_le_mul_right _ h1
      _ = B ^ (L.length + 1) := (pow_succ B L.length).symm

theorem secs_zip (sz : ℕ → ℕ) : ∀ (ch : List ℕ) (v : List ℕ),
    v ∈ secs (ch.map (fun q => List.range (sz q + 1))) → ∀ pr ∈ ch.zip v, pr.2 ≤ sz pr.1 := by
  intro ch
  induction ch with
  | nil => intro v _ pr hpr; simp at hpr
  | cons b ch ih =>
    intro v hv pr hpr
    rw [List.map_cons, mem_secs_cons] at hv
    obtain ⟨a, ha, s, hs, rfl⟩ := hv
    simp only [List.zip_cons_cons, List.mem_cons] at hpr
    rcases hpr with rfl | hpr
    · simp only [List.mem_range] at ha; simp only; omega
    · exact ih s hs pr hpr

theorem secs_sum_le (sz : ℕ → ℕ) : ∀ (ch : List ℕ) (v : List ℕ),
    v ∈ secs (ch.map (fun q => List.range (sz q + 1))) → v.sum ≤ (ch.map sz).sum := by
  intro ch
  induction ch with
  | nil => intro v hv; rw [List.map_nil, mem_secs_nil] at hv; subst hv; simp
  | cons b ch ih =>
    intro v hv
    rw [List.map_cons, mem_secs_cons] at hv
    obtain ⟨a, ha, s, hs, rfl⟩ := hv
    simp only [List.mem_range] at ha
    have := ih s hs
    simp only [List.sum_cons, List.map_cons]
    omega

theorem sum_map_le (c sz : ℕ → ℕ) : ∀ (ch : List ℕ), (∀ q ∈ ch, c q ≤ sz q) →
    (ch.map c).sum ≤ (ch.map sz).sum := by
  intro ch
  induction ch with
  | nil => intro _; simp
  | cons b ch ih =>
    intro h
    simp only [List.map_cons, List.sum_cons]
    have h1 := h b (by simp)
    have h2 := ih (fun q hq => h q (by simp [hq]))
    omega

theorem v1 (sz c : ℕ → ℕ) : ∀ (ch : List ℕ) (t : ℕ), (∀ q ∈ ch, c q ≤ sz q) →
    ((∃ v ∈ secs (ch.map (fun q => List.range (sz q + 1))), v.sum = t ∧
        ∀ pr ∈ ch.zip v, pr.2 ≤ c pr.1) ↔ t ≤ (ch.map c).sum) := by
  intro ch
  induction ch with
  | nil =>
    intro t _
    simp only [List.map_nil, mem_secs_nil]
    constructor
    · rintro ⟨v, rfl, hs, _⟩; simp at hs; omega
    · intro ht; exact ⟨[], rfl, by simp at ht ⊢; omega, by simp⟩
  | cons b ch ih =>
    intro t hc
    have hc' : ∀ q ∈ ch, c q ≤ sz q := fun q hq => hc q (by simp [hq])
    have hb := hc b (by simp)
    simp only [List.map_cons, List.sum_cons]
    constructor
    · rintro ⟨v, hv, hsum, hle⟩
      rw [mem_secs_cons] at hv
      obtain ⟨a, ha, s, hs, rfl⟩ := hv
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, List.sum_cons] at hsum hle
      have := (ih s.sum hc').mp ⟨s, hs, rfl, hle.2⟩
      omega
    · intro ht
      obtain ⟨s, hs, hsum, hle⟩ := (ih (t - min t (c b)) hc').mpr (by omega)
      refine ⟨min t (c b) :: s, (mem_secs_cons _ _ _).mpr ⟨min t (c b), ?_, s, hs, rfl⟩, ?_, ?_⟩
      · simp only [List.mem_range]; omega
      · simp only [List.sum_cons]; omega
      · simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
        exact ⟨by simp, hle⟩

theorem v2 (sz c : ℕ → ℕ) : ∀ (ch : List ℕ) (t : ℕ), (∀ q ∈ ch, c q ≤ sz q) →
    t ≤ (ch.map sz).sum →
    ((∃ v ∈ secs (ch.map (fun q => List.range (sz q + 1))), v.sum = t ∧
        ∀ pr ∈ ch.zip v, c pr.1 ≤ pr.2) ↔ (ch.map c).sum ≤ t) := by
  intro ch
  induction ch with
  | nil =>
    intro t _ ht
    simp only [List.map_nil, mem_secs_nil]
    constructor
    · rintro ⟨v, rfl, hs, _⟩; simp
    · intro _; exact ⟨[], rfl, by simp at ht ⊢; omega, by simp⟩
  | cons b ch ih =>
    intro t hc ht
    have hc' : ∀ q ∈ ch, c q ≤ sz q := fun q hq => hc q (by simp [hq])
    have hb := hc b (by simp)
    have hrest := sum_map_le c sz ch hc'
    simp only [List.map_cons, List.sum_cons] at ht ⊢
    constructor
    · rintro ⟨v, hv, hsum, hle⟩
      rw [mem_secs_cons] at hv
      obtain ⟨a, ha, s, hs, rfl⟩ := hv
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, List.sum_cons] at hsum hle
      have hss := secs_sum_le sz ch s hs
      have := (ih s.sum hc' hss).mp ⟨s, hs, rfl, hle.2⟩
      have := hle.1
      omega
    · intro hct
      obtain ⟨s, hs, hsum, hle⟩ :=
        (ih (t - max (c b) (t - (ch.map sz).sum)) hc' (by omega)).mpr (by omega)
      refine ⟨max (c b) (t - (ch.map sz).sum) :: s,
        (mem_secs_cons _ _ _).mpr ⟨max (c b) (t - (ch.map sz).sum), ?_, s, hs, rfl⟩, ?_, ?_⟩
      · simp only [List.mem_range]; omega
      · simp only [List.sum_cons]; omega
      · simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
        exact ⟨by simp, hle⟩

/-! ## Blocks -/

/-- Total of `F` over block `q` of level `ℓ` (positions `q r^ℓ` up to `(q+1) r^ℓ`). -/
def blk (r : ℕ) (F : ℕ → ℕ) (ℓ q : ℕ) : ℕ := ∑ j ∈ Finset.range (r ^ ℓ), F (q * r ^ ℓ + j)

/-- Position exists. -/
def szF (m : ℕ) (p : ℕ) : ℕ := if p < m then 1 else 0

/-- Position exists and carries a true bit. -/
def ctF (m : ℕ) (x : List Bool) (p : ℕ) : ℕ := if p < m ∧ x.getD p false = true then 1 else 0

/-- The children of block `q`. -/
def ch (r q : ℕ) : List ℕ := (List.range r).map (fun i => q * r + i)

theorem sum_blocks (G : ℕ → ℕ) (R : ℕ) : ∀ k, ∑ j ∈ Finset.range (R * k), G j =
    ((List.range k).map (fun i => ∑ j ∈ Finset.range R, G (i * R + j))).sum := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, List.range_succ, List.map_append,
      List.sum_append]
    simp [Nat.mul_comm]

theorem blk_succ (r : ℕ) (F : ℕ → ℕ) (ℓ q : ℕ) :
    blk r F (ℓ + 1) q = ((ch r q).map (blk r F ℓ)).sum := by
  simp only [blk, ch, List.map_map]
  rw [pow_succ, sum_blocks (fun j => F (q * (r ^ ℓ * r) + j)) (r ^ ℓ) r]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring

theorem blk_zero (r : ℕ) (F : ℕ → ℕ) (q : ℕ) : blk r F 0 q = F q := by
  simp [blk]

theorem sum_szF (m : ℕ) (a : ℕ) : ∀ R, ∑ j ∈ Finset.range R, szF m (a + j) = min R (m - a) := by
  intro R
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [szF]
    split_ifs <;> omega

theorem blk_sz (m r ℓ q : ℕ) : blk r (szF m) ℓ q = min (r ^ ℓ) (m - q * r ^ ℓ) := by
  simp only [blk]
  exact sum_szF m _ _

theorem blk_sz_le (m r ℓ q : ℕ) : blk r (szF m) ℓ q ≤ m := by
  rw [blk_sz]; omega

theorem blk_sz_pos (m r ℓ q : ℕ) (hr : 1 ≤ r) (h : 1 ≤ blk r (szF m) ℓ q) : q < m := by
  rw [blk_sz] at h
  have h1 : 1 ≤ r ^ ℓ := Nat.one_le_pow _ _ hr
  have h2 : q ≤ q * r ^ ℓ := Nat.le_mul_of_pos_right q h1
  omega

theorem blk_ct_le (m r : ℕ) (x : List Bool) (ℓ q : ℕ) :
    blk r (ctF m x) ℓ q ≤ blk r (szF m) ℓ q := by
  apply Finset.sum_le_sum
  intro j _
  simp only [ctF, szF]
  split_ifs <;> omega

theorem count_sum : ∀ x : List Bool,
    ∑ j ∈ Finset.range x.length, (if x.getD j false = true then 1 else 0) = x.count true := by
  intro x
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih, List.count_cons]
    cases a <;> simp

theorem blk_top (m r ℓ : ℕ) (x : List Bool) (hx : x.length = m) (hm : m ≤ r ^ ℓ) :
    blk r (ctF m x) ℓ 0 = x.count true := by
  simp only [blk, zero_mul, zero_add]
  obtain ⟨e, he⟩ : ∃ e, r ^ ℓ = m + e := ⟨r ^ ℓ - m, by omega⟩
  rw [he, Finset.sum_range_add]
  have h0 : ∑ j ∈ Finset.range e, ctF m x (m + j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [ctF]
  rw [h0, Nat.add_zero, ← count_sum x, hx]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  simp [ctF, hj]

/-! ## The construction -/

/-- Nodes: the top gate, and gate `g ℓ q v` of level `ℓ`, block `q`, vector `v`. -/
inductive Nd where
  | top : Nd
  | g : ℕ → ℕ → List ℕ → Nd
  deriving DecidableEq

/-- Vectors for block `q` of level `ℓ`: one threshold per child, at most its size. -/
def vecs (m r ℓ q : ℕ) : List (List ℕ) :=
  secs ((ch r q).map (fun q' => List.range (blk r (szF m) (ℓ - 1) q' + 1)))

/-- Level `ℓ` is of OR-of-AND type (else AND-of-OR type). -/
def dnf (L ℓ : ℕ) : Bool := decide ((L - ℓ) % 2 = 0)

/-- The gates representing: at least `s` true bits in block `q` of level `ℓ`. -/
def rep (m r L ℓ q s : ℕ) : List (ℕ ⊕ Nd) :=
  if ℓ = 0 then (if s = 0 then [] else [Sum.inl q])
  else if dnf L ℓ then
    ((vecs m r ℓ q).filter (fun w => w.sum = s)).map (fun w => Sum.inr (Nd.g ℓ q w))
  else if s = 0 then []
  else ((vecs m r ℓ q).filter (fun w => w.sum = s - 1)).map (fun w => Sum.inr (Nd.g ℓ q w))

def kids (m r L t : ℕ) : Nd → List (ℕ ⊕ Nd)
  | Nd.top => rep m r L L 0 t
  | Nd.g ℓ q v => if dnf L ℓ then ((ch r q).zip v).flatMap (fun pr => rep m r L (ℓ - 1) pr.1 pr.2)
      else ((ch r q).zip v).flatMap (fun pr =>
        if pr.2 < blk r (szF m) (ℓ - 1) pr.1 then rep m r L (ℓ - 1) pr.1 (pr.2 + 1) else [])

def op (L : ℕ) : Nd → GateOp
  | Nd.top => GateOp.or
  | Nd.g ℓ _ _ => if dnf L ℓ then GateOp.and else GateOp.or

def lev (L : ℕ) : Nd → ℕ
  | Nd.top => L + 1
  | Nd.g ℓ _ _ => ℓ

def val (m r L t : ℕ) (x : List Bool) : Nd → Bool
  | Nd.top => decide (t ≤ x.count true)
  | Nd.g ℓ q v => if dnf L ℓ then
        decide (∀ pr ∈ (ch r q).zip v, pr.2 ≤ blk r (ctF m x) (ℓ - 1) pr.1)
      else decide (∃ pr ∈ (ch r q).zip v, pr.2 < blk r (ctF m x) (ℓ - 1) pr.1)

def layer (m r ℓ : ℕ) : List Nd := (List.range m).flatMap (fun q => (vecs m r ℓ q).map (Nd.g ℓ q))

def nodes (m r L : ℕ) : List Nd :=
  (List.range' 1 (L - 1)).flatMap (layer m r) ++ (vecs m r L 0).map (Nd.g L 0) ++ [Nd.top]

theorem mem_layer (m r ℓ : ℕ) (a : Nd) :
    a ∈ layer m r ℓ ↔ ∃ q v, q < m ∧ v ∈ vecs m r ℓ q ∧ a = Nd.g ℓ q v := by
  simp only [layer, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨q, hq, v, hv, rfl⟩; exact ⟨q, v, hq, hv, rfl⟩
  · rintro ⟨q, v, hq, hv, rfl⟩; exact ⟨q, hq, v, hv, rfl⟩

theorem mem_nodes (m r L : ℕ) (a : Nd) : a ∈ nodes m r L ↔
    (∃ ℓ q v, 1 ≤ ℓ ∧ ℓ < L ∧ q < m ∧ v ∈ vecs m r ℓ q ∧ a = Nd.g ℓ q v) ∨
    (∃ v ∈ vecs m r L 0, a = Nd.g L 0 v) ∨ a = Nd.top := by
  simp only [nodes, List.mem_append, List.mem_flatMap, List.mem_range'_1, mem_layer,
    List.mem_map, List.mem_singleton]
  constructor
  · rintro ((⟨ℓ, hℓ, q, v, hq, hv, rfl⟩ | ⟨v, hv, rfl⟩) | rfl)
    · exact Or.inl ⟨ℓ, q, v, hℓ.1, by omega, hq, hv, rfl⟩
    · exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  · rintro (⟨ℓ, q, v, h1, h2, hq, hv, rfl⟩ | ⟨v, hv, rfl⟩ | rfl)
    · exact Or.inl (Or.inl ⟨ℓ, ⟨h1, by omega⟩, q, v, hq, hv, rfl⟩)
    · exact Or.inl (Or.inr ⟨v, hv, rfl⟩)
    · exact Or.inr rfl

theorem nodes_sorted (m r L : ℕ) :
    (nodes m r L).Pairwise (fun a b => lev L a ≤ lev L b) := by
  have hlay : ∀ ℓ, ∀ a ∈ layer m r ℓ, lev L a = ℓ := by
    intro ℓ a ha
    obtain ⟨q, v, _, _, rfl⟩ := (mem_layer m r ℓ a).mp ha
    rfl
  simp only [nodes, List.pairwise_append, List.mem_append, List.mem_flatMap, List.mem_range'_1,
    List.mem_map, List.mem_singleton]
  refine ⟨⟨?_, ?_, ?_⟩, by simp, ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun ℓ _ => List.pairwise_of_forall_mem_list (fun a ha b hb => ?_), ?_⟩
    · rw [hlay ℓ a ha, hlay ℓ b hb]
    · exact (List.pairwise_lt_range' 1 (by omega)).imp
        (fun h a ha b hb => by rw [hlay _ a ha, hlay _ b hb]; omega)
  · apply List.pairwise_of_forall_mem_list
    intro a ha b hb
    simp only [List.mem_map] at ha hb
    obtain ⟨_, _, rfl⟩ := ha
    obtain ⟨_, _, rfl⟩ := hb
    simp [lev]
  · rintro a ⟨ℓ, hℓ, ha⟩ b ⟨v, _, rfl⟩
    rw [hlay ℓ a ha]
    simp only [lev]
    omega
  · rintro a (⟨ℓ, hℓ, ha⟩ | ⟨v, _, rfl⟩) b rfl
    · rw [hlay ℓ a ha]; simp only [lev]; omega
    · simp [lev]

theorem dnf_flip (L ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ L) :
    dnf L (ℓ - 1) = !dnf L ℓ := by
  simp only [dnf]
  by_cases h : (L - ℓ) % 2 = 0
  · have : ¬ (L - (ℓ - 1)) % 2 = 0 := by omega
    simp [h, this]
  · have : (L - (ℓ - 1)) % 2 = 0 := by omega
    simp [h, this]

section Main
variable (m r L t : ℕ) (x : List Bool)

theorem rep_ok (hr : 1 ≤ r) (ℓ' q' s : ℕ) (hL : ℓ' < L) (hs1 : 1 ≤ s)
    (hs2 : s ≤ blk r (szF m) ℓ' q') (k : ℕ ⊕ Nd) (hk : k ∈ rep m r L ℓ' q' s) :
    KidOK (2 * m) (nodes m r L) (lev L) (Nd.g (ℓ' + 1) 0 []) k := by
  unfold rep at hk
  by_cases h0 : ℓ' = 0
  · subst h0
    rw [if_pos rfl, if_neg (by omega)] at hk
    simp only [List.mem_singleton] at hk
    subst hk
    rw [blk_zero] at hs2
    simp only [szF] at hs2
    simp only [KidOK]
    split_ifs at hs2 with h <;> omega
  · rw [if_neg h0] at hk
    have hq : q' < m := blk_sz_pos m r ℓ' q' hr (by omega)
    have key : ∀ w ∈ vecs m r ℓ' q', KidOK (2 * m) (nodes m r L) (lev L) (Nd.g (ℓ' + 1) 0 [])
        (Sum.inr (Nd.g ℓ' q' w)) := by
      intro w hw
      simp only [KidOK, lev]
      refine ⟨(mem_nodes m r L _).mpr (Or.inl ⟨ℓ', q', w, by omega, hL, hq, hw, rfl⟩), by omega⟩
    split_ifs at hk
    all_goals
      first
      | (obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hk; exact key w (List.mem_filter.mp hw').1)
      | simp at hk

theorem kidOK_lev (N : List Nd) (a b : Nd) (k : ℕ ⊕ Nd) (h : lev L b ≤ lev L a)
    (hk : KidOK (2 * m) N (lev L) b k) : KidOK (2 * m) N (lev L) a k := by
  cases k with
  | inl i => exact hk
  | inr c => exact ⟨hk.1, by have := hk.2; omega⟩

theorem kids_g_ok (hr : 1 ≤ r) (ℓ q : ℕ) (v : List ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ L)
    (hv : v ∈ vecs m r ℓ q) :
    ∀ k ∈ kids m r L t (Nd.g ℓ q v), KidOK (2 * m) (nodes m r L) (lev L) (Nd.g ℓ q v) k := by
  intro k hk
  have hz := secs_zip (blk r (szF m) (ℓ - 1)) (ch r q) v hv
  have hlv : lev L (Nd.g (ℓ - 1 + 1) 0 []) ≤ lev L (Nd.g ℓ q v) := by simp only [lev]; omega
  simp only [kids] at hk
  split_ifs at hk with hd
  · simp only [List.mem_flatMap] at hk
    obtain ⟨pr, hpr, hk⟩ := hk
    have hs2 := hz pr hpr
    by_cases hs0 : pr.2 = 0
    · exfalso
      rw [hs0] at hk
      unfold rep at hk
      by_cases hl0 : ℓ - 1 = 0
      · simp [hl0] at hk
      · have hdf : dnf L (ℓ - 1) = false := by rw [dnf_flip L ℓ h1 h2, hd]; rfl
        simp [hl0, hdf] at hk
    · exact kidOK_lev m L _ _ _ k hlv
        (rep_ok m r L hr (ℓ - 1) pr.1 pr.2 (by omega) (by omega) hs2 k hk)
  · simp only [List.mem_flatMap] at hk
    obtain ⟨pr, hpr, hk⟩ := hk
    split_ifs at hk with hlt
    · exact kidOK_lev m L _ _ _ k hlv
        (rep_ok m r L hr (ℓ - 1) pr.1 (pr.2 + 1) (by omega) (by omega) (by omega) k hk)
    · simp at hk

theorem kids_ok (hr : 1 ≤ r) (hL : 1 ≤ L) :
    ∀ a ∈ nodes m r L, ∀ k ∈ kids m r L t a, KidOK (2 * m) (nodes m r L) (lev L) a k := by
  intro a ha k hk
  rcases (mem_nodes m r L a).mp ha with ⟨ℓ, q, v, h1, h2, _, hv, rfl⟩ | ⟨v, hv, rfl⟩ | rfl
  · exact kids_g_ok m r L t hr ℓ q v h1 (by omega) hv k hk
  · exact kids_g_ok m r L t hr L 0 v hL le_rfl hv k hk
  · simp only [kids] at hk
    unfold rep at hk
    rw [if_neg (by omega), if_pos (by simp [dnf])] at hk
    simp only [List.mem_map, List.mem_filter] at hk
    obtain ⟨w, ⟨hw, _⟩, rfl⟩ := hk
    simp only [KidOK, lev]
    exact ⟨(mem_nodes m r L _).mpr (Or.inr (Or.inl ⟨w, hw, rfl⟩)), by omega⟩

theorem rep_and (hx : x.length = m) (ℓ' q' s : ℕ) (hty : ℓ' = 0 ∨ dnf L ℓ' = false)
    (hs : s ≤ blk r (szF m) ℓ' q') :
    ((∀ k ∈ rep m r L ℓ' q' s, kv (x ++ x.map (fun b => !b)) (val m r L t x) k = true) ↔
      s ≤ blk r (ctF m x) ℓ' q') := by
  unfold rep
  by_cases h0 : ℓ' = 0
  · subst h0
    rw [if_pos rfl]
    rw [blk_zero] at hs ⊢
    by_cases hs0 : s = 0
    · simp [hs0]
    · rw [if_neg hs0]
      simp only [szF] at hs
      split_ifs at hs with hq
      · have hs1 : s = 1 := by omega
        subst hs1
        simp only [List.mem_singleton, forall_eq, kv, ctF]
        rw [List.getD_append _ _ _ _ (by omega)]
        rcases Bool.eq_false_or_eq_true (x.getD q' false) with hc | hc <;> rw [hc] <;> simp [hq]
      · omega
  · rw [if_neg h0]
    have hd : dnf L ℓ' = false := by
      rcases hty with h | h
      · exact absurd h h0
      · exact h
    rw [if_neg (by simp [hd])]
    by_cases hs0 : s = 0
    · simp [hs0]
    · rw [if_neg hs0]
      obtain ⟨k, rfl⟩ : ∃ k, ℓ' = k + 1 := ⟨ℓ' - 1, by omega⟩
      rw [blk_succ] at hs ⊢
      have hv2 := v2 (blk r (szF m) k) (blk r (ctF m x) k) (ch r q') (s - 1)
        (fun q _ => blk_ct_le m r x k q) (by omega)
      constructor
      · intro h
        by_contra hlt
        obtain ⟨w, hw, hsum, hle⟩ := hv2.mpr (by omega)
        have := h (Sum.inr (Nd.g (k + 1) q' w))
          (List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, by simpa using hsum⟩, rfl⟩)
        simp only [kv, val, hd, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
          Nat.add_sub_cancel] at this
        obtain ⟨pr, hpr, hlt'⟩ := this
        have := hle pr hpr
        omega
      · intro hle k' hk'
        obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hk'
        obtain ⟨hw, hsum⟩ := List.mem_filter.mp hw'
        simp only [decide_eq_true_eq] at hsum
        simp only [kv, val, hd, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
          Nat.add_sub_cancel]
        by_contra hne
        push_neg at hne
        have := hv2.mp ⟨w, hw, hsum, hne⟩
        omega

theorem rep_or (hx : x.length = m) (ℓ' q' s : ℕ) (hty : ℓ' = 0 ∨ dnf L ℓ' = true)
    (h0 : ℓ' = 0 → 1 ≤ s ∧ s ≤ blk r (szF m) ℓ' q') :
    ((∃ k ∈ rep m r L ℓ' q' s, kv (x ++ x.map (fun b => !b)) (val m r L t x) k = true) ↔
      s ≤ blk r (ctF m x) ℓ' q') := by
  unfold rep
  by_cases hl0 : ℓ' = 0
  · subst hl0
    obtain ⟨hs1, hs2⟩ := h0 rfl
    rw [if_pos rfl, if_neg (by omega)]
    rw [blk_zero] at hs2 ⊢
    simp only [szF] at hs2
    split_ifs at hs2 with hq
    · have hs1 : s = 1 := by omega
      subst hs1
      simp only [List.mem_singleton, exists_eq_left, kv, ctF]
      rw [List.getD_append _ _ _ _ (by omega)]
      rcases Bool.eq_false_or_eq_true (x.getD q' false) with hc | hc <;> rw [hc] <;> simp [hq]
    · omega
  · rw [if_neg hl0]
    have hd : dnf L ℓ' = true := by
      rcases hty with h | h
      · exact absurd h hl0
      · exact h
    rw [if_pos hd]
    obtain ⟨k, rfl⟩ : ∃ k, ℓ' = k + 1 := ⟨ℓ' - 1, by omega⟩
    rw [blk_succ]
    rw [← v1 (blk r (szF m) k) (blk r (ctF m x) k) (ch r q') s (fun q _ => blk_ct_le m r x k q)]
    constructor
    · rintro ⟨k', hk', hkv⟩
      obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hk'
      obtain ⟨hw, hsum⟩ := List.mem_filter.mp hw'
      simp only [decide_eq_true_eq] at hsum
      simp only [kv, val, hd, ↓reduceIte, decide_eq_true_eq, Nat.add_sub_cancel] at hkv
      exact ⟨w, hw, hsum, hkv⟩
    · rintro ⟨w, hw, hsum, hle⟩
      refine ⟨Sum.inr (Nd.g (k + 1) q' w),
        List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, by simpa using hsum⟩, rfl⟩, ?_⟩
      simp only [kv, val, hd, ↓reduceIte, decide_eq_true_eq, Nat.add_sub_cancel]
      exact hle

theorem hval_g (hx : x.length = m) (ℓ q : ℕ) (v : List ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ L)
    (hv : v ∈ vecs m r ℓ q) :
    val m r L t x (Nd.g ℓ q v) = (op L (Nd.g ℓ q v)).eval
      ((kids m r L t (Nd.g ℓ q v)).map (kv (x ++ x.map (fun b => !b)) (val m r L t x))) := by
  have hz := secs_zip (blk r (szF m) (ℓ - 1)) (ch r q) v hv
  apply Bool.eq_iff_iff.mpr
  by_cases hd : dnf L ℓ = true
  · have hty : ℓ - 1 = 0 ∨ dnf L (ℓ - 1) = false := by
      right; rw [dnf_flip L ℓ h1 h2, hd]; rfl
    simp only [val, op, kids, hd, ↓reduceIte, GateOp.eval, decide_eq_true_eq]
    rw [List.all_eq_true]
    constructor
    · intro h b hb
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
      obtain ⟨pr, hpr, hk⟩ := List.mem_flatMap.mp hk
      exact (rep_and m r L t x hx (ℓ - 1) pr.1 pr.2 hty (hz pr hpr)).mpr (h pr hpr) k hk
    · intro h pr hpr
      apply (rep_and m r L t x hx (ℓ - 1) pr.1 pr.2 hty (hz pr hpr)).mp
      intro k hk
      exact h _ (List.mem_map.mpr ⟨k, List.mem_flatMap.mpr ⟨pr, hpr, hk⟩, rfl⟩)
  · have hd' : dnf L ℓ = false := by simpa using hd
    have hty : ℓ - 1 = 0 ∨ dnf L (ℓ - 1) = true := by
      right; rw [dnf_flip L ℓ h1 h2, hd']; rfl
    simp only [val, op, kids, hd', Bool.false_eq_true, ↓reduceIte, GateOp.eval,
      decide_eq_true_eq]
    rw [List.any_eq_true]
    constructor
    · rintro ⟨pr, hpr, hlt⟩
      have hle := hz pr hpr
      have hcs := blk_ct_le m r x (ℓ - 1) pr.1
      have hlt2 : pr.2 < blk r (szF m) (ℓ - 1) pr.1 := by omega
      obtain ⟨k, hk, hkv⟩ := (rep_or m r L t x hx (ℓ - 1) pr.1 (pr.2 + 1) hty
        (fun _ => ⟨by omega, by omega⟩)).mpr (by omega)
      exact ⟨_, List.mem_map.mpr ⟨k, List.mem_flatMap.mpr ⟨pr, hpr, by rw [if_pos hlt2]; exact hk⟩,
        rfl⟩, hkv⟩
    · rintro ⟨b, hb, hbt⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
      obtain ⟨pr, hpr, hk⟩ := List.mem_flatMap.mp hk
      split_ifs at hk with hlt2
      · have := (rep_or m r L t x hx (ℓ - 1) pr.1 (pr.2 + 1) hty
          (fun _ => ⟨by omega, by omega⟩)).mp ⟨k, hk, hbt⟩
        exact ⟨pr, hpr, by omega⟩
      · simp at hk

theorem hval_ok (hx : x.length = m) (hL : 1 ≤ L) (hmL : m ≤ r ^ L) :
    ∀ a ∈ nodes m r L, val m r L t x a = (op L a).eval
      ((kids m r L t a).map (kv (x ++ x.map (fun b => !b)) (val m r L t x))) := by
  intro a ha
  rcases (mem_nodes m r L a).mp ha with ⟨ℓ, q, v, h1, h2, _, hv, rfl⟩ | ⟨v, hv, rfl⟩ | rfl
  · exact hval_g m r L t x hx ℓ q v h1 (by omega) hv
  · exact hval_g m r L t x hx L 0 v hL le_rfl hv
  · apply Bool.eq_iff_iff.mpr
    simp only [val, op, kids, GateOp.eval, decide_eq_true_eq]
    rw [List.any_eq_true, ← blk_top m r L x hx hmL]
    rw [← rep_or m r L t x hx L 0 t (Or.inr (by simp [dnf])) (fun h => absurd h (by omega))]
    constructor
    · rintro ⟨k, hk, hkv⟩
      exact ⟨_, List.mem_map.mpr ⟨k, hk, rfl⟩, hkv⟩
    · rintro ⟨b, hb, hbt⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
      exact ⟨k, hk, hbt⟩

theorem vecs_len (ℓ q : ℕ) : (vecs m r ℓ q).length ≤ (m + 1) ^ r := by
  have := length_secs_le (m + 1)
    ((ch r q).map (fun q' => List.range (blk r (szF m) (ℓ - 1) q' + 1)))
    (by
      intro l hl
      simp only [List.mem_map] at hl
      obtain ⟨q', _, rfl⟩ := hl
      simp only [List.length_range]
      have := blk_sz_le m r (ℓ - 1) q'
      omega)
  simpa [ch, vecs] using this

theorem layer_len (ℓ : ℕ) : (layer m r ℓ).length ≤ m * (m + 1) ^ r := by
  simp only [layer, List.length_flatMap, List.length_map]
  have := List.sum_le_length_nsmul ((List.range m).map (fun q => (vecs m r ℓ q).length))
    ((m + 1) ^ r) (by
      intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨q, _, rfl⟩ := ha
      exact vecs_len m r ℓ q)
  simpa using this

theorem nodes_len : (nodes m r L).length ≤ (L - 1) * (m * (m + 1) ^ r) + (m + 1) ^ r + 1 := by
  simp only [nodes, List.length_append, List.length_flatMap, List.length_map,
    List.length_singleton]
  have h1 := List.sum_le_length_nsmul ((List.range' 1 (L - 1)).map (fun ℓ => (layer m r ℓ).length))
    (m * (m + 1) ^ r) (by
      intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨ℓ, _, rfl⟩ := ha
      exact layer_len m r ℓ)
  simp only [List.length_map, List.length_range', smul_eq_mul] at h1
  have h2 := vecs_len m r L 0
  linarith

theorem pow_bound (m : ℕ) (hm : 1 ≤ m) : ∀ k, k * m + 1 ≤ (2 * m) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ (2 * m) ^ k := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith

end Main

end PEqualNP.Outside.L_clb_818_aux

open PEqualNP.Outside.L_clb_818_aux in
theorem PEqualNP.Outside.L_clb_818 : ∀ (d m t r : ℕ), 2 ≤ d → m ≤ r ^ (d - 1) →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
    C.depth (2 * m) ≤ d ∧
    (∀ x : List Bool, x.length = m → (C.eval (x ++ x.map (fun b => !b)) = true ↔ t ≤ x.count true)) ∧
    C.size ≤ 1 + (2 * m) ^ (d - 2) * (m + 1) ^ r := by
  intro d m t r hd hm
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    refine ⟨⟨[⟨if t = 0 then PEqualNP.CircuitLowerBounds.GateOp.and
      else PEqualNP.CircuitLowerBounds.GateOp.or, []⟩], 0⟩, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      split_ifs <;> simp
    · simp [PEqualNP.CircuitLowerBounds.Circuit.depth,
        PEqualNP.CircuitLowerBounds.Circuit.depths]
      omega
    · intro x hx
      have : x = [] := List.eq_nil_of_length_eq_zero hx
      subst this
      simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, PEqualNP.CircuitLowerBounds.Circuit.wires]
      by_cases ht : t = 0
      · simp [ht, PEqualNP.CircuitLowerBounds.GateOp.eval]
      · simp [ht, PEqualNP.CircuitLowerBounds.GateOp.eval]
    · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
  · have hr : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h
        rw [zero_pow (by omega)] at hm
        omega
      · exact h
    have hL : 1 ≤ d - 1 := by omega
    have hlev : ∀ a ∈ nodes m r (d - 1), 1 ≤ lev (d - 1) a := by
      intro a ha
      rcases (mem_nodes m r (d - 1) a).mp ha with ⟨ℓ, q, v, h1, _, _, _, rfl⟩ | ⟨v, _, rfl⟩ | rfl
      · exact h1
      · exact hL
      · simp [lev]
    have htop : Nd.top ∈ nodes m r (d - 1) := (mem_nodes m r (d - 1) _).mpr (Or.inr (Or.inr rfl))
    refine ⟨mkCirc (2 * m) (nodes m r (d - 1)) (op (d - 1)) (kids m r (d - 1) t) Nd.top,
      ?_, ?_, ?_, ?_⟩
    · apply compile_ops
      intro a
      cases a with
      | top => simp [op]
      | g ℓ q v =>
        simp only [op]
        split_ifs <;> simp
    · have := compile_depth (2 * m) (nodes m r (d - 1)) (op (d - 1)) (kids m r (d - 1) t)
        (lev (d - 1)) (nodes_sorted m r (d - 1)) (kids_ok m r (d - 1) t hr hL) hlev Nd.top htop
      simp only [lev] at this
      omega
    · intro x hx
      have := compile_eval (2 * m) (nodes m r (d - 1)) (op (d - 1)) (kids m r (d - 1) t)
        (lev (d - 1)) (val m r (d - 1) t x) (x ++ x.map (fun b => !b)) (by simp [hx]; omega)
        (nodes_sorted m r (d - 1)) (kids_ok m r (d - 1) t hr hL)
        (hval_ok m r (d - 1) t x hx hL hm) Nd.top htop
      rw [this]
      simp [val]
    · rw [compile_size]
      have h1 := nodes_len m r (d - 1)
      have h2 := pow_bound m hpos (d - 2)
      have h3 : d - 1 - 1 = d - 2 := by omega
      rw [h3] at h1
      have h4 : (d - 2) * (m * (m + 1) ^ r) + (m + 1) ^ r = ((d - 2) * m + 1) * (m + 1) ^ r := by
        ring
      have h5 : ((d - 2) * m + 1) * (m + 1) ^ r ≤ (2 * m) ^ (d - 2) * (m + 1) ^ r :=
        Nat.mul_le_mul_right _ h2
      omega
