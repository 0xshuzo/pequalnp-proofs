import PEqualNP.Defs

-- The general rank proof follows the checked L_meta_25647 and L_meta_25649.
namespace PEqualNP.Outside.L_meta_25658.RankBound

open PEqualNP.CircuitLowerBounds PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)

def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

def nlGate (g : Gate) : Bool :=
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))

def depthsOf (w : ℕ) (gs : List Gate) : List ℕ :=
  gs.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nlGate g).toNat])
    (List.replicate w 0)

def wiresOf (x : List Bool) (gs : List Gate) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem wiresOf_length (x : List Bool) (gs : List Gate) :
    (wiresOf x gs).length = x.length + gs.length := by
  unfold wiresOf
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem depthsOf_length (w : ℕ) (gs : List Gate) :
    (depthsOf w gs).length = w + gs.length := by
  unfold depthsOf
  have aux : ∀ (ds : List ℕ) (gs : List Gate),
      (gs.foldl (fun (ds : List ℕ) g =>
        ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nlGate g).toNat]) ds).length =
      ds.length + gs.length := by
    intro ds gs
    induction gs generalizing ds with
    | nil => simp
    | cons g gs ih =>
      rw [List.foldl_cons, ih]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  rw [aux, List.length_replicate]

theorem wiresOf_append (x : List Bool) (gs1 gs2 : List Gate) :
    wiresOf x (gs1 ++ gs2) =
      gs2.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (wiresOf x gs1) := by
  unfold wiresOf
  rw [List.foldl_append]

theorem depthsOf_append (w : ℕ) (gs1 gs2 : List Gate) :
    depthsOf w (gs1 ++ gs2) =
      gs2.foldl (fun (ds : List ℕ) g =>
        ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nlGate g).toNat])
        (depthsOf w gs1) := by
  unfold depthsOf
  rw [List.foldl_append]

theorem foldl_append_prefix {α β : Type*} (f : List α → β → α) (l : List β) (init : List α) :
    ∃ ext : List α, l.foldl (fun acc b => acc ++ [f acc b]) init = init ++ ext := by
  induction l generalizing init with
  | nil => exact ⟨[], by simp⟩
  | cons b l ih =>
    rw [List.foldl_cons]
    obtain ⟨ext, hext⟩ := ih (init ++ [f init b])
    exact ⟨f init b :: ext, by rw [hext]; simp⟩

theorem wiresOf_append_getD_lt (x : List Bool) (gs1 gs2 : List Gate) {k : ℕ}
    (hk : k < x.length + gs1.length) :
    (wiresOf x (gs1 ++ gs2)).getD k false = (wiresOf x gs1).getD k false := by
  rw [wiresOf_append]
  obtain ⟨ext, hext⟩ := foldl_append_prefix
    (fun (w : List Bool) (g : Gate) => g.op.eval (g.inputs.map fun i => w.getD i false))
    gs2 (wiresOf x gs1)
  rw [hext, List.getD_append _ _ _ _ (by rw [wiresOf_length]; exact hk)]

theorem depthsOf_append_getD_lt (w : ℕ) (gs1 gs2 : List Gate) {k : ℕ}
    (hk : k < w + gs1.length) :
    (depthsOf w (gs1 ++ gs2)).getD k 0 = (depthsOf w gs1).getD k 0 := by
  rw [depthsOf_append]
  obtain ⟨ext, hext⟩ := foldl_append_prefix
    (fun (ds : List ℕ) (g : Gate) =>
      (g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nlGate g).toNat)
    gs2 (depthsOf w gs1)
  rw [hext, List.getD_append _ _ _ _ (by rw [depthsOf_length]; exact hk)]

theorem wiresOf_getD_input (x : List Bool) (gs : List Gate) {k : ℕ} (hk : k < x.length) :
    (wiresOf x gs).getD k false = x.getD k false := by
  have h := wiresOf_append_getD_lt x [] gs (by simpa using hk)
  simpa [wiresOf] using h

theorem wiresOf_getD_gate (x : List Bool) (gs : List Gate) {idx : ℕ} (hidx : idx < gs.length)
    (hrb : ∀ a ∈ (gs[idx]).inputs, a < x.length + idx) :
    (wiresOf x gs).getD (x.length + idx) false =
      (gs[idx]).op.eval ((gs[idx]).inputs.map fun a => (wiresOf x gs).getD a false) := by
  have hsplit : gs = (gs.take idx ++ [gs[idx]]) ++ gs.drop (idx + 1) := by
    rw [List.take_append_getElem, List.take_append_drop]
  have hlen1 : (gs.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
  have hlen2 : (gs.take idx ++ [gs[idx]]).length = idx + 1 := by
    rw [List.length_append, hlen1]
    rfl
  conv_lhs => rw [hsplit]
  rw [wiresOf_append_getD_lt x (gs.take idx ++ [gs[idx]]) (gs.drop (idx + 1)) (by omega)]
  rw [wiresOf_append, List.foldl_cons, List.foldl_nil]
  have hlw : (wiresOf x (gs.take idx)).length = x.length + idx := by
    rw [wiresOf_length, hlen1]
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp only [hlw, Nat.sub_self, List.getD_cons_zero]
  congr 1
  apply List.map_congr_left
  intro a ha
  have halt : a < x.length + (gs.take idx).length := by rw [hlen1]; exact hrb a ha
  conv_rhs => rw [hsplit]
  rw [wiresOf_append_getD_lt x (gs.take idx ++ [gs[idx]]) (gs.drop (idx + 1)) (by omega)]
  rw [wiresOf_append_getD_lt x (gs.take idx) [gs[idx]] halt]

theorem depthsOf_getD_gate (w : ℕ) (gs : List Gate) {idx : ℕ} (hidx : idx < gs.length)
    (hrb : ∀ a ∈ (gs[idx]).inputs, a < w + idx) :
    (depthsOf w gs).getD (w + idx) 0 =
      ((gs[idx]).inputs.map (fun a => (depthsOf w gs).getD a 0)).foldr max 0 +
        (nlGate (gs[idx])).toNat := by
  have hsplit : gs = (gs.take idx ++ [gs[idx]]) ++ gs.drop (idx + 1) := by
    rw [List.take_append_getElem, List.take_append_drop]
  have hlen1 : (gs.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
  have hlen2 : (gs.take idx ++ [gs[idx]]).length = idx + 1 := by
    rw [List.length_append, hlen1]
    rfl
  conv_lhs => rw [hsplit]
  rw [depthsOf_append_getD_lt w (gs.take idx ++ [gs[idx]]) (gs.drop (idx + 1)) (by omega)]
  rw [depthsOf_append, List.foldl_cons, List.foldl_nil]
  have hld : (depthsOf w (gs.take idx)).length = w + idx := by
    rw [depthsOf_length, hlen1]
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp only [hld, Nat.sub_self, List.getD_cons_zero]
  congr 2
  apply List.map_congr_left
  intro a ha
  have halt : a < w + (gs.take idx).length := by rw [hlen1]; exact hrb a ha
  conv_rhs => rw [hsplit]
  rw [depthsOf_append_getD_lt w (gs.take idx ++ [gs[idx]]) (gs.drop (idx + 1)) (by omega)]
  rw [depthsOf_append_getD_lt w (gs.take idx) [gs[idx]] halt]

theorem oneEach_length {n m : ℕ} (i : Fin n) (j : Fin m) :
    (oneEach i j).length = n + m := by
  simp [oneEach]

theorem oneEach_getD_left {n m : ℕ} (i : Fin n) (j : Fin m) {k : ℕ} (hk : k < n) :
    (oneEach i j).getD k false = decide (k = i.val) := by
  unfold oneEach
  rw [List.getD_append _ _ _ _ (by simp [hk])]
  rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn]
  simp [Fin.ext_iff]

theorem oneEach_getD_right {n m : ℕ} (i : Fin n) (j : Fin m) {k : ℕ} (hk1 : n ≤ k)
    (hk2 : k < n + m) :
    (oneEach i j).getD k false = decide (k - n = j.val) := by
  unfold oneEach
  rw [List.getD_append_right _ _ _ _ (by simp [hk1])]
  simp only [List.length_ofFn]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
  simp [Fin.ext_iff]

theorem anf_one (f : Bool → Bool) (x : Bool) :
    b2z (f x) = b2z (f false) + (b2z (f false) + b2z (f true)) * b2z x := by
  cases x <;> cases h0 : f false <;> cases h1 : f true <;> decide

theorem anf_two (f : Bool → Bool → Bool) (x y : Bool) :
    b2z (f x y) =
      b2z (f false false) +
      (b2z (f false false) + b2z (f true false)) * b2z x +
      (b2z (f false false) + b2z (f false true)) * b2z y +
      b2z (xor (xor (f false false) (f false true)) (xor (f true false) (f true true))) *
        (b2z x * b2z y) := by
  cases x <;> cases y <;>
    cases h00 : f false false <;> cases h01 : f false true <;>
    cases h10 : f true false <;> cases h11 : f true true <;> decide

def anchor {n m : ℕ} (u : Fin n) (v : Fin m) (h : Fin n → Fin m → ZMod 2) :
    Matrix (Fin n) (Fin m) (ZMod 2) :=
  fun i j => h i j + h i v + h u j + h u v

theorem anchor_const {n m : ℕ} (u : Fin n) (v : Fin m) (c : ZMod 2) :
    anchor u v (fun _ _ => c) = 0 := by
  ext i j
  simp only [anchor, Matrix.zero_apply]
  simp [zmod2_add_self]

theorem anchor_split {n m : ℕ} (u : Fin n) (v : Fin m) (r : Fin n → ZMod 2) (s : Fin m → ZMod 2) :
    anchor u v (fun i j => r i + s j) = 0 := by
  ext i j
  simp only [anchor, Matrix.zero_apply]
  have h : (r i + s j) + (r i + s v) + (r u + s j) + (r u + s v) =
      (r i + r i) + (r u + r u) + (s j + s j) + (s v + s v) := by ring
  simp [h, zmod2_add_self]

theorem anchor_add {n m : ℕ} (u : Fin n) (v : Fin m) (h1 h2 : Fin n → Fin m → ZMod 2) :
    anchor u v (fun i j => h1 i j + h2 i j) = anchor u v h1 + anchor u v h2 := by
  ext i j
  simp only [anchor, Matrix.add_apply]
  ring

theorem anchor_smul {n m : ℕ} (u : Fin n) (v : Fin m) (c : ZMod 2) (h : Fin n → Fin m → ZMod 2) :
    anchor u v (fun i j => c * h i j) = c • anchor u v h := by
  ext i j
  simp only [anchor, Matrix.smul_apply, smul_eq_mul]
  ring

theorem card_filter_fin_eq_countP {α : Type*} (l : List α) (p : α → Bool) :
    (Finset.univ.filter (fun idx : Fin l.length => p l[idx.val] = true)).card = l.countP p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons]
    have hsplit : (Finset.univ.filter (fun idx : Fin (a :: l).length => p (a :: l)[idx.val] = true)).card =
        (if p a = true then 1 else 0) +
        (Finset.univ.filter (fun idx : Fin l.length => p l[idx.val] = true)).card := by
      have hsum : ∀ (S : Finset (Fin (l.length + 1))), S.card =
          (if (0 : Fin (l.length + 1)) ∈ S then 1 else 0) +
          (Finset.univ.filter (fun idx : Fin l.length => idx.succ ∈ S)).card := by
        intro S
        have h1 : S.card = ∑ x : Fin (l.length + 1), if x ∈ S then 1 else 0 := by
          simp
        rw [h1, Fin.sum_univ_succ]
        congr 1
        simp
      have h2 := hsum (Finset.univ.filter (fun idx : Fin (a :: l).length => p (a :: l)[idx.val] = true))
      simpa using h2
    rw [hsplit, ih]
    cases p a <;> simp [Nat.add_comm]


def mon {n m : ℕ} {K : Type*} [DecidableEq K]
    (α : K → Fin n → ZMod 2) (β : K → Fin m → ZMod 2)
    (S T : Finset K) (i : Fin n) (j : Fin m) : ZMod 2 :=
  (∏ x ∈ S, α x i) * (∏ y ∈ T, β y j)

lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

lemma prod_mul_prod_zmod2 {K : Type*} [DecidableEq K] (f : K → ZMod 2) (S₁ S₂ : Finset K) :
    (∏ x ∈ S₁, f x) * (∏ x ∈ S₂, f x) = ∏ x ∈ S₁ ∪ S₂, f x := by
  induction S₁ using Finset.induction_on with
  | empty => simp
  | @insert a S₁ ha ih =>
    rw [Finset.prod_insert ha, Finset.insert_union, mul_assoc, ih]
    by_cases ha2 : a ∈ S₁ ∪ S₂
    · rw [Finset.insert_eq_of_mem ha2, ← Finset.mul_prod_erase _ _ ha2, ← mul_assoc, zmod2_mul_self]
    · rw [Finset.prod_insert ha2]

lemma mon_mul {n m : ℕ} {K : Type*} [DecidableEq K]
    (α : K → Fin n → ZMod 2) (β : K → Fin m → ZMod 2)
    (S₁ T₁ S₂ T₂ : Finset K) (i : Fin n) (j : Fin m) :
    mon α β S₁ T₁ i j * mon α β S₂ T₂ i j = mon α β (S₁ ∪ S₂) (T₁ ∪ T₂) i j := by
  unfold mon
  calc (∏ x ∈ S₁, α x i) * (∏ y ∈ T₁, β y j) * ((∏ x ∈ S₂, α x i) * (∏ y ∈ T₂, β y j))
      = ((∏ x ∈ S₁, α x i) * (∏ x ∈ S₂, α x i)) * ((∏ y ∈ T₁, β y j) * (∏ y ∈ T₂, β y j)) := by ring
    _ = (∏ x ∈ S₁ ∪ S₂, α x i) * (∏ y ∈ T₁ ∪ T₂, β y j) := by
        rw [prod_mul_prod_zmod2, prod_mul_prod_zmod2]

def PolyDeg {n m : ℕ} {K : Type*} [DecidableEq K]
    (α : K → Fin n → ZMod 2) (β : K → Fin m → ZMod 2) (D : ℕ) :
    Submodule (ZMod 2) (Fin n → Fin m → ZMod 2) :=
  Submodule.span (ZMod 2) {f | ∃ S T : Finset K, S.card + T.card ≤ D ∧ f = mon α β S T}

lemma polyDeg_mono {n m : ℕ} {K : Type*} [DecidableEq K]
    (α : K → Fin n → ZMod 2) (β : K → Fin m → ZMod 2) {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) :
    PolyDeg α β D₁ ≤ PolyDeg α β D₂ := by
  apply Submodule.span_mono
  rintro f ⟨S, T, hST, rfl⟩
  exact ⟨S, T, le_trans hST h, rfl⟩

lemma polyDeg_mul {n m : ℕ} {K : Type*} [DecidableEq K]
    (α : K → Fin n → ZMod 2) (β : K → Fin m → ZMod 2) {D₁ D₂ : ℕ}
    {f g : Fin n → Fin m → ZMod 2}
    (hf : f ∈ PolyDeg α β D₁) (hg : g ∈ PolyDeg α β D₂) :
    (fun i j => f i j * g i j) ∈ PolyDeg α β (D₁ + D₂) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S₁, T₁, h1, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨S₂, T₂, h2, rfl⟩ := hg
      apply Submodule.subset_span
      refine ⟨S₁ ∪ S₂, T₁ ∪ T₂, ?_, ?_⟩
      · have hs := Finset.card_union_le S₁ S₂
        have ht := Finset.card_union_le T₁ T₂
        omega
      · funext i j
        exact mon_mul α β S₁ T₁ S₂ T₂ i j
    | zero =>
      have : (fun i j => mon α β S₁ T₁ i j * (0 : Fin n → Fin m → ZMod 2) i j) = 0 := by
        funext i j; simp
      rw [this]
      exact Submodule.zero_mem _
    | add g₁ g₂ _ _ ih1 ih2 =>
      have : (fun i j => mon α β S₁ T₁ i j * (g₁ + g₂) i j) =
          (fun i j => mon α β S₁ T₁ i j * g₁ i j) + (fun i j => mon α β S₁ T₁ i j * g₂ i j) := by
        funext i j; simp [mul_add]
      rw [this]
      exact Submodule.add_mem _ ih1 ih2
    | smul c g₁ _ ih =>
      have : (fun i j => mon α β S₁ T₁ i j * (c • g₁) i j) =
          c • (fun i j => mon α β S₁ T₁ i j * g₁ i j) := by
        funext i j; simp; ring
      rw [this]
      exact Submodule.smul_mem _ c ih
  | zero =>
    have : (fun i j => (0 : Fin n → Fin m → ZMod 2) i j * g i j) = 0 := by
      funext i j; simp
    rw [this]
    exact Submodule.zero_mem _
  | add f₁ f₂ _ _ ih1 ih2 =>
    have : (fun i j => (f₁ + f₂) i j * g i j) =
        (fun i j => f₁ i j * g i j) + (fun i j => f₂ i j * g i j) := by
      funext i j; simp [add_mul]
    rw [this]
    exact Submodule.add_mem _ ih1 ih2
  | smul c f₁ _ ih =>
    have : (fun i j => (c • f₁) i j * g i j) = c • (fun i j => f₁ i j * g i j) := by
      funext i j; simp; ring
    rw [this]
    exact Submodule.smul_mem _ c ih

lemma polyDeg_const {n m : ℕ} {K : Type*} [DecidableEq K]
    (α : K → Fin n → ZMod 2) (β : K → Fin m → ZMod 2) (D : ℕ) (c : ZMod 2) :
    (fun _ _ => c) ∈ PolyDeg α β D := by
  let oneFn : Fin n → Fin m → ZMod 2 := fun _ _ => 1
  have h1 : oneFn = mon α β ∅ ∅ := by
    funext i j; simp [oneFn, mon]
  have hm : oneFn ∈ PolyDeg α β D := by
    rw [h1]
    exact Submodule.subset_span ⟨∅, ∅, by simp, rfl⟩
  have : (fun (_ : Fin n) (_ : Fin m) => c) = c • oneFn := by
    funext i j; simp [oneFn]
  rw [this]
  exact Submodule.smul_mem _ c hm

lemma polyDeg_alpha {n m : ℕ} {K : Type*} [DecidableEq K]
    (α : K → Fin n → ZMod 2) (β : K → Fin m → ZMod 2) {D : ℕ} (hD : 1 ≤ D) (x : K) :
    (fun i (_ : Fin m) => α x i) ∈ PolyDeg α β D := by
  apply Submodule.subset_span
  refine ⟨{x}, ∅, by simp [hD], ?_⟩
  funext i j; simp [mon]

lemma polyDeg_beta {n m : ℕ} {K : Type*} [DecidableEq K]
    (α : K → Fin n → ZMod 2) (β : K → Fin m → ZMod 2) {D : ℕ} (hD : 1 ≤ D) (y : K) :
    (fun (_ : Fin n) j => β y j) ∈ PolyDeg α β D := by
  apply Submodule.subset_span
  refine ⟨∅, {y}, by simp [hD], ?_⟩
  funext i j; simp [mon]

lemma rank_anchor_polyDeg {n m : ℕ} {K : Type*} [Fintype K] [DecidableEq K]
    (u : Fin n) (v : Fin m)
    (α : K → Fin n → ZMod 2) (β : K → Fin m → ZMod 2)
    (hα0 : ∀ x, α x u = 0) (hβ0 : ∀ y, β y v = 0)
    (b : ℕ) {f : Fin n → Fin m → ZMod 2} (hf : f ∈ PolyDeg α β (2 * b)) :
    (anchor u v f).rank ≤
      (∑ j ∈ Finset.range b, Nat.choose (Fintype.card K) (j + 1)) +
      (∑ j ∈ Finset.range (b - 1), Nat.choose (Fintype.card K) (j + 1)) := by
  let F1 : Finset (Finset K) := Finset.univ.powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ b)
  let F2 : Finset (Finset K) := Finset.univ.powerset.filter (fun T => 1 ≤ T.card ∧ T.card ≤ b - 1)
  have hF1_card : F1.card = ∑ j ∈ Finset.range b, Nat.choose (Fintype.card K) (j + 1) := by
    have hmaps : ∀ S ∈ F1, S.card - 1 ∈ Finset.range b := by
      intro S hS
      rw [Finset.mem_filter] at hS
      rw [Finset.mem_range]
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have heq : F1.filter (fun S => S.card - 1 = j) =
        (Finset.univ : Finset K).powersetCard (j + 1) := by
      ext S
      simp only [F1, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      omega
    rw [heq, Finset.card_powersetCard, Finset.card_univ]
  have hF2_card : F2.card = ∑ j ∈ Finset.range (b - 1), Nat.choose (Fintype.card K) (j + 1) := by
    have hmaps : ∀ T ∈ F2, T.card - 1 ∈ Finset.range (b - 1) := by
      intro T hT
      rw [Finset.mem_filter] at hT
      rw [Finset.mem_range]
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have heq : F2.filter (fun T => T.card - 1 = j) =
        (Finset.univ : Finset K).powersetCard (j + 1) := by
      ext T
      simp only [F2, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      omega
    rw [heq, Finset.card_powersetCard, Finset.card_univ]
  have hsplit : ∃ (A1 A2 : Matrix (Fin n) (Fin m) (ZMod 2)),
      anchor u v f = A1 + A2 ∧
      (∃ Q1 : Matrix F1 (Fin m) (ZMod 2),
        A1 = Matrix.of (fun (i : Fin n) (S : F1) => ∏ x ∈ S.val, α x i) * Q1) ∧
      (∃ P2 : Matrix (Fin n) F2 (ZMod 2),
        A2 = P2 * Matrix.of (fun (T : F2) (j : Fin m) => ∏ y ∈ T.val, β y j)) := by
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨S, T, hST, rfl⟩ := hg
      by_cases hS0 : S = ∅
      · subst hS0
        have ha0 : anchor u v (mon α β ∅ T) = 0 := by
          have : mon α β ∅ T = fun _ j => (0 : ZMod 2) + ∏ y ∈ T, β y j := by
            funext i j; simp [mon]
          rw [this, anchor_split]
        exact ⟨0, 0, by simp [ha0], ⟨0, by simp⟩, ⟨0, by simp⟩⟩
      · by_cases hT0 : T = ∅
        · subst hT0
          have ha0 : anchor u v (mon α β S ∅) = 0 := by
            have : mon α β S ∅ = fun i _ => (∏ x ∈ S, α x i) + 0 := by
              funext i j; simp [mon]
            rw [this, anchor_split]
          exact ⟨0, 0, by simp [ha0], ⟨0, by simp⟩, ⟨0, by simp⟩⟩
        · have hSpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
          have hTpos : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
          have hprod_u : ∏ x ∈ S, α x u = 0 := by
            obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
            exact Finset.prod_eq_zero hx0 (hα0 x0)
          have hprod_v : ∏ y ∈ T, β y v = 0 := by
            obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr hT0
            exact Finset.prod_eq_zero hy0 (hβ0 y0)
          have ha_eq : anchor u v (mon α β S T) = Matrix.of (mon α β S T) := by
            ext i j
            simp only [anchor, mon, Matrix.of_apply, hprod_u, hprod_v, zero_mul, mul_zero, add_zero]
          by_cases hSb : S.card ≤ b
          · have hSmem : S ∈ F1 := Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hSpos, hSb⟩
            refine ⟨Matrix.of (mon α β S T), 0, by simp [ha_eq], ?_, ⟨0, by simp⟩⟩
            refine ⟨Matrix.of (fun (S' : F1) (j : Fin m) => if S'.val = S then ∏ y ∈ T, β y j else 0), ?_⟩
            ext i j
            rw [Matrix.mul_apply]
            simp only [Matrix.of_apply, mon]
            rw [Finset.sum_eq_single (⟨S, hSmem⟩ : F1)]
            · simp
            · intro S' _ hne
              have : S'.val ≠ S := fun h => hne (Subtype.ext h)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hTb : T.card ≤ b - 1 := by omega
            have hTmem : T ∈ F2 := Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hTpos, hTb⟩
            refine ⟨0, Matrix.of (mon α β S T), by simp [ha_eq], ⟨0, by simp⟩, ?_⟩
            refine ⟨Matrix.of (fun (i : Fin n) (T' : F2) => if T'.val = T then ∏ x ∈ S, α x i else 0), ?_⟩
            ext i j
            rw [Matrix.mul_apply]
            simp only [Matrix.of_apply, mon]
            rw [Finset.sum_eq_single (⟨T, hTmem⟩ : F2)]
            · simp
            · intro T' _ hne
              have : T'.val ≠ T := fun h => hne (Subtype.ext h)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
    | zero =>
      have : anchor u v (0 : Fin n → Fin m → ZMod 2) = 0 := anchor_const u v 0
      exact ⟨0, 0, by simp [this], ⟨0, by simp⟩, ⟨0, by simp⟩⟩
    | add f1 f2 _ _ ih1 ih2 =>
      obtain ⟨A1, A2, ha, ⟨Q1, hQ1⟩, ⟨P2, hP2⟩⟩ := ih1
      obtain ⟨B1, B2, hb, ⟨Q1', hQ1'⟩, ⟨P2', hP2'⟩⟩ := ih2
      refine ⟨A1 + B1, A2 + B2, ?_, ⟨Q1 + Q1', ?_⟩, ⟨P2 + P2', ?_⟩⟩
      · change anchor u v (fun i j => f1 i j + f2 i j) = _
        rw [anchor_add, ha, hb]; abel
      · rw [Matrix.mul_add, hQ1, hQ1']
      · rw [Matrix.add_mul, hP2, hP2']
    | smul c f1 _ ih =>
      obtain ⟨A1, A2, ha, ⟨Q1, hQ1⟩, ⟨P2, hP2⟩⟩ := ih
      refine ⟨c • A1, c • A2, ?_, ⟨c • Q1, ?_⟩, ⟨c • P2, ?_⟩⟩
      · change anchor u v (fun i j => c * f1 i j) = _
        rw [anchor_smul, ha, smul_add]
      · rw [Matrix.mul_smul, hQ1]
      · rw [Matrix.smul_mul, hP2]
  obtain ⟨A1, A2, hsum, ⟨Q1, hQ1⟩, ⟨P2, hP2⟩⟩ := hsplit
  have hr1 : A1.rank ≤ F1.card := by
    rw [hQ1]
    calc (Matrix.of (fun (i : Fin n) (S : F1) => ∏ x ∈ S.val, α x i) * Q1).rank
        ≤ (Matrix.of (fun (i : Fin n) (S : F1) => ∏ x ∈ S.val, α x i)).rank :=
          Matrix.rank_mul_le_left _ _
      _ ≤ Module.finrank (ZMod 2) (F1 → ZMod 2) := LinearMap.finrank_range_le _
      _ = F1.card := by rw [Module.finrank_pi]; simp
  have hr2 : A2.rank ≤ F2.card := by
    rw [hP2]
    calc (P2 * Matrix.of (fun (T : F2) (j : Fin m) => ∏ y ∈ T.val, β y j)).rank
        ≤ P2.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Module.finrank (ZMod 2) (F2 → ZMod 2) := LinearMap.finrank_range_le _
      _ = F2.card := by rw [Module.finrank_pi]; simp
  have hr_add : (A1 + A2).rank ≤ A1.rank + A2.rank := by
    let S1 : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.range A1.mulVecLin
    let S2 : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.range A2.mulVecLin
    have hrange : LinearMap.range (A1 + A2).mulVecLin ≤ S1 ⊔ S2 := by
      rintro _ ⟨x, rfl⟩
      have hmul : (A1 + A2).mulVecLin x = A1.mulVecLin x + A2.mulVecLin x := by
        simp only [Matrix.mulVecLin_apply, Matrix.add_mulVec]
      rw [hmul]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq S1 S2
    have hmono := Submodule.finrank_mono hrange
    change (A1 + A2).rank ≤ Module.finrank (ZMod 2) ↥(S1 ⊔ S2) at hmono
    change Module.finrank (ZMod 2) ↥(S1 ⊔ S2) + Module.finrank (ZMod 2) ↥(S1 ⊓ S2) =
      A1.rank + A2.rank at hsup
    omega
  rw [hsum, ← hF1_card, ← hF2_card]
  exact le_trans hr_add (Nat.add_le_add hr1 hr2)

lemma lower_bound_general {n m d : ℕ} (G : Fin n → Fin m → Bool) (u : Fin n) (v : Fin m)
    (C : Circuit)
    (hlen : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (hrb : ReadsBack (n + m) C)
    (hrep : Represents G C)
    (hdep : (depthsOf (n + m) C.gates).getD C.output 0 ≤ d + 1) :
    let t := C.gates.countP nlGate
    (anchor u v (fun i j => b2z (G i j))).rank ≤
      (∑ j ∈ Finset.range (2 ^ d), Nat.choose (2 * t) (j + 1)) +
      (∑ j ∈ Finset.range (2 ^ d - 1), Nat.choose (2 * t) (j + 1)) := by
  intro t
  let val : ℕ → Fin n → Fin m → ZMod 2 :=
    fun k i j => b2z ((wiresOf (oneEach i j) C.gates).getD k false)
  let dep : ℕ → ℕ := fun k => (depthsOf (n + m) C.gates).getD k 0
  let NL : Finset (Fin C.gates.length) :=
    Finset.univ.filter (fun idx => nlGate (C.gates[idx.val]) = true)
  have hNL_card : NL.card = t := card_filter_fin_eq_countP C.gates nlGate
  have hrb' : ∀ (idx : ℕ) (hidx : idx < C.gates.length),
      ∀ a ∈ (C.gates[idx]).inputs, a < n + m + idx := by
    intro idx hidx a ha
    have h := hrb idx hidx a
    unfold gateAt at h
    rw [List.getD_eq_getElem _ _ hidx] at h
    exact h ha
  have hval_gate : ∀ (idx : ℕ) (hidx : idx < C.gates.length) (i : Fin n) (j : Fin m),
      val (n + m + idx) i j =
        b2z ((C.gates[idx]).op.eval ((C.gates[idx]).inputs.map fun a =>
          (wiresOf (oneEach i j) C.gates).getD a false)) := by
    intro idx hidx i j
    unfold val
    have h := wiresOf_getD_gate (oneEach i j) C.gates hidx (by
      intro a ha; rw [oneEach_length]; exact hrb' idx hidx a ha)
    rw [oneEach_length] at h
    rw [h]
  have hdep_gate : ∀ (idx : ℕ) (hidx : idx < C.gates.length),
      dep (n + m + idx) =
        ((C.gates[idx]).inputs.map dep).foldr max 0 + (nlGate (C.gates[idx])).toNat := by
    intro idx hidx
    exact depthsOf_getD_gate (n + m) C.gates hidx (hrb' idx hidx)
  have hdecomp_wire : ∀ k : ℕ,
      ∃ (r : Fin n → ZMod 2) (s : Fin m → ZMod 2) (c : NL → ZMod 2),
        (∀ p : NL, c p ≠ 0 → n + m + p.val.val ≤ k ∧ dep (n + m + p.val.val) ≤ dep k) ∧
        ∀ i j, val k i j = r i + s j + ∑ p : NL, c p * val (n + m + p.val.val) i j := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk1 : k < n + m
      · by_cases hk0 : k < n
        · refine ⟨fun i => b2z (decide (k = i.val)), fun _ => 0, fun _ => 0, by simp, fun i j => ?_⟩
          unfold val
          rw [wiresOf_getD_input _ _ (by rw [oneEach_length]; exact hk1),
            oneEach_getD_left i j hk0]
          simp
        · refine ⟨fun _ => 0, fun j => b2z (decide (k - n = j.val)), fun _ => 0, by simp, fun i j => ?_⟩
          unfold val
          rw [wiresOf_getD_input _ _ (by rw [oneEach_length]; exact hk1),
            oneEach_getD_right i j (by omega) hk1]
          simp
      · by_cases hk2 : k < n + m + C.gates.length
        · let idx : Fin C.gates.length := ⟨k - (n + m), by omega⟩
          have hkeq : k = n + m + idx.val := by simp [idx]; omega
          rw [hkeq]
          let g := C.gates[idx.val]
          by_cases hnl : nlGate g = true
          · have hmem : idx ∈ NL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnl⟩
            let p0 : NL := ⟨idx, hmem⟩
            refine ⟨fun _ => 0, fun _ => 0, fun p => if p = p0 then 1 else 0, ?_, fun i j => ?_⟩
            · intro p hp
              have : p = p0 := by by_contra hne; simp [hne] at hp
              subst this; exact ⟨le_rfl, le_rfl⟩
            · simp only [zero_add]
              rw [Finset.sum_eq_single p0]
              · simp [p0]
              · intro p _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ p0) h
          · have hnlf : nlGate g = false := by cases h : nlGate g <;> simp_all
            have hdg := hdep_gate idx.val idx.isLt
            have hgl : g.inputs.length ≤ 2 := hlen g (List.getElem_mem idx.isLt)
            match hg_in : g.inputs with
            | [] =>
              refine ⟨fun _ => b2z (g.op.eval []), fun _ => 0, fun _ => 0, by simp, fun i j => ?_⟩
              rw [hval_gate idx.val idx.isLt i j]
              change b2z (g.op.eval (g.inputs.map _)) = _
              rw [hg_in]; simp
            | [a] =>
              have ha_lt : a < n + m + idx.val := hrb' idx.val idx.isLt a (by rw [hg_in]; simp)
              have ha_d : dep a ≤ dep (n + m + idx.val) := by
                change dep (n + m + idx.val) = (g.inputs.map dep).foldr max 0 + (nlGate g).toNat at hdg
                rw [hg_in] at hdg; simp at hdg; omega
              obtain ⟨ra, sa, ca, hca_supp, hca_eq⟩ := ih a (by omega)
              let c0 := b2z (g.op.eval [false])
              let c1 := b2z (g.op.eval [false]) + b2z (g.op.eval [true])
              refine ⟨fun i => c0 + c1 * ra i, fun j => c1 * sa j, fun p => c1 * ca p, ?_, fun i j => ?_⟩
              · intro p hp
                have hne : ca p ≠ 0 := fun h => hp (by simp [h])
                have hs := hca_supp p hne
                exact ⟨by omega, by omega⟩
              · rw [hval_gate idx.val idx.isLt i j]
                change b2z (g.op.eval (g.inputs.map _)) = _
                rw [hg_in, List.map_cons, List.map_nil]
                have hanf := anf_one (fun x => g.op.eval [x])
                  ((wiresOf (oneEach i j) C.gates).getD a false)
                change b2z (g.op.eval [_]) = c0 + c1 * val a i j at hanf
                rw [hanf, hca_eq i j, mul_add, mul_add, Finset.mul_sum]
                have hsm : ∑ p : NL, c1 * (ca p * val (n + m + p.val.val) i j) =
                    ∑ p : NL, c1 * ca p * val (n + m + p.val.val) i j :=
                  Finset.sum_congr rfl fun p _ => by ring
                rw [hsm]; ring
            | [a, b] =>
              have ha_lt : a < n + m + idx.val := hrb' idx.val idx.isLt a (by rw [hg_in]; simp)
              have hb_lt : b < n + m + idx.val := hrb' idx.val idx.isLt b (by rw [hg_in]; simp)
              have hab_d : dep a ≤ dep (n + m + idx.val) ∧ dep b ≤ dep (n + m + idx.val) := by
                change dep (n + m + idx.val) = (g.inputs.map dep).foldr max 0 + (nlGate g).toNat at hdg
                rw [hg_in] at hdg
                simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hdg
                omega
              obtain ⟨ra, sa, ca, hca_supp, hca_eq⟩ := ih a (by omega)
              obtain ⟨rb, sb, cb, hcb_supp, hcb_eq⟩ := ih b (by omega)
              have hxor : xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                  (xor (g.op.eval [true, false]) (g.op.eval [true, true])) = false := by
                unfold nlGate at hnlf; rw [hg_in] at hnlf; simpa using hnlf
              let c0 := b2z (g.op.eval [false, false])
              let c1 := b2z (g.op.eval [false, false]) + b2z (g.op.eval [true, false])
              let c2 := b2z (g.op.eval [false, false]) + b2z (g.op.eval [false, true])
              refine ⟨fun i => c0 + c1 * ra i + c2 * rb i,
                fun j => c1 * sa j + c2 * sb j,
                fun p => c1 * ca p + c2 * cb p, ?_, fun i j => ?_⟩
              · intro p hp
                by_cases h1 : ca p ≠ 0
                · have hs := hca_supp p h1; exact ⟨by omega, by omega⟩
                · push Not at h1
                  have h2 : cb p ≠ 0 := fun h => hp (by simp [h1, h])
                  have hs := hcb_supp p h2; exact ⟨by omega, by omega⟩
              · rw [hval_gate idx.val idx.isLt i j]
                change b2z (g.op.eval (g.inputs.map _)) = _
                rw [hg_in, List.map_cons, List.map_cons, List.map_nil]
                have hanf := anf_two (fun x y => g.op.eval [x, y])
                  ((wiresOf (oneEach i j) C.gates).getD a false)
                  ((wiresOf (oneEach i j) C.gates).getD b false)
                rw [hxor] at hanf
                have hbf : b2z false = 0 := rfl
                change b2z (g.op.eval [_, _]) = c0 + c1 * val a i j + c2 * val b i j + b2z false * _ at hanf
                rw [hbf, zero_mul, add_zero] at hanf
                rw [hanf, hca_eq i j, hcb_eq i j]
                have hsm : ∑ p : NL, (c1 * ca p + c2 * cb p) * val (n + m + p.val.val) i j =
                    c1 * (∑ p : NL, ca p * val (n + m + p.val.val) i j) +
                    c2 * (∑ p : NL, cb p * val (n + m + p.val.val) i j) := by
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun p _ => by ring
                rw [hsm]; ring
            | _ :: _ :: _ :: _ =>
              rw [hg_in] at hgl; simp at hgl
        · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, by simp, fun i j => ?_⟩
          unfold val
          have hge : (wiresOf (oneEach i j) C.gates).length ≤ k := by
            rw [wiresOf_length, oneEach_length]; omega
          rw [List.getD_eq_default _ _ hge]; simp [b2z]
  have hNL_inputs : ∀ p : NL, ∃ a b : ℕ,
      (C.gates[p.val.val]).inputs = [a, b] ∧
      a < n + m + p.val.val ∧ b < n + m + p.val.val ∧
      dep a + 1 ≤ dep (n + m + p.val.val) ∧ dep b + 1 ≤ dep (n + m + p.val.val) := by
    intro p
    have hnl : nlGate (C.gates[p.val.val]) = true := (Finset.mem_filter.mp p.property).2
    have hlen2 : (C.gates[p.val.val]).inputs.length = 2 := by
      unfold nlGate at hnl; rw [Bool.and_eq_true] at hnl; simpa using hnl.1
    obtain ⟨a, b, hab⟩ : ∃ a b, (C.gates[p.val.val]).inputs = [a, b] := by
      match h : (C.gates[p.val.val]).inputs with
      | [a, b] => exact ⟨a, b, rfl⟩
      | [] => rw [h] at hlen2; simp at hlen2
      | [_] => rw [h] at hlen2; simp at hlen2
      | _ :: _ :: _ :: _ => rw [h] at hlen2; simp at hlen2
    have ha := hrb' p.val.val p.val.isLt a (by rw [hab]; simp)
    have hb := hrb' p.val.val p.val.isLt b (by rw [hab]; simp)
    have hdg := hdep_gate p.val.val p.val.isLt
    rw [hab, hnl] at hdg
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Bool.toNat_true] at hdg
    exact ⟨a, b, hab, ha, hb, by omega, by omega⟩
  choose in1 in2 hin_eq hin1_lt hin2_lt hin1_d hin2_d using hNL_inputs
  choose rw1 sw1 cw1 hcw1_supp hcw1_eq using fun p : NL => hdecomp_wire (in1 p)
  choose rw2 sw2 cw2 hcw2_supp hcw2_eq using fun p : NL => hdecomp_wire (in2 p)
  let K := NL ⊕ NL
  let α : K → Fin n → ZMod 2 := fun x i =>
    match x with
    | Sum.inl p => rw1 p i + rw1 p u
    | Sum.inr p => rw2 p i + rw2 p u
  let β : K → Fin m → ZMod 2 := fun y j =>
    match y with
    | Sum.inl p => sw1 p j + sw1 p v
    | Sum.inr p => sw2 p j + sw2 p v
  have hα0 : ∀ x : K, α x u = 0 := by
    rintro (p | p) <;> simp [α, zmod2_add_self]
  have hβ0 : ∀ y : K, β y v = 0 := by
    rintro (p | p) <;> simp [β, zmod2_add_self]
  have hNL_poly : ∀ m_idx : ℕ, ∀ p : NL, p.val.val = m_idx →
      val (n + m + p.val.val) ∈ PolyDeg α β (2 ^ dep (n + m + p.val.val)) := by
    intro m_idx
    induction m_idx using Nat.strong_induction_on with
    | ind m_idx ih =>
      intro p hp_eq
      have hdp_pos : 1 ≤ dep (n + m + p.val.val) := by
        have := hin1_d p; omega
      have hpow_pos : 1 ≤ 2 ^ (dep (n + m + p.val.val) - 1) := Nat.one_le_two_pow
      have h1_in : val (in1 p) ∈ PolyDeg α β (2 ^ (dep (n + m + p.val.val) - 1)) := by
        have hfun : val (in1 p) =
            (fun _ _ => rw1 p u + sw1 p v) +
            (fun i _ => α (Sum.inl p) i) +
            (fun _ j => β (Sum.inl p) j) +
            ∑ q : NL, cw1 p q • val (n + m + q.val.val) := by
          funext i j
          rw [hcw1_eq p i j]
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, α, β]
          have h2 : rw1 p i + sw1 p j =
              (rw1 p u + sw1 p v) + (rw1 p i + rw1 p u) + (sw1 p j + sw1 p v) := by
            have : (rw1 p u + sw1 p v) + (rw1 p i + rw1 p u) + (sw1 p j + sw1 p v) =
                rw1 p i + sw1 p j + ((rw1 p u + rw1 p u) + (sw1 p v + sw1 p v)) := by ring
            rw [this, zmod2_add_self, zmod2_add_self, add_zero, add_zero]
          rw [h2]
        rw [hfun]
        refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (polyDeg_const α β _ _) (polyDeg_alpha α β hpow_pos (Sum.inl p)))
          (polyDeg_beta α β hpow_pos (Sum.inl p))) ?_
        apply Submodule.sum_mem
        intro q _
        by_cases hq0 : cw1 p q = 0
        · rw [hq0, zero_smul]; exact Submodule.zero_mem _
        · apply Submodule.smul_mem
          have hsupp := hcw1_supp p q hq0
          have hqlt : q.val.val < m_idx := by have := hin1_lt p; omega
          have hqd : dep (n + m + q.val.val) ≤ dep (n + m + p.val.val) - 1 := by
            have := hin1_d p; omega
          exact polyDeg_mono α β (Nat.pow_le_pow_right (by norm_num) hqd) (ih q.val.val hqlt q rfl)
      have h2_in : val (in2 p) ∈ PolyDeg α β (2 ^ (dep (n + m + p.val.val) - 1)) := by
        have hfun : val (in2 p) =
            (fun _ _ => rw2 p u + sw2 p v) +
            (fun i _ => α (Sum.inr p) i) +
            (fun _ j => β (Sum.inr p) j) +
            ∑ q : NL, cw2 p q • val (n + m + q.val.val) := by
          funext i j
          rw [hcw2_eq p i j]
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, α, β]
          have h2 : rw2 p i + sw2 p j =
              (rw2 p u + sw2 p v) + (rw2 p i + rw2 p u) + (sw2 p j + sw2 p v) := by
            have : (rw2 p u + sw2 p v) + (rw2 p i + rw2 p u) + (sw2 p j + sw2 p v) =
                rw2 p i + sw2 p j + ((rw2 p u + rw2 p u) + (sw2 p v + sw2 p v)) := by ring
            rw [this, zmod2_add_self, zmod2_add_self, add_zero, add_zero]
          rw [h2]
        rw [hfun]
        refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (polyDeg_const α β _ _) (polyDeg_alpha α β hpow_pos (Sum.inr p)))
          (polyDeg_beta α β hpow_pos (Sum.inr p))) ?_
        apply Submodule.sum_mem
        intro q _
        by_cases hq0 : cw2 p q = 0
        · rw [hq0, zero_smul]; exact Submodule.zero_mem _
        · apply Submodule.smul_mem
          have hsupp := hcw2_supp p q hq0
          have hqlt : q.val.val < m_idx := by have := hin2_lt p; omega
          have hqd : dep (n + m + q.val.val) ≤ dep (n + m + p.val.val) - 1 := by
            have := hin2_d p; omega
          exact polyDeg_mono α β (Nat.pow_le_pow_right (by norm_num) hqd) (ih q.val.val hqlt q rfl)
      let g := C.gates[p.val.val]
      have hnl : nlGate g = true := (Finset.mem_filter.mp p.property).2
      have hxor : xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
          (xor (g.op.eval [true, false]) (g.op.eval [true, true])) = true := by
        unfold nlGate at hnl; rw [Bool.and_eq_true] at hnl; exact hnl.2
      let c0 := b2z (g.op.eval [false, false])
      let c1 := b2z (g.op.eval [false, false]) + b2z (g.op.eval [true, false])
      let c2 := b2z (g.op.eval [false, false]) + b2z (g.op.eval [false, true])
      have hfun : val (n + m + p.val.val) =
          (fun _ _ => c0) + c1 • val (in1 p) + c2 • val (in2 p) +
          (fun i j => val (in1 p) i j * val (in2 p) i j) := by
        funext i j
        rw [hval_gate p.val.val p.val.isLt i j]
        change b2z (g.op.eval (g.inputs.map _)) = _
        rw [hin_eq p, List.map_cons, List.map_cons, List.map_nil]
        have hanf := anf_two (fun x y => g.op.eval [x, y])
          ((wiresOf (oneEach i j) C.gates).getD (in1 p) false)
          ((wiresOf (oneEach i j) C.gates).getD (in2 p) false)
        rw [hxor] at hanf
        have hbt : b2z true = 1 := rfl
        change b2z (g.op.eval [_, _]) =
          c0 + c1 * val (in1 p) i j + c2 * val (in2 p) i j +
          b2z true * (val (in1 p) i j * val (in2 p) i j) at hanf
        rw [hbt, one_mul] at hanf
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hanf
      have h2eq : 2 ^ (dep (n + m + p.val.val) - 1) + 2 ^ (dep (n + m + p.val.val) - 1) =
          2 ^ dep (n + m + p.val.val) := by
        have hsucc : dep (n + m + p.val.val) = (dep (n + m + p.val.val) - 1) + 1 := by omega
        conv_rhs => rw [hsucc, pow_succ]
        omega
      have hle_half : 2 ^ (dep (n + m + p.val.val) - 1) ≤ 2 ^ dep (n + m + p.val.val) := by
        omega
      rw [hfun]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (polyDeg_const α β _ _)
        (Submodule.smul_mem _ _ (polyDeg_mono α β hle_half h1_in)))
        (Submodule.smul_mem _ _ (polyDeg_mono α β hle_half h2_in))) ?_
      rw [← h2eq]
      exact polyDeg_mul α β h1_in h2_in
  obtain ⟨rout, sout, cout, hcout_supp, hcout_eq⟩ := hdecomp_wire C.output
  let f_poly : Fin n → Fin m → ZMod 2 := fun i j =>
    ∑ p : NL, cout p * val (n + m + p.val.val) i j
  have hf_in : f_poly ∈ PolyDeg α β (2 * 2 ^ d) := by
    have hfun : f_poly = ∑ p : NL, cout p • val (n + m + p.val.val) := by
      funext i j; simp [f_poly]
    rw [hfun]
    apply Submodule.sum_mem
    intro p _
    by_cases hp0 : cout p = 0
    · rw [hp0, zero_smul]; exact Submodule.zero_mem _
    · apply Submodule.smul_mem
      have hdp : dep (n + m + p.val.val) ≤ d + 1 :=
        le_trans (hcout_supp p hp0).2 hdep
      have hpow : 2 ^ dep (n + m + p.val.val) ≤ 2 * 2 ^ d := by
        calc 2 ^ dep (n + m + p.val.val) ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) hdp
          _ = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
      exact polyDeg_mono α β hpow (hNL_poly p.val.val p rfl)
  have hAeq : anchor u v (fun i j => b2z (G i j)) = anchor u v f_poly := by
    have h1 : (fun i j => b2z (G i j)) = fun i j => (rout i + sout j) + f_poly i j := by
      funext i j
      have hval_out : b2z (G i j) = val C.output i j := by
        unfold val; rw [← hrep i j]; rfl
      rw [hval_out, hcout_eq i j]
    rw [h1, anchor_add, anchor_split, zero_add]
  rw [hAeq]
  have hKcard : Fintype.card K = 2 * t := by
    simp only [K, Fintype.card_sum, Fintype.card_coe, hNL_card]
    omega
  rw [← hKcard]
  exact rank_anchor_polyDeg u v α β hα0 hβ0 (2 ^ d) hf_in


end PEqualNP.Outside.L_meta_25658.RankBound

theorem PEqualNP.Outside.L_meta_25658_refutation : ¬ (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depth := fun (w : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  (C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate w 0)).getD C.output 0
∃ (n m : ℕ) (G : Fin n → Fin m → Bool) (u : Fin n) (v : Fin m),
  let entry := fun (a : Fin n) (b : Fin m) => if G a b then (1 : ZMod 2) else 0
  let A : Matrix (Fin n) (Fin m) (ZMod 2) := fun i j =>
    entry i j + entry i v + entry u j + entry u v
  let represents := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + m) C ∧
    PEqualNP.Represents.Represents G C
  let budget := fun (t b : ℕ) =>
    (∑ j ∈ Finset.range b, Nat.choose (2*t) (j+1)) +
    (∑ j ∈ Finset.range (b-1), Nat.choose (2*t) (j+1))
  ∃ (d : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
    represents C ∧ depth (n+m) C ≤ d+1 ∧
    budget (C.gates.countP nonlinear) (2^d) < A.rank
) := by
  rintro ⟨n, m, G, u, v, d, C, ⟨hlen, hrb, hrep⟩, hdep, hlt⟩
  exact (Nat.not_lt_of_ge (PEqualNP.Outside.L_meta_25658.RankBound.lower_bound_general (d := d) G u v C hlen hrb hrep hdep)) hlt
