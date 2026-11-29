import Mathlib.Combinatorics.Hall.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18397

open PEqualNP.CircuitLowerBounds

private def Joined (a b c : List Bool) : Prop :=
  b.length = a.length ∧ c.length = a.length ∧
    ∀ i, c.getD i false = (a.getD i false || b.getD i false)

private theorem joinedInputs {n : ℕ} (a b : Fin n → Bool) :
    Joined (List.ofFn a) (List.ofFn b) (List.ofFn fun i => a i || b i) := by
  refine ⟨by simp, by simp, ?_⟩
  intro i
  by_cases h : i < n
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

private theorem anyJoined {a b c : List Bool} (h : Joined a b c) (inputs : List ℕ) :
    (inputs.map (fun i => c.getD i false)).any id =
    ((inputs.map (fun i => a.getD i false)).any id ||
     (inputs.map (fun i => b.getD i false)).any id) := by
  induction inputs with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, List.any_cons, id_eq]
    rw [h.2.2 i, ih]
    ac_rfl

private theorem joinedAppend {a b c : List Bool} (h : Joined a b c) (x y : Bool) :
    Joined (a ++ [x]) (b ++ [y]) (c ++ [x || y]) := by
  rcases h with ⟨hb, hc, hw⟩
  refine ⟨by simp [hb], by simp [hc], ?_⟩
  intro i
  by_cases hi : i < a.length
  · rw [List.getD_append _ _ _ _ (by simpa [hc] using hi),
        List.getD_append _ _ _ _ hi,
        List.getD_append _ _ _ _ (by simpa [hb] using hi)]
    exact hw i
  · have hn := Nat.le_of_not_lt hi
    rw [List.getD_append_right _ _ _ _ (by simpa [hc] using hn),
        List.getD_append_right _ _ _ _ hn,
        List.getD_append_right _ _ _ _ (by simpa [hb] using hn), hc, hb]
    cases i - a.length <;> simp

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem foldJoined (gates : List Gate) (hor : ∀ g ∈ gates, g.op = .or)
    {a b c : List Bool} (h : Joined a b c) :
    Joined (gates.foldl step a) (gates.foldl step b) (gates.foldl step c) := by
  induction gates generalizing a b c with
  | nil => exact h
  | cons g gs ih =>
    simp only [List.foldl_cons]
    apply ih (fun q hq => hor q (List.mem_cons_of_mem g hq))
    simp only [step, hor g (List.mem_cons_self), GateOp.eval, anyJoined h]
    exact joinedAppend h _ _

private theorem outputJoined {n : ℕ} (C : Circuit) (hor : ∀ g ∈ C.gates, g.op = .or)
    (a b : Fin n → Bool) :
    C.eval (List.ofFn fun i => a i || b i) =
      (C.eval (List.ofFn a) || C.eval (List.ofFn b)) :=
  (foldJoined C.gates hor (joinedInputs a b)).2.2 C.output

end PEqualNP.Outside.L_meta_18397

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_18397 in
theorem PEqualNP.Outside.L_meta_18397.noAndCase : ∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (x4 : PEqualNP.CircuitLowerBounds.Circuit), (∀ (x5 x6 : Fin x1) (x7 x8 : Fin x2), x5 ≠ x6 → x7 ≠ x8 → ¬((x5, x7) ∈ x3 ∧ (x5, x8) ∈ x3 ∧ (x6, x7) ∈ x3 ∧ (x6, x8) ∈ x3)) → PEqualNP.TopForm.IsAO2 (x1 + x2) x4 → (∀ (x7 : Fin (x1 + x2) → Bool), PEqualNP.MetaComplexity.circuitFun (x1 + x2) x4 x7 = Decidable.decide (∃ (x8 : Fin x1) (x9 : Fin x2), (x8, x9) ∈ x3 ∧ x7 (Fin.castAdd x2 x8) = Bool.true ∧ x7 (Fin.natAdd x1 x9) = Bool.true)) → (¬∃ (x8 : Fin x4.gates.length), (x4.gates.get x8).op = PEqualNP.CircuitLowerBounds.GateOp.and) → ∃ (x9 : Finset (Fin x1)) (x10 : Finset (Fin x2)), (∀ x11 ∈ x3, x11.1 ∈ x9 ∨ x11.2 ∈ x10) ∧ x3.card + x9.card + x10.card ≤ x4.size + (1 : ℕ) := by
  intro m n E C _ hAO correct noAnd
  have hOr : ∀ g ∈ C.gates, g.op = .or := by
    intro g hg
    rcases hAO.1 g hg with h | h
    · obtain ⟨i, hi⟩ := List.mem_iff_get.mp hg
      exact (noAnd ⟨i, (congrArg Gate.op hi).trans h⟩).elim
    · exact h
  have disjoint (u : Fin m) (v : Fin n) : Fin.castAdd n u ≠ Fin.natAdd m v := by
    intro h
    have he := congrArg Fin.val h
    change u.val = m + v.val at he
    have hu := u.isLt
    omega
  have noEdge : ∀ e, e ∉ E := by
    rintro ⟨u, v⟩ hv
    let a : Fin (m + n) → Bool := fun i => decide (i = Fin.castAdd n u)
    let b : Fin (m + n) → Bool := fun i => decide (i = Fin.natAdd m v)
    have ha : C.eval (List.ofFn a) = false := by
      change circuitFun (m + n) C a = false
      rw [correct, decide_eq_false_iff_not]
      rintro ⟨i, j, _, _, hj⟩
      exact disjoint u j ((of_decide_eq_true hj).symm)
    have hb : C.eval (List.ofFn b) = false := by
      change circuitFun (m + n) C b = false
      rw [correct, decide_eq_false_iff_not]
      rintro ⟨i, j, _, hi, _⟩
      exact disjoint i v (of_decide_eq_true hi)
    have hab : C.eval (List.ofFn fun i => a i || b i) = true := by
      change circuitFun (m + n) C (fun i => a i || b i) = true
      rw [correct, decide_eq_true_eq]
      exact ⟨u, v, hv, by simp [a], by simp [b]⟩
    have h := outputJoined C hOr a b
    rw [ha, hb, hab] at h
    contradiction
  have hE : E = ∅ := Finset.eq_empty_iff_forall_notMem.mpr noEdge
  subst E
  exact ⟨∅, ∅, by simp, by simp⟩

namespace PEqualNP.Outside.L_meta_18397

def Posted : Prop := ∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (x4 : PEqualNP.CircuitLowerBounds.Circuit), (∀ (x5 x6 : Fin x1) (x7 x8 : Fin x2), x5 ≠ x6 → x7 ≠ x8 → ¬((x5, x7) ∈ x3 ∧ (x5, x8) ∈ x3 ∧ (x6, x7) ∈ x3 ∧ (x6, x8) ∈ x3)) → PEqualNP.TopForm.IsAO2 (x1 + x2) x4 → (∀ (x7 : Fin (x1 + x2) → Bool), PEqualNP.MetaComplexity.circuitFun (x1 + x2) x4 x7 = Decidable.decide (∃ (x8 : Fin x1) (x9 : Fin x2), (x8, x9) ∈ x3 ∧ x7 (Fin.castAdd x2 x8) = Bool.true ∧ x7 (Fin.natAdd x1 x9) = Bool.true)) → (∃ (x8 : Fin x4.gates.length), (x4.gates.get x8).op = PEqualNP.CircuitLowerBounds.GateOp.and) → ∃ (x9 : Finset (Fin x1)) (x10 : Finset (Fin x2)), (∀ x11 ∈ x3, x11.1 ∈ x9 ∨ x11.2 ∈ x10) ∧ x3.card + x9.card + x10.card ≤ x4.size + (1 : ℕ)

def Global : Prop := ∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (x4 : PEqualNP.CircuitLowerBounds.Circuit), (∀ (x5 x6 : Fin x1) (x7 x8 : Fin x2), x5 ≠ x6 → x7 ≠ x8 → ¬((x5, x7) ∈ x3 ∧ (x5, x8) ∈ x3 ∧ (x6, x7) ∈ x3 ∧ (x6, x8) ∈ x3)) → PEqualNP.TopForm.IsAO2 (x1 + x2) x4 → (∀ (x7 : Fin (x1 + x2) → Bool), PEqualNP.MetaComplexity.circuitFun (x1 + x2) x4 x7 = Decidable.decide (∃ (x8 : Fin x1) (x9 : Fin x2), (x8, x9) ∈ x3 ∧ x7 (Fin.castAdd x2 x8) = Bool.true ∧ x7 (Fin.natAdd x1 x9) = Bool.true)) → ∃ (x9 : Finset (Fin x1)) (x10 : Finset (Fin x2)), (∀ x11 ∈ x3, x11.1 ∈ x9 ∨ x11.2 ∈ x10) ∧ x3.card + x9.card + x10.card ≤ x4.size + (1 : ℕ)
theorem posted_iff_global : Posted ↔ Global := by
  constructor
  · intro hip n m E C sq ao rep
    classical
    by_cases h : ∃ i : Fin C.gates.length, (C.gates.get i).op = .and
    · exact hip n m E C sq ao rep h
    · exact noAndCase n m E C sq ao rep h
  · intro hip n m E C sq ao rep _
    exact hip n m E C sq ao rep

private theorem saturate {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (r : α → β → Prop) (A : Finset α) (B : Finset β)
    (cov : ∀ a b, r a b → a ∈ A ∨ b ∈ B)
    (minimal : ∀ (X : Finset α) (Y : Finset β),
      (∀ a b, r a b → a ∈ X ∨ b ∈ Y) → A.card+B.card ≤ X.card+Y.card) :
    ∃ f : A → β, Function.Injective f ∧ ∀ a : A, r a (f a) ∧ f a ∉ B := by
  classical
  let adj (a : A) := Finset.univ.filter fun b => r a b ∧ b ∉ B
  have hall (s : Finset A) : s.card ≤ (s.biUnion adj).card := by
    let X : Finset α := s.map (Function.Embedding.subtype _)
    let Y := s.biUnion adj
    have Xsub : X ⊆ A := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
      exact i.property
    have replacement : ∀ a b, r a b → a ∈ A \ X ∨ b ∈ B ∪ Y := by
      intro a b h
      by_cases hb : b ∈ B
      · exact Or.inr (Finset.mem_union_left _ hb)
      have ha := (cov a b h).resolve_right hb
      by_cases hx : a ∈ X
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
        exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hb⟩⟩))
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨ha,hx⟩)
    have bound := minimal _ _ replacement
    have card := Finset.card_sdiff_add_card_eq_card Xsub
    have union := Finset.card_union_le B Y
    have sizeX : X.card = s.card := Finset.card_map _
    change s.card ≤ Y.card
    omega
  obtain ⟨f,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' adj).mp hall
  exact ⟨f,inj,fun a => (Finset.mem_filter.mp (mem a)).2⟩

theorem matchingCover (n m : ℕ) (E : Finset (Fin n × Fin m)) :
    ∃ (M : Finset (Fin n × Fin m)) (A : Finset (Fin n)) (B : Finset (Fin m)),
      M ⊆ E ∧ Set.InjOn Prod.fst (M : Set (Fin n × Fin m)) ∧
      Set.InjOn Prod.snd (M : Set (Fin n × Fin m)) ∧
      (∀ e ∈ E, e.1 ∈ A ∨ e.2 ∈ B) ∧ A.card+B.card ≤ M.card := by
  classical
  let cover (A : Finset (Fin n)) (B : Finset (Fin m)) :=
    ∀ a b, (a,b) ∈ E → a ∈ A ∨ b ∈ B
  have has : ∃ k, ∃ A B, cover A B ∧ A.card+B.card = k :=
    ⟨_,Finset.univ,∅,fun a _ _ => Or.inl (Finset.mem_univ a),rfl⟩
  obtain ⟨A,B,cov,least⟩ := Nat.find_spec has
  have minAB (X Y) (h : cover X Y) : A.card+B.card ≤ X.card+Y.card := by
    rw [least]
    exact Nat.find_min' has ⟨X,Y,h,rfl⟩
  obtain ⟨f,fi,hf⟩ := saturate (fun (a : Fin n) (b : Fin m) => (a,b) ∈ E) A B cov minAB
  obtain ⟨g,gi,hg⟩ := saturate (fun (b : Fin m) (a : Fin n) => (a,b) ∈ E) B A
    (fun b a h => (cov a b h).symm) (fun Y X h => by
      simpa only [Nat.add_comm] using minAB X Y (fun a b he => (h b a he).symm))
  let pair : A ⊕ B → Fin n × Fin m := Sum.elim (fun a => (a.val,f a)) (fun b => (g b,b.val))
  have first : Function.Injective (Prod.fst ∘ pair) := by
    intro i j eq
    cases i with
    | inl a =>
      cases j with
      | inl a' => exact congrArg Sum.inl (Subtype.ext eq)
      | inr b => exact False.elim ((hg b).2 ((show a.val = g b from eq) ▸ a.property))
    | inr b =>
      cases j with
      | inl a => exact False.elim ((hg b).2 ((show a.val = g b from eq.symm) ▸ a.property))
      | inr b' => exact congrArg Sum.inr (gi eq)
  have second : Function.Injective (Prod.snd ∘ pair) := by
    intro i j eq
    cases i with
    | inl a =>
      cases j with
      | inl a' => exact congrArg Sum.inl (fi eq)
      | inr b => exact False.elim ((hf a).2 ((show b.val = f a from eq.symm) ▸ b.property))
    | inr b =>
      cases j with
      | inl a => exact False.elim ((hf a).2 ((show b.val = f a from eq) ▸ b.property))
      | inr b' => exact congrArg Sum.inr (Subtype.ext eq)
  let M := Finset.univ.image pair
  refine ⟨M,A,B,?_,?_,?_,fun e he => cov _ _ he,?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    cases i with
    | inl a => exact (hf a).1
    | inr b => exact (hg b).1
  · intro e he e' he' eq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he'
    exact congrArg pair (first eq)
  · intro e he e' he' eq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he'
    exact congrArg pair (second eq)
  · simp [M,Finset.card_image_of_injective _ (Function.Injective.of_comp first)]


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm

def Match {n m : ℕ} (M : Finset (Fin n × Fin m)) : Prop :=
  Set.InjOn Prod.fst (M : Set (Fin n × Fin m)) ∧ Set.InjOn Prod.snd (M : Set (Fin n × Fin m))

theorem weakDual {n m : ℕ} (E M : Finset (Fin n × Fin m)) (A : Finset (Fin n)) (B : Finset (Fin m))
    (sub : M ⊆ E) (mat : Match M) (cov : ∀ e ∈ E, e.1 ∈ A ∨ e.2 ∈ B) :
    M.card ≤ A.card + B.card := by
  classical
  let L := M.filter fun e => e.1 ∈ A
  let R := M \ L
  have ls : L ⊆ M := Finset.filter_subset _ _
  have rs : R ⊆ M := Finset.sdiff_subset
  have hl : L.image Prod.fst ⊆ A := by
    rintro _ hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp he).2
  have hr : R.image Prod.snd ⊆ B := by
    rintro _ hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨em,el⟩ := Finset.mem_sdiff.mp he
    exact (cov e (sub em)).resolve_left fun ea => el (Finset.mem_filter.mpr ⟨em,ea⟩)
  have hlc := Finset.card_le_card hl
  have hrc := Finset.card_le_card hr
  rw [Finset.card_image_of_injOn (fun x hx y hy eq => mat.1 (ls hx) (ls hy) eq)] at hlc
  rw [Finset.card_image_of_injOn (fun x hx y hy eq => mat.2 (rs hx) (rs hy) eq)] at hrc
  have total : R.card + L.card = M.card := Finset.card_sdiff_add_card_eq_card ls
  omega

def Scalar : Prop := ∀ (n m : ℕ) (E : Finset (Fin n × Fin m)) (C : Circuit),
  (∀ p q l k, p ≠ q → l ≠ k → ¬((p,l)∈E ∧ (p,k)∈E ∧ (q,l)∈E ∧ (q,k)∈E)) →
  IsAO2 (n+m) C →
  (∀ x, circuitFun (n+m) C x = decide (∃ p l, (p,l)∈E ∧ x (Fin.castAdd m p)=true ∧ x (Fin.natAdd n l)=true)) →
  ∀ T ⊆ E, Match T → E.card + T.card ≤ C.size + 1

theorem posted_iff_all_matchings : Posted ↔ Scalar := by
  rw [posted_iff_global]
  constructor
  · intro h n m E C sq ao rep T sub mt
    obtain ⟨A,B,cov,budget⟩ := h n m E C sq ao rep
    have pay := weakDual E T A B sub mt cov
    omega
  · intro h n m E C sq ao rep
    obtain ⟨T,A,B,sub,ht,hb,cover,sz⟩ := matchingCover n m E
    have bound := h n m E C sq ao rep T sub ⟨ht,hb⟩
    exact ⟨A,B,cover,by omega⟩

end PEqualNP.Outside.L_meta_18397
