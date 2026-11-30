import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17679
open PEqualNP.MetaComplexity.NestedCover
open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

def Good (base : ℕ) (gs : List Gate) := ∀ j (hj : j<gs.length),
  (gs[j].op = .and ∨ gs[j].op = .or) ∧ gs[j].inputs.length = 2 ∧ ∀ i ∈ gs[j].inputs, i < base+j
theorem good_iff (n) (C : Circuit) : Good n C.gates ↔ IsAO2 n C := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro g hg; obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg; exact (h j hj).1
    · intro j hj k hk
      have eq : gateAt C j = C.gates[j] := by simp [gateAt,List.getD,hj]
      exact (h j hj).2.2 k (eq ▸ hk)
    · intro g hg; obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg; exact (h j hj).2.1
  · rintro ⟨hm,hb,ha⟩ j hj
    have eq : gateAt C j = C.gates[j] := by simp [gateAt,List.getD,hj]
    exact ⟨hm _ (List.getElem_mem hj),ha _ (List.getElem_mem hj),fun k hk => hb j hj k (eq ▸ hk)⟩


theorem relabel_ok {n m} (π : Fin n → Fin m) (C : Circuit) (ok : IsAO2 n C) :
    IsAO2 m (relabel n m π C) := by
  apply (good_iff ..).mp
  intro j hj
  have hj' : j<C.gates.length := by simpa [relabel] using hj
  obtain ⟨ho,hl,hi⟩ := (good_iff n C).mpr ok j hj'
  simp only [relabel,List.getElem_map,relGate,List.length_map]
  refine ⟨ho,hl,?_⟩
  intro x hx
  obtain ⟨i,hh,rfl⟩ := List.mem_map.mp hx
  have h := hi i hh
  unfold wmap
  split
  next hj => have := (π ⟨i,hj⟩).isLt; omega
  next => omega
theorem relabel_mono {n m} (π : Fin n → Fin m) (C : Circuit) (ok : Monotone2 C) :
    Monotone2 (relabel n m π C) := by
  intro g hg
  obtain ⟨g0,hg0,rfl⟩ := List.mem_map.mp hg
  exact ⟨(ok g0 hg0).1,by simpa [relGate] using (ok g0 hg0).2⟩
theorem eval_rel {n m} (π : Fin n → Fin m) (C : Circuit) (x : Fin m → Bool) :
    circuitFun m (relabel n m π C) x = circuitFun n C (x ∘ π) :=
  (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
@[simp] theorem rel_size {n m} (π : Fin n → Fin m) (C : Circuit) :
    (relabel n m π C).size = C.size := by simp [relabel,Circuit.size]
abbrev Graph (n m : ℕ) := Finset (Fin n × Fin m)
abbrev inc {n m} (u : Fin (n+m)) (e : Fin n × Fin m) :=
  Fin.castAdd m e.1 = u ∨ Fin.natAdd n e.2 = u
def flags {n m} (E : Graph n m) (x : Fin (n+m) → Bool) :=
  decide (∃ e ∈ E, x (Fin.castAdd m e.1) = true ∧ x (Fin.natAdd n e.2) = true)
abbrev lin {n m} (E : Graph n m) := ∀ (a b : Fin n) (i j : Fin m), a≠b → i≠j →
  ¬ ((a,i)∈E ∧ (a,j)∈E ∧ (b,i)∈E ∧ (b,j)∈E)
abbrev star {n m} (E : Graph n m) (u : Fin (n+m)) := E.filter (inc u)
abbrev off {n m} (E : Graph n m) (u : Fin (n+m)) := E.filter (fun e => ¬inc u e)
abbrev leaf {n m} (E : Graph n m) := ∃ u, (star E u).card=1
abbrev high {n m} (E : Graph n m) := ∀ u v, u≠v → (star E u).card=1 →
  (∃ e∈E, inc u e ∧ inc v e) → 3≤(star E v).card
abbrev remnant {n m} (E : Graph n m) := ∀ u, (off E u).Nonempty
abbrev paid {n m} (E : Graph n m) (C : Circuit) := ∃ u, (star E u).Nonempty ∧
  ∃ D : Circuit, Monotone2 D ∧ circuitFun (n+m) D = flags (off E u) ∧
    D.size + (star E u).card + 1 ≤ C.size
def bump {n m} (e : Fin n × Fin m) : Fin (n+1) × Fin m := (e.1.succ,e.2)
def pad {n m} (E : Graph n m) : Graph (n+1) m := E.image bump
theorem bump_inj {n m} : Function.Injective (bump (n:=n) (m:=m)) := by
  intro a b h
  exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst h)) (congrArg (fun z : Fin (n+1) × Fin m => z.2) h)
theorem pad_card {n m} (E : Graph n m) : (pad E).card=E.card :=
  Finset.card_image_of_injective _ bump_inj
def put {n m : Nat} (u : Fin (n+m)) : Fin ((n+1)+m) := ⟨u.val+1,by omega⟩
theorem put_inj {n m} : Function.Injective (put (n:=n) (m:=m)) := by
  intro a b h; apply Fin.ext; have eq := congrArg Fin.val h
  change a.val+1=b.val+1 at eq; omega
@[simp] theorem put_left {n m} (a : Fin n) : put (Fin.castAdd m a) = Fin.castAdd m a.succ := by
  apply Fin.ext; rfl
@[simp] theorem put_right {n m} (i : Fin m) : put (Fin.natAdd n i) = Fin.natAdd (n+1) i := by
  apply Fin.ext; change (n+i.val)+1=n+1+i.val; omega
theorem touch {n m} (u : Fin (n+m)) (e : Fin n × Fin m) : inc (put u) (bump e) ↔ inc u e := by
  change (Fin.castAdd m e.1.succ = put u ∨ Fin.natAdd (n+1) e.2 = put u) ↔ _
  rw [← put_left,← put_right]
  exact or_congr put_inj.eq_iff put_inj.eq_iff
theorem find_old {n m} {w : Fin ((n+1)+m)} {e : Fin n × Fin m} (ht : inc w (bump e)) :
    ∃ u : Fin (n+m), put u=w := by
  rcases ht with h|h
  · exact ⟨Fin.castAdd m e.1,(put_left _).trans h⟩
  · exact ⟨Fin.natAdd n e.2,(put_right _).trans h⟩
theorem star_eq {n m} (E : Graph n m) (u : Fin (n+m)) : star (pad E) (put u) = pad (star E u) := by
  ext e
  constructor
  · intro h
    obtain ⟨he,ht⟩ := mem_filter.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact mem_image_of_mem _ (mem_filter.mpr ⟨ha,(touch u a).mp ht⟩)
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp ha).1,(touch u a).mpr (mem_filter.mp ha).2⟩
theorem off_eq {n m} (E : Graph n m) (u : Fin (n+m)) : off (pad E) (put u) = pad (off E u) := by
  ext e
  constructor
  · intro h
    obtain ⟨he,ht⟩ := mem_filter.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact mem_image_of_mem _ (mem_filter.mpr ⟨ha,fun no => ht ((touch u a).mpr no)⟩)
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp ha).1,fun no => (mem_filter.mp ha).2 ((touch u a).mp no)⟩
theorem votes {n m} (E : Graph n m) (x : Fin ((n+1)+m) → Bool) :
    flags (pad E) x=flags E (x ∘ put) := by
  apply Bool.eq_iff_iff.mpr
  simp only [flags,decide_eq_true_eq]
  constructor
  · rintro ⟨_,he,hl,hr⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact ⟨a,ha,by simpa [Function.comp_def,bump] using hl,by simpa [Function.comp_def,bump] using hr⟩
  · rintro ⟨a,ha,hl,hr⟩
    exact ⟨bump a,mem_image_of_mem _ ha,by simpa [Function.comp_def,bump] using hl,by simpa [Function.comp_def,bump] using hr⟩
lemma pad_mem {n m} (E : Graph n m) (a : Fin n) (i : Fin m) : (a.succ,i)∈pad E ↔ (a,i)∈E := by
  constructor
  · intro h; obtain ⟨e,he,eq⟩ := mem_image.mp h
    have z : e=(a,i) := bump_inj eq
    simpa [z] using he
  · exact fun h => mem_image_of_mem (bump (n:=n) (m:=m)) h
lemma row0 {n m} (E : Graph n m) (i : Fin m) : (0,i)∉pad E := by
  intro h; obtain ⟨e,_,eq⟩ := mem_image.mp h
  exact Fin.succ_ne_zero _ (congrArg Prod.fst eq)
theorem pad_linear {n m} (E : Graph n m) (h : lin E) : lin (pad E) := by
  intro a b i j ab ij all
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    first | exact row0 E _ all.1 | exact row0 E _ all.2.2.1 |
      exact h _ _ _ _ (fun eq => ab (congrArg _ eq)) ij
        ⟨(pad_mem ..).mp all.1,(pad_mem ..).mp all.2.1,(pad_mem ..).mp all.2.2.1,(pad_mem ..).mp all.2.2.2⟩
theorem pad_leaf {n m} (E : Graph n m) (h : leaf E) : leaf (pad E) := by
  obtain ⟨u,h⟩ := h
  exact ⟨put u,by rw [star_eq,pad_card,h]⟩
theorem pad_high {n m} (E : Graph n m) (h : high E) : high (pad E) := by
  intro w v wv one hh
  obtain ⟨_,he,hw,hv⟩ := hh
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  obtain ⟨u,rfl⟩ := find_old hw
  obtain ⟨z,rfl⟩ := find_old hv
  rw [star_eq,pad_card] at one ⊢
  exact h u z (fun eq => wv (congrArg put eq)) one ⟨a,ha,(touch u a).mp hw,(touch z a).mp hv⟩
theorem pad_rem {n m} (E : Graph n m) (ne : E.Nonempty) (h : remnant E) : remnant (pad E) := by
  intro w
  by_cases old : ∃ u : Fin (n+m), put u=w
  · obtain ⟨u,rfl⟩ := old; rw [off_eq]
    obtain ⟨a,ha⟩ := h u
    exact ⟨bump a,mem_image_of_mem _ ha⟩
  · obtain ⟨a,ha⟩ := ne
    exact ⟨bump a,mem_filter.mpr ⟨mem_image_of_mem _ ha,fun t => old (find_old t)⟩⟩
noncomputable def back {n m} (p : Fin (n+m)) (w : Fin ((n+1)+m)) : Fin (n+m) :=
  if h : ∃ u : Fin (n+m), put u=w then Classical.choose h else p
lemma back_put {n m} (p u : Fin (n+m)) : back p (put u) = u := by
  classical
  unfold back
  rw [dif_pos (show ∃ z : Fin (n+m), put z=put u from ⟨u,rfl⟩)]
  apply put_inj
  exact Classical.choose_spec (show ∃ z : Fin (n+m), put (n:=n) (m:=m) z=put u from ⟨u,rfl⟩)
theorem lower_back {n m} (E : Graph n m) (C : Circuit) (h : paid (pad E) (relabel (n+m) ((n+1)+m) (put (n:=n) (m:=m)) C)) :
    paid E C := by
  classical
  obtain ⟨w,⟨_,he⟩,D,dm,ds,dp⟩ := h
  obtain ⟨he,hw⟩ := mem_filter.mp he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  obtain ⟨u,rfl⟩ := find_old hw
  rw [off_eq] at ds
  rw [star_eq,pad_card,rel_size] at dp
  refine ⟨u,⟨a,mem_filter.mpr ⟨ha,(touch u a).mp hw⟩⟩,relabel _ _ (back (n:=n) (m:=m) u) D,
    relabel_mono _ _ dm,?_,by simpa only [rel_size] using dp⟩
  funext x
  rw [eval_rel,ds,votes]
  have eq : (x ∘ back (n:=n) (m:=m) u) ∘ (put (n:=n) (m:=m)) = x := by
    funext j; simp only [Function.comp_apply,back_put]
  rw [eq]
abbrev Step (n m : ℕ) := ∀ (E : Graph n m) (C : Circuit), lin E → IsAO2 (n+m) C →
    circuitFun (n+m) C = flags E → leaf E → high E → remnant E → paid E C
theorem descend {n m} (h : Step (n+1) m) : Step n m := by
  intro E C linE ao hC hl hh hm
  have ne : E.Nonempty := by
    obtain ⟨u,hu⟩ := hl
    have nonempty : (star E u).Nonempty := card_pos.mp (by omega)
    obtain ⟨e,he⟩ := nonempty
    exact ⟨e,(mem_filter.mp he).1⟩
  have spec : circuitFun ((n+1)+m) (relabel (n+m) ((n+1)+m) (put (n:=n) (m:=m)) C) = flags (pad E) := by
    funext x
    rw [eval_rel,hC,votes]
  exact lower_back E C (h _ _ (pad_linear E linE) (relabel_ok _ _ ao) spec (pad_leaf E hl)
    (pad_high E hh) (pad_rem E ne hm))

abbrev PostedEven : Prop := ∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (x4 : PEqualNP.CircuitLowerBounds.Circuit),   let x5 : Fin (x1 + x2) → Fin x1 × Fin x2 → Prop := fun (x5 : Fin (x1 + x2)) (x6 : Fin x1 × Fin x2) => Fin.castAdd x2 x6.1 = x5 ∨ Fin.natAdd x1 x6.2 = x5;   have x6 : Finset (Fin x1 × Fin x2) → (Fin (x1 + x2) → Bool) → Bool := fun (x6 : Finset (Fin x1 × Fin x2)) (x7 : Fin (x1 + x2) → Bool) => Decidable.decide (∃ x8 ∈ x6, x7 (Fin.castAdd x2 x8.1) = Bool.true ∧ x7 (Fin.natAdd x1 x8.2) = Bool.true);   (∀ (x7 x8 : Fin x1) (x9 x10 : Fin x2), x7 ≠ x8 → x9 ≠ x10 → ¬((x7, x9) ∈ x3 ∧ (x7, x10) ∈ x3 ∧ (x8, x9) ∈ x3 ∧ (x8, x10) ∈ x3)) → PEqualNP.TopForm.IsAO2 (x1 + x2) x4 → PEqualNP.MetaComplexity.circuitFun (x1 + x2) x4 = x6 x3 → (∃ (x10 : Fin (x1 + x2)), (Finset.filter (x5 x10) x3).card = (1 : ℕ)) → (∀ (x11 x12 : Fin (x1 + x2)), x11 ≠ x12 → (Finset.filter (x5 x11) x3).card = (1 : ℕ) → (∃ x15 ∈ x3, x5 x11 x15 ∧ x5 x12 x15) → (3 : ℕ) ≤ (Finset.filter (x5 x12) x3).card) → (∀ (x12 : Fin (x1 + x2)), {x13 ∈ x3 | ¬x5 x12 x13}.Nonempty) → x1 % (2 : ℕ) = (0 : ℕ) → ∃ (x14 : Fin (x1 + x2)), (Finset.filter (x5 x14) x3).Nonempty ∧ ∃ (x15 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x15 ∧ PEqualNP.MetaComplexity.circuitFun (x1 + x2) x15 = x6 ({x16 ∈ x3 | ¬x5 x14 x16}) ∧ x15.size + (Finset.filter (x5 x14) x3).card + (1 : ℕ) ≤ x4.size
theorem equivalent_unrestricted : PostedEven ↔ ∀ n m, Step n m := by
  constructor
  · intro H n m
    have even (a : ℕ) (h : a%2=0) : Step a m := by
      intro E C line ao ev leafE highE remain
      exact H a m E C line ao ev leafE highE remain h
    by_cases b : n%2=0
    · exact even n b
    · exact descend (even (n+1) (by omega))
  · intro H n m E C
    dsimp only
    intro h1 h2 h3 h4 h5 h6 _
    exact H n m E C h1 h2 h3 h4 h5 h6
end PEqualNP.Outside.L_meta_17679
