import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18974.Corner
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    change wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) = _
    rw [ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem wiresFrom_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresFrom (gs ++ [g]) x = wiresFrom gs x ++
      [g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false)] := by
  rw [wiresFrom_append]; rfl

def run : List Gate → ℕ → (ℕ → Bool) → ℕ → Bool
  | [], _, x => x
  | g :: gs, t, x => run gs (t + 1) (Function.update x t (g.op.eval (g.inputs.map x)))

theorem run_eq (gs : List Gate) : ∀ w : List Bool, ∀ i,
    (wiresFrom gs w).getD i false = run gs w.length (fun j => w.getD j false) i := by
  induction gs with
  | nil => intro w i; rfl
  | cons g gs ih =>
    intro w i
    change (wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).getD i false = _
    rw [ih, List.length_append, List.length_singleton, run]
    congr 2; funext j
    rw [getD_snoc, Function.update_apply]

theorem oneEach_len {n m : ℕ} (u : Fin n) (v : Fin m) : (oneEach u v).length = n + m := by
  simp [oneEach]

theorem oneEach_getD {n m : ℕ} (u : Fin n) (v : Fin m) (i : ℕ) :
    (oneEach u v).getD i false = decide (i = u.val ∨ i = n + v.val) := by
  have hu := u.isLt; have hv := v.isLt
  unfold oneEach
  by_cases h1 : i < n
  · rw [List.getD_append _ _ _ _ (by simp [h1])]
    simp [List.getD_eq_getElem?_getD, h1, Fin.ext_iff]
    omega
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_ofFn]
    by_cases h2 : i < n + m
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, show i - n < m by omega,
        ↓reduceDIte, Option.getD_some, Fin.ext_iff, decide_eq_decide]
      omega
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      simp only [false_eq_decide_iff]; omega

def GateAon (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def GateMono (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

def effective (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

theorem gate_effective (g : Gate) (x : ℕ → Bool) :
    g.op.eval (g.inputs.map x) = g.op.eval ((effective g).map x) := by
  rcases g with ⟨op, is⟩
  cases op <;> cases is <;> rfl

def Dep (F : (ℕ → Bool) → Bool) (N : Finset ℕ) : Prop :=
  ∀ x y : ℕ → Bool, (∀ i ∈ N, x i = y i) → F x = F y

/-! ### Part 2: Read-once formulas & backward circuit analysis -/

inductive Form where
  | var : ℕ → Form
  | not : Form → Form
  | and : Form → Form → Form
  | or  : Form → Form → Form

def Form.eval (x : ℕ → Bool) : Form → Bool
  | .var w   => x w
  | .not f   => !(f.eval x)
  | .and l r => l.eval x && r.eval x
  | .or  l r => l.eval x || r.eval x

def Form.vars : Form → Finset ℕ
  | .var w   => {w}
  | .not f   => f.vars
  | .and l r => l.vars ∪ r.vars
  | .or  l r => l.vars ∪ r.vars

def Form.nots : Form → ℕ
  | .var _   => 0
  | .not f   => f.nots + 1
  | .and l r => l.nots + r.nots
  | .or  l r => l.nots + r.nots

def Form.bins : Form → ℕ
  | .var _   => 0
  | .not f   => f.bins
  | .and l r => l.bins + r.bins + 1
  | .or  l r => l.bins + r.bins + 1

def Form.ReadOnce : Form → Prop
  | .var _   => True
  | .not f   => f.ReadOnce
  | .and l r => l.ReadOnce ∧ r.ReadOnce ∧ Disjoint l.vars r.vars
  | .or  l r => l.ReadOnce ∧ r.ReadOnce ∧ Disjoint l.vars r.vars

theorem Form.vars_card_of_readOnce : ∀ {f : Form}, f.ReadOnce → f.vars.card = f.bins + 1 := by
  intro f
  induction f with
  | var _ => intro _; simp [Form.vars, Form.bins]
  | not f ih => intro h; exact ih h
  | and l r ihl ihr =>
      rintro ⟨hl, hr, hd⟩
      simp only [Form.vars, Form.bins, Finset.card_union_of_disjoint hd]
      have h1 := ihl hl; have h2 := ihr hr; omega
  | or l r ihl ihr =>
      rintro ⟨hl, hr, hd⟩
      simp only [Form.vars, Form.bins, Finset.card_union_of_disjoint hd]
      have h1 := ihl hl; have h2 := ihr hr; omega

theorem Form.eval_congr (f : Form) : ∀ (x y : ℕ → Bool),
    (∀ i ∈ f.vars, x i = y i) → f.eval x = f.eval y := by
  induction f with
  | var w => intro x y h; exact h w (by simp [Form.vars])
  | not f ih => intro x y h; simp [Form.eval, ih x y h]
  | and l r ihl ihr =>
      intro x y h; simp only [Form.eval]
      rw [ihl x y (fun i hi => h i (Finset.mem_union_left _ hi)),
          ihr x y (fun i hi => h i (Finset.mem_union_right _ hi))]
  | or l r ihl ihr =>
      intro x y h; simp only [Form.eval]
      rw [ihl x y (fun i hi => h i (Finset.mem_union_left _ hi)),
          ihr x y (fun i hi => h i (Finset.mem_union_right _ hi))]

def Form.subst (f : Form) (t : ℕ) (sub : Form) : Form :=
  match f with
  | .var w   => if w = t then sub else .var w
  | .not f'  => .not (f'.subst t sub)
  | .and l r => .and (l.subst t sub) (r.subst t sub)
  | .or  l r => .or  (l.subst t sub) (r.subst t sub)

theorem Form.eval_subst (t : ℕ) (sub : Form) (f : Form) (x : ℕ → Bool) :
    (f.subst t sub).eval x = f.eval (Function.update x t (sub.eval x)) := by
  induction f with
  | var w => by_cases h : w = t <;> simp [Form.subst, Form.eval, Function.update, h]
  | not f ih => simp [Form.subst, Form.eval, ih]
  | and l r ihl ihr => simp [Form.subst, Form.eval, ihl, ihr]
  | or l r ihl ihr => simp [Form.subst, Form.eval, ihl, ihr]

theorem Form.subst_id_of_notMem (t : ℕ) (sub : Form) {f : Form} (h : t ∉ f.vars) : f.subst t sub = f := by
  induction f with
  | var w =>
      have : w ≠ t := fun e => h (by simp [Form.vars, e])
      simp [Form.subst, this]
  | not f ih => simp [Form.subst, ih h]
  | and l r ihl ihr =>
      simp only [Form.vars, Finset.mem_union, not_or] at h
      simp [Form.subst, ihl h.1, ihr h.2]
  | or l r ihl ihr =>
      simp only [Form.vars, Finset.mem_union, not_or] at h
      simp [Form.subst, ihl h.1, ihr h.2]

theorem Form.subst_props (t : ℕ) (sub : Form) (hsub : sub.ReadOnce) :
    ∀ {f : Form}, f.ReadOnce → t ∈ f.vars → Disjoint (f.vars.erase t) sub.vars →
      (f.subst t sub).ReadOnce ∧
      (f.subst t sub).vars = f.vars.erase t ∪ sub.vars ∧
      (f.subst t sub).nots = f.nots + sub.nots := by
  intro f
  induction f with
  | var w =>
    intro _ ht _
    have hwt : w = t := by simp [Form.vars] at ht; exact ht.symm
    subst hwt
    simp [Form.subst, Form.vars, Form.nots, hsub]
  | not f ih =>
    intro hro ht hdis
    obtain ⟨r1, r2, r3⟩ := ih hro ht hdis
    exact ⟨r1, r2, by simp [Form.subst, Form.nots, r3]; omega⟩
  | and l r ihl ihr =>
    intro ⟨hl, hr, hlr⟩ ht hdis
    simp only [Form.vars, Finset.mem_union] at ht
    rcases ht with htl | htr
    · have htr_not : t ∉ r.vars := fun h => Finset.disjoint_left.1 hlr htl h
      have hsubr : r.subst t sub = r := Form.subst_id_of_notMem t sub htr_not
      have hdis_l : Disjoint (l.vars.erase t) sub.vars :=
        hdis.mono_left (Finset.erase_subset_erase t Finset.subset_union_left)
      have hdis_rs : Disjoint r.vars sub.vars := by
        refine hdis.mono_left (fun x hx => Finset.mem_erase.2 ⟨fun (e : x = t) => htr_not (e ▸ hx), Finset.mem_union_right _ hx⟩)
      obtain ⟨ro1, v1, n1⟩ := ihl hl htl hdis_l
      refine ⟨⟨ro1, by rw [hsubr]; exact hr, ?_⟩, ?_, ?_⟩
      · rw [v1, hsubr]
        exact Finset.disjoint_union_left.2 ⟨hlr.mono_left (Finset.erase_subset _ _), hdis_rs.symm⟩
      · simp only [Form.subst, Form.vars, v1, hsubr]
        ext x; simp only [Finset.mem_union, Finset.mem_erase]
        by_cases hxt : x = t
        · subst hxt; simp [htr_not]
        · tauto
      · simp [Form.subst, Form.nots, hsubr, n1]; omega
    · have htl_not : t ∉ l.vars := fun h => Finset.disjoint_left.1 hlr h htr
      have hsubl : l.subst t sub = l := Form.subst_id_of_notMem t sub htl_not
      have hdis_r : Disjoint (r.vars.erase t) sub.vars :=
        hdis.mono_left (Finset.erase_subset_erase t Finset.subset_union_right)
      have hdis_ls : Disjoint l.vars sub.vars := by
        refine hdis.mono_left (fun x hx => Finset.mem_erase.2 ⟨fun (e : x = t) => htl_not (e ▸ hx), Finset.mem_union_left _ hx⟩)
      obtain ⟨ro2, v2, n2⟩ := ihr hr htr hdis_r
      refine ⟨⟨by rw [hsubl]; exact hl, ro2, ?_⟩, ?_, ?_⟩
      · rw [v2, hsubl]
        exact Finset.disjoint_union_right.2 ⟨hlr.mono_right (Finset.erase_subset _ _), hdis_ls⟩
      · simp only [Form.subst, Form.vars, v2, hsubl]
        ext x; simp only [Finset.mem_union, Finset.mem_erase]
        by_cases hxt : x = t
        · subst hxt; simp [htl_not]
        · tauto
      · simp [Form.subst, Form.nots, hsubl, n2]; omega
  | or l r ihl ihr =>
    intro ⟨hl, hr, hlr⟩ ht hdis
    simp only [Form.vars, Finset.mem_union] at ht
    rcases ht with htl | htr
    · have htr_not : t ∉ r.vars := fun h => Finset.disjoint_left.1 hlr htl h
      have hsubr : r.subst t sub = r := Form.subst_id_of_notMem t sub htr_not
      have hdis_l : Disjoint (l.vars.erase t) sub.vars :=
        hdis.mono_left (Finset.erase_subset_erase t Finset.subset_union_left)
      have hdis_rs : Disjoint r.vars sub.vars := by
        refine hdis.mono_left (fun x hx => Finset.mem_erase.2 ⟨fun (e : x = t) => htr_not (e ▸ hx), Finset.mem_union_right _ hx⟩)
      obtain ⟨ro1, v1, n1⟩ := ihl hl htl hdis_l
      refine ⟨⟨ro1, by rw [hsubr]; exact hr, ?_⟩, ?_, ?_⟩
      · rw [v1, hsubr]
        exact Finset.disjoint_union_left.2 ⟨hlr.mono_left (Finset.erase_subset _ _), hdis_rs.symm⟩
      · simp only [Form.subst, Form.vars, v1, hsubr]
        ext x; simp only [Finset.mem_union, Finset.mem_erase]
        by_cases hxt : x = t
        · subst hxt; simp [htr_not]
        · tauto
      · simp [Form.subst, Form.nots, hsubr, n1]; omega
    · have htl_not : t ∉ l.vars := fun h => Finset.disjoint_left.1 hlr h htr
      have hsubl : l.subst t sub = l := Form.subst_id_of_notMem t sub htl_not
      have hdis_r : Disjoint (r.vars.erase t) sub.vars :=
        hdis.mono_left (Finset.erase_subset_erase t Finset.subset_union_right)
      have hdis_ls : Disjoint l.vars sub.vars := by
        refine hdis.mono_left (fun x hx => Finset.mem_erase.2 ⟨fun (e : x = t) => htl_not (e ▸ hx), Finset.mem_union_left _ hx⟩)
      obtain ⟨ro2, v2, n2⟩ := ihr hr htr hdis_r
      refine ⟨⟨by rw [hsubl]; exact hl, ro2, ?_⟩, ?_, ?_⟩
      · rw [v2, hsubl]
        exact Finset.disjoint_union_right.2 ⟨hlr.mono_right (Finset.erase_subset _ _), hdis_ls⟩
      · simp only [Form.subst, Form.vars, v2, hsubl]
        ext x; simp only [Finset.mem_union, Finset.mem_erase]
        by_cases hxt : x = t
        · subst hxt; simp [htl_not]
        · tauto
      · simp [Form.subst, Form.nots, hsubl, n2]; omega

/-- Monotone backward analysis: `N.card ≤ 1 + gs.length`, and equality yields a read-once plain `Form`. -/
theorem back_mono (o : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, GateMono g) :
    ∀ t, ∃ N : Finset ℕ, N.card ≤ 1 + gs.length ∧ Dep (fun x => run gs t x o) N ∧
      (N.card = 1 + gs.length → ∃ f : Form, f.ReadOnce ∧ f.nots = 0 ∧ f.vars = N ∧
        ∀ x, run gs t x o = f.eval x) := by
  induction gs with
  | nil =>
    intro t
    exact ⟨{o}, by simp, fun x y h => h o (by simp),
      fun _ => ⟨.var o, trivial, rfl, rfl, fun _ => rfl⟩⟩
  | cons g gs ih =>
    intro t
    have hg0 := hg g (by simp)
    obtain ⟨N, hc, hd, hf⟩ := ih (fun g' h => hg g' (List.mem_cons_of_mem _ h)) (t + 1)
    by_cases ht : t ∈ N
    · refine ⟨N.erase t ∪ g.inputs.toFinset, ?_, ?_, ?_⟩
      · have h1 := Finset.card_union_le (N.erase t) g.inputs.toFinset
        have h2 := Finset.card_erase_of_mem ht
        have h3 := List.toFinset_card_le g.inputs
        have h4 : 0 < N.card := Finset.card_pos.2 ⟨_, ht⟩
        have h5 := hg0.2
        rw [List.length_cons]; omega
      · intro x y h
        refine hd _ _ fun i hi => ?_
        by_cases hit : i = t
        · subst hit; simp only [Function.update_self]
          congr 1; apply List.map_congr_left
          intro a ha; exact h a (Finset.mem_union_right _ (List.mem_toFinset.2 ha))
        · simp only [Function.update_of_ne hit]
          exact h i (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hit, hi⟩))
      · intro heq
        rw [List.length_cons] at heq
        have h1 := Finset.card_union_add_card_inter (N.erase t) g.inputs.toFinset
        have h2 := Finset.card_erase_of_mem ht
        have h3 := List.toFinset_card_le g.inputs
        have h4 : 0 < N.card := Finset.card_pos.2 ⟨_, ht⟩
        have h5 := hg0.2
        have hN : N.card = 1 + gs.length := by omega
        have hI : (N.erase t ∩ g.inputs.toFinset).card = 0 := by omega
        have hT : g.inputs.toFinset.card = 2 := by omega
        have hL : g.inputs.length = 2 := by omega
        obtain ⟨p, q, hpq⟩ := List.length_eq_two.1 hL
        rw [hpq] at hT hI
        have hne : p ≠ q := by rintro rfl; simp at hT
        have hdis : Disjoint (N.erase t) ({p, q} : Finset ℕ) := by
          rw [Finset.disjoint_iff_inter_eq_empty]
          simpa using Finset.card_eq_zero.1 hI
        obtain ⟨f, fro, fn0, fvs, fev⟩ := hf hN
        have hop := hg0.1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
        rcases hop with hop | hop
        · let sub : Form := .and (.var p) (.var q)
          have hsub_ro : sub.ReadOnce := ⟨trivial, trivial, Finset.disjoint_singleton.2 hne⟩
          have hsub_v : sub.vars = ({p, q} : Finset ℕ) := by ext; simp [sub, Form.vars]
          obtain ⟨ro', v', n'⟩ := Form.subst_props t sub hsub_ro fro (fvs ▸ ht) (by rw [fvs, hsub_v]; exact hdis)
          refine ⟨f.subst t sub, ro', by simp [n', fn0, sub, Form.nots], ?_, fun x => ?_⟩
          · rw [v', fvs, hsub_v, hpq]; ext; simp
          · rw [Form.eval_subst, ← fev]; simp [run, hop, hpq, GateOp.eval, sub, Form.eval]
        · let sub : Form := .or (.var p) (.var q)
          have hsub_ro : sub.ReadOnce := ⟨trivial, trivial, Finset.disjoint_singleton.2 hne⟩
          have hsub_v : sub.vars = ({p, q} : Finset ℕ) := by ext; simp [sub, Form.vars]
          obtain ⟨ro', v', n'⟩ := Form.subst_props t sub hsub_ro fro (fvs ▸ ht) (by rw [fvs, hsub_v]; exact hdis)
          refine ⟨f.subst t sub, ro', by simp [n', fn0, sub, Form.nots], ?_, fun x => ?_⟩
          · rw [v', fvs, hsub_v, hpq]; ext; simp
          · rw [Form.eval_subst, ← fev]; simp [run, hop, hpq, GateOp.eval, sub, Form.eval]
    · refine ⟨N, by rw [List.length_cons]; omega, ?_, fun heq => by rw [List.length_cons] at heq; omega⟩
      intro x y h
      refine hd _ _ fun i hi => ?_
      have hit : i ≠ t := fun e => ht (e ▸ hi)
      simp only [Function.update_of_ne hit]; exact h i hi

/-- Full `FanInTwo` backward analysis: either `gs` is equivalent to a plain `Monotone2` gate list
of no larger size, OR `|N| ≤ gs.length` with equality yielding a read-once 1-NOT `Form`! -/
abbrev V := Fin 4
abbrev B := BitVec 8
def raw : V → B := ![49,194,84,168]
abbrev State := Finset V × B
def bank : List State := [(∅,0),({0},0),({0},49),({1},0),({1},194),({0,1},0),({0,1},49),({0,1},194),({0,1},243),({2},0),({2},84),({0,2},0),({0,2},16),({0,2},49),({0,2},84),({0,2},117),({1,2},0),({1,2},64),({1,2},84),({1,2},194),({1,2},214),({0,1,2},0),({0,1,2},16),({0,1,2},49),({0,1,2},64),({0,1,2},80),({0,1,2},84),({0,1,2},113),({0,1,2},117),({0,1,2},194),({0,1,2},210),({0,1,2},214),({0,1,2},243),({0,1,2},247),({3},0),({3},168),({0,3},0),({0,3},32),({0,3},49),({0,3},168),({0,3},185),({1,3},0),({1,3},128),({1,3},168),({1,3},194),({1,3},234),({0,1,3},0),({0,1,3},32),({0,1,3},49),({0,1,3},128),({0,1,3},160),({0,1,3},168),({0,1,3},177),({0,1,3},185),({0,1,3},194),({0,1,3},226),({0,1,3},234),({0,1,3},243),({0,1,3},251),({2,3},0),({2,3},84),({2,3},168),({2,3},252),({0,2,3},0),({0,2,3},16),({0,2,3},32),({0,2,3},48),({0,2,3},49),({0,2,3},84),({0,2,3},116),({0,2,3},117),({0,2,3},168),({0,2,3},184),({0,2,3},185),({0,2,3},252),({0,2,3},253),({1,2,3},0),({1,2,3},64),({1,2,3},84),({1,2,3},128),({1,2,3},168),({1,2,3},192),({1,2,3},194),({1,2,3},212),({1,2,3},214),({1,2,3},232),({1,2,3},234),({1,2,3},252),({1,2,3},254),({0,1,2,3},0),({0,1,2,3},16),({0,1,2,3},32),({0,1,2,3},48),({0,1,2,3},49),({0,1,2,3},64),({0,1,2,3},80),({0,1,2,3},84),({0,1,2,3},96),({0,1,2,3},113),({0,1,2,3},116),({0,1,2,3},117),({0,1,2,3},128),({0,1,2,3},144),({0,1,2,3},160),({0,1,2,3},168),({0,1,2,3},177),({0,1,2,3},184),({0,1,2,3},185),({0,1,2,3},192),({0,1,2,3},194),({0,1,2,3},210),({0,1,2,3},212),({0,1,2,3},214),({0,1,2,3},226),({0,1,2,3},232),({0,1,2,3},234),({0,1,2,3},240),({0,1,2,3},241),({0,1,2,3},242),({0,1,2,3},243),({0,1,2,3},244),({0,1,2,3},245),({0,1,2,3},246),({0,1,2,3},247),({0,1,2,3},248),({0,1,2,3},249),({0,1,2,3},250),({0,1,2,3},251),({0,1,2,3},252),({0,1,2,3},253),({0,1,2,3},254),({0,1,2,3},255)]

set_option maxRecDepth 3000 in
theorem start : ((∅,0):State)∈bank ∧ ∀i:V,(({i},raw i):State)∈bank := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem combine : ∀ a∈bank,∀ b∈bank,Disjoint a.1 b.1 →
    (a.1∪b.1,a.2 &&& b.2)∈bank ∧ (a.1∪b.1,a.2 ||| b.2)∈bank := by decide +kernel
theorem reject : ∀ a∈bank,a.2 ≠ 112 := by decide +kernel
def support (z : V→Nat) (f : Form) := Finset.univ.filter (fun i => z i ∈ f.vars)
noncomputable def input (z : V→Nat) (w : Nat) : B :=
  if h : ∃ i, z i=w then raw (Classical.choose h) else 0
noncomputable def word (z : V→Nat) : Form → B
  | .var w => input z w
  | .not _ => 0
  | .and f g => word z f &&& word z g
  | .or f g => word z f ||| word z g
theorem parts (z : V→Nat) (f g : Form) (hd : Disjoint f.vars g.vars) :
    Disjoint (support z f) (support z g) := by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  exact (Finset.disjoint_left.mp hd) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
theorem merge (z : V→Nat) (f g : Form) :
    support z (.and f g) = support z f ∪ support z g := by ext i;simp [support,Form.vars]
theorem reads (z : V→Nat) (hz : Function.Injective z) (f : Form) (ro : f.ReadOnce) (hn : f.nots=0) :
    (support z f,word z f)∈bank := by
  classical
  induction f with
  | var w =>
    by_cases h : ∃i,z i=w
    · let j := Classical.choose h
      have key : z j=w := Classical.choose_spec h
      have hs : support z (.var w)={j} := by
        ext i
        simp only [support,Form.vars,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        rw [←key]
        exact hz.eq_iff
      rw [hs]; exact (show (({j},input z w):State)∈bank from by simp only [input,dif_pos h];exact start.2 j)
    · have hs : support z (.var w)=∅ := by
        ext i
        simp only [support,Form.vars,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,Finset.notMem_empty,iff_false]
        exact fun e=>h ⟨_,e⟩
      rw [hs]; change ((∅,input z w):State)∈bank; rw [input,dif_neg h]; exact start.1
  | not f ih => simp [Form.nots] at hn
  | and f g ih jh =>
    obtain ⟨hf,hg,hd⟩ := ro
    change f.nots+g.nots=0 at hn
    rw [merge]; exact (combine _ (ih hf (by omega)) _ (jh hg (by omega)) (parts z f g hd)).1
  | or f g ih jh =>
    obtain ⟨hf,hg,hd⟩ := ro
    change f.nots+g.nots=0 at hn
    change (support z (.and f g), word z f ||| word z g)∈bank
    rw [merge]
    exact (combine _ (ih hf (by omega)) _ (jh hg (by omega)) (parts z f g hd)).2
theorem noCorner (z : V→Nat) (hz : Function.Injective z) (f : Form) (ro : f.ReadOnce) (hn : f.nots=0) :
    word z f ≠112 := reject _ (reads z hz f ro hn)
theorem word_get (z : V→Nat) (f : Form) (hn : f.nots=0) (t : Nat) :
    (word z f).getLsbD t = f.eval (fun w=>(input z w).getLsbD t) := by
  induction f with
  | var w => rfl
  | not f ih => simp [Form.nots] at hn
  | and f g ih jh =>
    change f.nots+g.nots=0 at hn
    simp [word,Form.eval,ih (by omega),jh (by omega)]
  | or f g ih jh =>
    change f.nots+g.nots=0 at hn
    simp [word,Form.eval,ih (by omega),jh (by omega)]

end PEqualNP.Outside.L_meta_18974.Corner
namespace PEqualNP.Outside.L_meta_18974
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev V := Fin 13
abbrev A := Finset V
def seeds : List Nat := [67117057,67239937,67100672,25018369,7962627,24444933,7405575,6815755,23330829,5799955,22282261,21757977,19988517,19415081,6619269,2179233]
def units : List V := [1,3,9]
def I (p l:V) : Prop := ∃ d∈([0,1,3,9]:List V), p=l+d
instance (p l:V) : Decidable (I p l) := by unfold I;infer_instance
def inputs (P L:A) : Fin 26 → Bool := Fin.append (fun i=>decide (i∈P)) (fun j=>decide (j∈L))
def sample (r:Nat) (a b:V) (q:Bool):Fin 26→Bool :=
  let P := fun i : V => r.testBit (a*i+b).val
  let L := fun i : V => r.testBit ((a*i+b).val+13)
  if q=true then Fin.append (fun i => L (-i)) (fun i => P (-i)) else Fin.append P L
def tested (C:Circuit) := ∀ r∈seeds, ∀ a∈units, ∀ (b:V) (q:Bool), circuitFun 26 C (sample r a b q)=r.testBit 26
def actual (v:Fin 26→Bool) := decide (∃ p l:V,I p l ∧ v (Fin.castAdd 13 p)=true ∧ v (Fin.natAdd 13 l)=true)
def complete (C:Circuit) := ∀ v, circuitFun 26 C v = actual v
def avoid (P:A) := Finset.univ.filter (fun l => ∀ p∈P, ¬ I p l)
def avoidR (L:A) := Finset.univ.filter (fun p => ∀ l∈L, ¬ I p l)
def boundary (C:Circuit) :=
 (∀ p l:V, I p l → circuitFun 26 C (inputs {p} {l})=true) ∧
 (∀ P:A, P.card≤3 → circuitFun 26 C (inputs P (avoid P))=false) ∧
 (∀ L:A, L.card≤3 → circuitFun 26 C (inputs (avoidR L) L)=false)
def eleven : List Gate := [⟨.or,[2,3]⟩, ⟨.or,[26,5]⟩, ⟨.or,[27,11]⟩, ⟨.and,[15,28]⟩, ⟨.or,[3,4]⟩, ⟨.or,[30,6]⟩, ⟨.or,[31,12]⟩, ⟨.and,[16,32]⟩, ⟨.or,[4,5]⟩, ⟨.or,[34,7]⟩, ⟨.or,[35,0]⟩, ⟨.and,[17,36]⟩, ⟨.or,[5,6]⟩, ⟨.or,[38,8]⟩, ⟨.or,[39,1]⟩, ⟨.and,[18,40]⟩, ⟨.or,[6,7]⟩, ⟨.or,[42,9]⟩, ⟨.or,[43,2]⟩, ⟨.and,[19,44]⟩, ⟨.or,[7,8]⟩, ⟨.or,[46,10]⟩, ⟨.or,[47,3]⟩, ⟨.and,[20,48]⟩, ⟨.or,[8,9]⟩, ⟨.or,[50,11]⟩, ⟨.or,[51,4]⟩, ⟨.and,[21,52]⟩, ⟨.or,[9,10]⟩, ⟨.or,[54,12]⟩, ⟨.or,[55,5]⟩, ⟨.and,[22,56]⟩, ⟨.or,[10,11]⟩, ⟨.or,[58,0]⟩, ⟨.or,[59,6]⟩, ⟨.and,[23,60]⟩, ⟨.or,[11,12]⟩, ⟨.or,[62,1]⟩, ⟨.or,[63,7]⟩, ⟨.and,[24,64]⟩, ⟨.or,[12,0]⟩, ⟨.or,[66,2]⟩, ⟨.or,[67,8]⟩, ⟨.and,[25,68]⟩, ⟨.or,[29,33]⟩, ⟨.or,[70,37]⟩, ⟨.or,[71,41]⟩, ⟨.or,[72,45]⟩, ⟨.or,[73,49]⟩, ⟨.or,[74,53]⟩, ⟨.or,[75,57]⟩, ⟨.or,[76,61]⟩, ⟨.or,[77,65]⟩, ⟨.or,[78,69]⟩]
def mandatory : Finset Nat := {0,1,2,3,4,9,10,13,14}
def palette:=insert 79 mandatory
def key (i:Fin 9):Nat := [0,1,2,3,4,9,10,13,14].getD i.val 0
def index (i:Fin 12) (b:Bool) : Fin 32 := ⟨(if b then 12 else 0)+i.val,by split <;>have:=i.isLt <;>omega⟩
def ci (i:Fin 8):Fin 32 := ⟨24+i.val,by have:=i.isLt;omega⟩
def rawMask (i:Fin 32):Nat := [0x3df4,0x3df4,0x5be9,0x3df4,0x5be9,0x3df4,0x5be9,0x1,0x2,0x0,0x0,0x0,0x3df5,0x3df6,0x5bed,0x3dfc,0x5bf9,0x3ff4,0x5fe9,0x2001,0x4002,0x8800,0x8020,0x2000100,0x2,0x1,0x2000,0x4000,0x2002,0x4002,0x2001,0x4001].getD i.val 0
def sig (i:Fin 32):Nat := [0x1ddddddddddc003df4,0x1ddddddddddc003df4,0x1ddddddddddc005be9,0x1ddddddddddc003df4,0x1ddddddddddc005be9,0x1ddddddddddc003df4,0x1ddddddddddc005be9,0x1c1800001000000001,0x18000010000000002,0x0,0x0,0x0,0x1ddddddddddc003df5,0x1ddddddddddc003df6,0x1ddddddddddc005bed,0x1ddddddddddc003dfc,0x1ddddddddddc005bf9,0x1ddddddddddc003ff4,0x1ddddddddddc005fe9,0x1c1800001000002001,0x18000010000004002,0xffc1dc18000030008800,0xffc0010001dc38008020,0x8030001dc18002000100,0x18000010000000002,0x1c1800001000000001,0x2000,0x4000,0x18000010000002002,0x18000010000004002,0x1c1800001000002001,0x1c1800001000004001].getD i.val 0
def view (i:Fin 32):Fin 26→Bool := fun j=>(rawMask i).testBit j.val
def look (i:Fin 32) (w:Nat):Bool := if w<80 then (sig i).testBit w else false
def changes (i:Fin 12) (w:Nat) : Prop := look (index i false) w ≠ look (index i true) w
instance (i:Fin 12) (w:Nat): Decidable (changes i w) := by unfold changes;infer_instance
def word8 (t:Fin 8) (w:Nat):Bool :=
  if w=1 then (49:BitVec 8).getLsbD t.val else if w=0 then (194:BitVec 8).getLsbD t.val
  else if w=13 then (84:BitVec 8).getLsbD t.val else if w=14 then (168:BitVec 8).getLsbD t.val else false
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem casesData : (∀ (j:Fin 9) (w:Fin 80), changes ⟨j.val,by have:=j.isLt;omega⟩ w.val → w.val=key j) ∧
    (∀ (i:Fin 12) (w:Fin 80), 9≤i.val → changes i w.val → w.val∉mandatory) ∧
    (∀ (w:Fin 80), changes 9 w.val→changes 10 w.val→changes 11 w.val→w.val=79) ∧
    (∀ (j:Fin 12) (b:Bool),actual (view (index j b))=b) ∧
    (∀ (t:Fin 8), actual (view (ci t))=(112:BitVec 8).getLsbD t.val) ∧
    (∀ (t:Fin 8) (w:Fin 80),w.val∈palette → look (ci t) w.val=word8 t w.val) := by decide +kernel
theorem smallWire {j:Fin 12} {w:Nat} (h:changes j w):w<80 := by
  by_contra e
  simp [changes,look,e] at h
theorem forced (K:Finset Nat) (kh:K.card≤10) (each:∀i:Fin 12,∃w∈K,changes i w) : K=palette := by
  classical
  obtain ⟨h1,h2,h3,_⟩ := casesData
  have must (j:Fin 9):key j∈K := by
    obtain ⟨w,hw,hh⟩:=each ⟨j.val,by have:=j.isLt;omega⟩
    exact h1 j ⟨w,smallWire hh⟩ hh ▸ hw
  have keys : ∀w∈mandatory, ∃i:Fin 9,key i=w := by
    simp only [mandatory,Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
    decide +kernel
  have sub : mandatory⊆K := by
    intro i hi
    obtain ⟨j,rfl⟩:=keys i hi
    exact must j
  have ch : (K\mandatory).card≤1 := by
    rw [Finset.card_sdiff_of_subset sub,show mandatory.card=9 by decide]
    omega
  have more (i:Fin 12) (hi:9≤i.val) : ∃w∈K\mandatory,changes i w := by
    obtain ⟨w,hw,hh⟩:=each i
    exact ⟨w,Finset.mem_sdiff.mpr ⟨hw,h2 i ⟨w,smallWire hh⟩ hi hh⟩,hh⟩
  obtain ⟨a,ha,ea⟩:=more 9 (by decide)
  obtain ⟨b,hb,eb⟩:=more 10 (by decide)
  obtain ⟨c,hc,ec⟩:=more 11 (by decide)
  have eb': b=a := Finset.card_le_one.mp ch b hb a ha
  have ec': c=a := Finset.card_le_one.mp ch c hc a ha
  subst b
  subst c
  have e : a=79 := h3 ⟨a,smallWire ea⟩ ea eb ec
  have ap : 79∈K := e ▸ (Finset.mem_sdiff.mp ha).1
  have hs : palette⊆K := by
    intro w hw
    exact (Finset.mem_insert.mp hw).elim (fun eqn=>eqn.symm ▸ ap) (fun h=>sub h)
  exact (Finset.eq_of_subset_of_card_le hs (by change K.card≤(insert 79 mandatory).card; exact kh)).symm
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem elevenRows : ∀ i:Fin 32, Corner.wiresFrom eleven (List.ofFn (view i))=List.ofFn (fun j:Fin 80=>(sig i).testBit j.val) := by decide +kernel
theorem elevenRun (gs:List Gate) (o:Nat) (i:Fin 32):circuitFun 26 (⟨eleven++gs,o⟩:Circuit) (view i)=Corner.run gs 80 (look i) o := by
  change (Corner.wiresFrom (eleven++gs) (List.ofFn (view i))).getD o false=_
  rw [Corner.wiresFrom_append,elevenRows,Corner.run_eq,List.length_ofFn]
  congr 1
  funext w
  simp only [look,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  by_cases hw:w<80 <;> simp [hw]
def lab : Fin 4→Nat := ![1,0,13,14]
theorem liftLab (j:Nat) (t:Fin 8) :
    (Corner.input lab j).getLsbD t.val=word8 t j := by
  classical
  by_cases some:∃i,lab i=j
  · let k:=Classical.choose some
    have h:lab k=j:=Classical.choose_spec some
    simp only [Corner.input,dif_pos some]
    change (Corner.raw k).getLsbD t.val=word8 t j
    rw [←h]
    exact (show ∀(i:Fin 4) (v:Fin 8), (Corner.raw i).getLsbD v.val=word8 v (lab i) by decide +kernel) k t
  · simp only [Corner.input,dif_neg some]
    have a:j≠1:=fun e=>some ⟨0,e.symm⟩
    have b:j≠0:=fun e=>some ⟨1,e.symm⟩
    have c:j≠13:=fun e=>some ⟨2,e.symm⟩
    have d:j≠14:=fun e=>some ⟨3,e.symm⟩
    simp [word8,a,b,c,d]
theorem elevenSharp (gs:List Gate) (o:Nat) (hm:Monotone2 (⟨eleven++gs,o⟩:Circuit))
    (hc:complete (⟨eleven++gs,o⟩:Circuit)) : 64≤(eleven++gs).length := by
  classical
  by_contra! budget
  rw [List.length_append,show eleven.length=54 by decide] at budget
  have run (i:Fin 32) : Corner.run gs 80 (look i) o=actual (view i) := (elevenRun gs o i).symm.trans (hc (view i))
  obtain ⟨K,card,dep,tight⟩ := Corner.back_mono o gs (fun g hg=>hm g (List.mem_append_right _ hg)) 80
  have covered (i:Fin 12) : ∃w∈K,changes i w := by
    by_contra! no
    have diff := dep (look (index i false)) (look (index i true)) (fun w hw => by simpa [changes] using no w hw)
    rw [run,run,casesData.2.2.2.1,casesData.2.2.2.1] at diff
    contradiction
  have kk:=forced K (by omega) covered
  have ten : K.card=10 := by rw [kk];decide
  obtain ⟨f,fr,fn,fv,fs⟩:=tight (by omega)
  apply Corner.noCorner lab (by decide +kernel) f fr fn
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let t : Fin 8:=⟨j,hj⟩
  have eqv : f.eval (fun w=>(Corner.input lab w).getLsbD t.val)=f.eval (look (ci t)) := by
    apply Corner.Form.eval_congr
    intro w hw
    have hp:w∈palette:=by simpa only [fv,kk] using hw
    have bound:w<80 := by
      have : ∀w∈palette,w<80 := by simp [palette,mandatory]; omega
      exact this w hp
    exact (liftLab w t).trans (casesData.2.2.2.2.2 t ⟨w,bound⟩ hp).symm
  rw [Corner.word_get lab f fn]
  exact eqv.trans ((fs _).symm.trans ((run _).trans (casesData.2.2.2.2.1 t)))
end PEqualNP.Outside.L_meta_18974
