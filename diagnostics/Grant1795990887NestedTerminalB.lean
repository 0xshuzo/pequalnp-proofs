import PEqualNP.Outside.L_meta_971

namespace FanoFallingRail
variable {X : Type*} [Preorder X]
def RailMono (read : X → Prop → Prop) :=
  ∀ {x y : X} {u v : Prop}, x ≤ y → (u → v) → read x u → read y v

/-- A path from a rejected input to an accepted, unmasked input forces the
internal pivot to change from false to true, even with arbitrary fan-out. -/
theorem crosses (target outer tap : X → Prop) (read : X → Prop → Prop)
    (mono : RailMono read)
    (works : ∀ x, target x ↔ (outer x ∨ ¬read x (¬tap x)))
    {x y : X} (xy : x ≤ y) (reject : ¬target x)
    (accept : target y) (clear : ¬outer y) : ¬tap x ∧ tap y := by
  classical
  have rx : read x (¬tap x) := by
    by_contra n
    exact reject ((works x).2 (Or.inr n))
  have ny : ¬read y (¬tap y) := ((works y).1 accept).resolve_left clear
  constructor
  · intro tx
    exact ny (mono xy (fun h => False.elim (h tx)) rx)
  · by_contra ty
    exact ny (mono xy (fun _ => ty) rx)

/-- Wherever every negative input has an unmasked positive extension,
the original positive tap replaces the whole doubly negated arm. -/
theorem bypass (target outer tap : X → Prop) (read : X → Prop → Prop)
    (mono : RailMono read) (works : ∀ x, target x ↔ (outer x ∨ ¬read x (¬tap x)))
    (bottom : X) (bot : ∀ x, bottom ≤ x) (zero : ¬target bottom)
    (escape : ∀ x, ¬target x → ∃ y, x ≤ y ∧ target y ∧ ¬outer y) :
    ∀ x, target x ↔ outer x ∨ tap x := by
  classical
  intro x
  constructor
  · intro on
    by_cases hx : outer x
    · exact Or.inl hx
    · exact Or.inr (crosses target outer tap read mono works (bot x) zero on hx).2
  · rintro (paid | tx)
    · exact (works x).2 (Or.inl paid)
    · by_contra off
      obtain ⟨y,xy,positive,clear⟩ := escape x off
      exact (crosses target outer tap read mono works xy off positive clear).1 tx

theorem unmasked (target tap : X → Prop) (read : X → Prop → Prop)
    (mono : RailMono read) (works : ∀ x, target x ↔ ¬read x (¬tap x))
    (lo hi : X) (bot : ∀ x, lo ≤ x) (top : ∀ x, x ≤ hi)
    (zero : ¬target lo) (one : target hi) : ∀ x, target x ↔ tap x := by
  have w : ∀ x, target x ↔ False ∨ ¬read x (¬tap x) := by simpa using works
  have b := bypass target (fun _ => False) tap read mono w lo bot zero
    (fun x _ => ⟨hi,top x,one,id⟩)
  simpa using b
end FanoFallingRail

namespace FanoPhysicalFall
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev X := Fin 14 → Bool
def ordered (a b : List Bool) := a.length = b.length ∧ ∀ i, a.getD i false ≤ b.getD i false
theorem appendOrd (a b : List Bool) (ha : ordered a b) (p q : Bool) (hp : p ≤ q) :
    ordered (a ++ [p]) (b ++ [q]) := by
  constructor
  · simpa only [List.length_append, List.length_singleton] using congrArg (· + 1) ha.1
  · intro i
    by_cases hi : i < a.length
    · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (ha.1 ▸ hi)]
      exact ha.2 i
    · rw [List.getD_append_right _ _ _ _ (by omega),
          List.getD_append_right _ _ _ _ (by have := ha.1; omega), ← ha.1]
      cases i - a.length with
      | zero => simpa using hp
      | succ i => simp
theorem stepOrd (g : Gate) (a b : List Bool) (hg : g.op = .and ∨ g.op = .or)
    (ha : ordered a b) :
    g.op.eval (g.inputs.map fun i => a.getD i false) ≤
      g.op.eval (g.inputs.map fun i => b.getD i false) := by
  apply Bool.le_iff_imp.mpr
  rcases hg with hop | hop
  · rw [hop]
    change (g.inputs.map fun i => a.getD i false).all id = true →
      (g.inputs.map fun i => b.getD i false).all id = true
    simp only [List.all_eq_true, List.mem_map, id_eq]
    intro hall item hitem
    obtain ⟨i, hi, rfl⟩ := hitem
    exact Bool.le_iff_imp.mp (ha.2 i) (hall _ ⟨i, hi, rfl⟩)
  · rw [hop]
    change (g.inputs.map fun i => a.getD i false).any id = true →
      (g.inputs.map fun i => b.getD i false).any id = true
    simp only [List.any_eq_true, List.mem_map, id_eq]
    rintro ⟨item, ⟨i, hi, rfl⟩, hitem⟩
    exact ⟨_, ⟨i, hi, rfl⟩, Bool.le_iff_imp.mp (ha.2 i) hitem⟩
def process (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
theorem foldOrd (gs : List Gate) (a b : List Bool) (ha : ordered a b)
    (hs : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) : ordered (gs.foldl process a) (gs.foldl process b) := by
  induction gs generalizing a b with
  | nil => exact ha
  | cons g gs ih =>
    apply ih
    · exact appendOrd _ _ ha _ _ (stepOrd g a b (hs g (by simp)) ha)
    · intro g hg
      exact hs g (List.mem_cons_of_mem _ hg)
theorem initOrd {x y : Fin 14 → Bool} (hxy : x ≤ y) : ordered (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp, fun i => ?_⟩
  by_cases hi : i < 14
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
    simpa only [List.getElem_ofFn] using hxy ⟨i, hi⟩
  · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (by simpa using hi)]
def edgeList : List (Fin 14 × Fin 14) := [(0, 7), (0, 8), (0, 10), (1, 7), (1, 9), (1, 13), (2, 8), (2, 12), (2, 13), (3, 7), (3, 11), (3, 12), (4, 10), (4, 11), (4, 13), (5, 9), (5, 10), (5, 12), (6, 8), (6, 9), (6, 11)]
def goal (x : X) := edgeList.any (fun e => x e.1 && x e.2)
def edgeListN : List (Nat × Nat) := [(0, 7), (0, 8), (0, 10), (1, 7), (1, 9), (1, 13), (2, 8), (2, 12), (2, 13), (3, 7), (3, 11), (3, 12), (4, 10), (4, 11), (4, 13), (5, 9), (5, 10), (5, 12), (6, 8), (6, 9), (6, 11)]
theorem sameEdges : edgeList.map (fun e => (e.1.val,e.2.val))=edgeListN := by decide
theorem meaning (x : X) :
    goal x=true ↔ ∃ u v : Fin 14, (u.val,v.val) ∈ edgeListN ∧ x u=true ∧ x v=true := by
  rw [goal,List.any_eq_true,←sameEdges]
  constructor
  · rintro ⟨⟨u,v⟩,h,hv⟩
    exact ⟨u,v,List.mem_map.mpr ⟨(u,v),h,rfl⟩,(Bool.and_eq_true_iff.mp hv).1,(Bool.and_eq_true_iff.mp hv).2⟩
  · rintro ⟨u,v,hm,hu,hv⟩
    obtain ⟨⟨a,b⟩,hab,z⟩ := List.mem_map.mp hm
    have au : a=u := Fin.ext (congrArg Prod.fst z)
    have bv : b=v := Fin.ext (congrArg Prod.snd z)
    subst a; subst b
    exact ⟨(u,v),hab,Bool.and_eq_true_iff.mpr ⟨hu,hv⟩⟩



def pos (C : Circuit) (x : X) := C.eval (List.ofFn x)
def armed (C : Circuit) (gs : List Gate) (j : Nat) (x : X) (b : Bool) : Bool :=
  (gs.foldl process (C.wires (List.ofFn x) ++ [b])).getD j false
def AO (gs : List Gate) := ∀ g ∈ gs, g.op = .and ∨ g.op = .or

theorem clean {C : Circuit} (h : Monotone2 C) : AO C.gates := by
  intro g hg
  exact (h g hg).1

theorem armed_mono {C : Circuit} (h : Monotone2 C) {gs : List Gate} (hs : AO gs)
    (j : Nat) {x y : X} (xy : x ≤ y) {a b : Bool} (ab : a ≤ b) :
    armed C gs j x a ≤ armed C gs j y b := by
  have base : ordered (C.wires (List.ofFn x)) (C.wires (List.ofFn y)) :=
    foldOrd C.gates _ _ (initOrd xy) (clean h)
  exact (foldOrd gs _ _ (appendOrd _ _ base a b ab) hs).2 j

theorem supplier (C : Circuit) (mono : Monotone2 C) (gs : List Gate) (hs : AO gs)
    (j : Nat) (correct : ∀ x, goal x = !(armed C gs j x (!(pos C x)))) :
    27 ≤ C.size := by
  classical
  let tap : X → Prop := fun x => pos C x = true
  let read : X → Prop → Prop := fun x v => armed C gs j x (decide v) = true
  have inc : FanoFallingRail.RailMono read := by
    intro x y u v le uv
    apply Bool.le_iff_imp.mp
    apply armed_mono mono hs j le
    exact Bool.le_iff_imp.mpr (by simpa using uv)
  have w : ∀ x, goal x = true ↔ ¬read x (¬tap x) := by
    intro x
    rw [correct]
    cases h : pos C x <;> simp [tap,read,h]
  have root : ∀ x, goal x=true ↔ tap x := FanoFallingRail.unmasked _ tap read inc w
    (fun _ => false) (fun _ => true) (fun x i => Bool.false_le _) (fun x i => Bool.le_true _)
    (by decide) (by decide)
  exact PEqualNP.Outside.L_meta_971 C mono (fun x => (root x).symm.trans (meaning x))

def nested (C : Circuit) (after : List Gate) (j : Nat) : Circuit :=
  ⟨C.gates ++ [⟨.not,[C.output]⟩] ++ after ++ [⟨.not,[j]⟩],14+C.size+1+after.length⟩

theorem lengthFold (gs : List Gate) (w : List Bool) : (gs.foldl process w).length = w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons,ih]
    simp [process]
    omega

theorem nestedEval (C : Circuit) (after : List Gate) (j : Nat) (x : X) :
    (nested C after j).eval (List.ofFn x) = !(armed C after j x (!(pos C x))) := by
  let w := C.wires (List.ofFn x)
  have hw : w.length=14+C.size := by
    change (C.gates.foldl process (List.ofFn x)).length=14+C.size
    simp [lengthFold,Circuit.size]
  let tail := after.foldl process (w ++ [!(pos C x)])
  have ht : tail.length=14+C.size+1+after.length := by simp [tail,lengthFold,hw]
  change ((C.gates ++ [(⟨.not,[C.output]⟩ : Gate)] ++ after ++ [(⟨.not,[j]⟩ : Gate)]).foldl process
    (List.ofFn x)).getD (14+C.size+1+after.length) false = _
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
  change (tail ++ [!(tail.getD j false)]).getD (14+C.size+1+after.length) false = _
  rw [← ht,List.getD_append_right _ _ _ _ (by omega)]
  simp [tail,armed,w]

theorem physical (C : Circuit) (h : Monotone2 C) (after : List Gate) (ha : AO after)
    (j : Nat) (correct : ∀ x : X, (nested C after j).eval (List.ofFn x)=goal x) :
    29 ≤ (nested C after j).size := by
  have ge := supplier C h after ha j (fun x => (correct x).symm.trans (nestedEval C after j x))
  simp [nested,Circuit.size] at ge ⊢
  omega
end FanoPhysicalFall
