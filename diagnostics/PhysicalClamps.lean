import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.MedianRepair

variable {X I : Type}
def Rising (q : Set I → Prop) := ∀ u v, u ⊆ v → q u → q v

theorem interpolate (always possible target : X → Prop) (features : X → Set I) :
    (∃ q : Set I → Prop, Rising q ∧ ∀ x,
        (always x ∨ (possible x ∧ q (features x))) ↔ target x) ↔
      (∀ x, always x → target x) ∧ (∀ x, target x → always x ∨ possible x) ∧
      (∀ p n, target p → ¬always p → possible n → ¬target n → ¬features p ⊆ features n) := by
  classical
  constructor
  · rintro ⟨q,up,ok⟩
    refine ⟨fun x a => (ok x).mp (Or.inl a),?_,?_⟩
    · intro x t
      rcases (ok x).mpr t with a|⟨b,_⟩
      · exact Or.inl a
      · exact Or.inr b
    · intro p n tp ap bn tn le
      have yes := ((ok p).mpr tp).resolve_left ap
      exact tn ((ok n).mp (Or.inr ⟨bn,up _ _ le yes.2⟩))
  · rintro ⟨sound,live,sep⟩
    let q : Set I → Prop := fun u => ∃ p, target p ∧ ¬always p ∧ features p ⊆ u
    refine ⟨q,?_,?_⟩
    · rintro u v le ⟨p,t,a,h⟩
      exact ⟨p,t,a,h.trans le⟩
    · intro x
      constructor
      · rintro (a|⟨b,p,t,a,h⟩)
        · exact sound _ a
        · by_contra bad
          exact sep p x t a b bad h
      · intro t
        by_cases a : always x
        · exact Or.inl a
        · exact Or.inr ⟨(live x t).resolve_left a,x,t,a,Set.Subset.rfl⟩

def clauseFamily (clauses : Set (Set I)) (input : Set I) :=
  ∀ c ∈ clauses, ∃ i ∈ c, i ∈ input

theorem rawCNF (clauses : Set (Set I)) (edges : Set (I × I)) (reject : Set (Set I)) :
    ((∀ e ∈ edges,clauseFamily clauses {e.1,e.2}) ∧
      (∀ n ∈ reject,¬clauseFamily clauses n)) ↔
    ((∀ c ∈ clauses,∀ e ∈ edges, e.1 ∈ c ∨ e.2 ∈ c) ∧
      (∀ n ∈ reject, ∃ c ∈ clauses, ∀ i ∈ c, i ∉ n)) := by
  classical
  constructor
  · rintro ⟨pos,neg⟩
    constructor
    · intro c hc e he
      obtain ⟨i,hi,mem⟩ := pos e he c hc
      have alt : i=e.1 ∨ i=e.2 := by simpa using mem
      rcases alt with a|b
      · exact Or.inl (a ▸ hi)
      · exact Or.inr (b ▸ hi)
    · intro n hn
      simpa [clauseFamily] using neg n hn
  · rintro ⟨covers,misses⟩
    constructor
    · intro e he c hc
      rcases covers c hc e he with a|b
      · exact ⟨e.1,a,by simp⟩
      · exact ⟨e.2,b,by simp⟩
    · intro n hn ok
      obtain ⟨c,hc,miss⟩ := misses n hn
      obtain ⟨i,hi,yes⟩ := ok c hc
      exact miss i hi yes

end PEqualNP.Outside.L_meta_9743.MedianRepair

namespace PEqualNP.Outside.L_meta_9743.MedianRepair
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, List.foldl_append]
theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_snoc]; simp [ih]; omega
theorem getD_snoc {α : Type} (l : List α) (a d : α) (t : ℕ) :
    (l ++ [a]).getD t d =
      if t < l.length then l.getD t d else if t = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : t < l.length
  · rw [if_pos h1, List.getElem?_append_left h1]
  · rw [if_neg h1, List.getElem?_append_right (by omega)]
    by_cases h2 : t = l.length
    · subst h2; simp
    · rw [if_neg h2]
      have : t - l.length ≠ 0 := by omega
      simp [List.getElem?_cons, this]
theorem getD_false_lt {l : List Bool} {t : ℕ} (h : l.getD t false = true) : t < l.length := by
  by_contra h'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
  simp at h
def Le (x y : List Bool) : Prop := ∀ i, x.getD i false = true → y.getD i false = true
theorem eval_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (w w' : List Bool)
    (h : ∀ i ∈ g.inputs, w.getD i false = true → w'.getD i false = true)
    (he : g.op.eval (g.inputs.map fun i => w.getD i false) = true) :
    g.op.eval (g.inputs.map fun i => w'.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] at he ⊢ <;> simp [GateOp.eval] at he ⊢
  · intro i hi; exact h i hi (he i hi)
  · obtain ⟨i, hi, hv⟩ := he; exact ⟨i, hi, h i hi hv⟩
theorem W_mono (gs : List Gate) (hm : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (x y : List Bool) (hl : x.length = y.length) (hxy : Le x y) : Le (W gs x) (W gs y) := by
  induction gs using List.reverseRecOn with
  | nil => simpa [W] using hxy
  | append_singleton gs g ih =>
    have ih := ih (fun g' hg' => hm g' (by simp [hg']))
    intro t ht
    have hlen : (W gs x).length = (W gs y).length := by simp [W_length, hl]
    rw [W_snoc, getD_snoc] at ht ⊢
    rw [← hlen]
    by_cases h1 : t < (W gs x).length
    · rw [if_pos h1] at ht ⊢; exact ih t ht
    · rw [if_neg h1] at ht ⊢
      by_cases h2 : t = (W gs x).length
      · rw [if_pos h2] at ht ⊢
        exact eval_mono g (hm g (by simp)) _ _ (fun i _ => ih i) ht
      · rw [if_neg h2] at ht; simp at ht

def cutValue (tail : List Gate) (output : Nat) (saved : List Bool) (b : Bool) :=
  (W tail (saved ++ [b])).getD output false = true

theorem endpoints (tail : List Gate) (hm : ∀ g ∈ tail, g.op = GateOp.and ∨ g.op = GateOp.or)
    (output : Nat) (saved : List Bool) :
    cutValue tail output saved false → cutValue tail output saved true := by
  apply W_mono tail hm (saved ++ [false]) (saved ++ [true]) (by simp) _ output
  intro i hi
  rw [getD_snoc] at hi ⊢
  by_cases small : i<saved.length
  · simpa only [if_pos small] using hi
  · simp [small] at hi

theorem cutBracket (tail : List Gate) (hm : ∀ g ∈ tail, g.op = GateOp.and ∨ g.op = GateOp.or)
    (output : Nat) (saved : List Bool) (b : Bool) :
    cutValue tail output saved b ↔ cutValue tail output saved false ∨
      (cutValue tail output saved true ∧ b=true) := by
  have monot := endpoints tail hm output saved
  cases b <;> simp only [Bool.false_eq_true, and_false, or_false, and_true] <;> tauto

theorem tapeInterpolation {X I : Type} (gs : List Gate) (tail : List Gate)
    (hm : ∀ g ∈ tail, g.op = GateOp.and ∨ g.op = GateOp.or)
    (output : Nat) (input : X → List Bool) (target : X → Prop) (features : X → Set I) :
    (∃ q : Set I → Prop, Rising q ∧ ∀ x b, (b=true ↔ q (features x)) →
      (cutValue tail output (W gs (input x)) b ↔ target x)) ↔
    (∀ x,cutValue tail output (W gs (input x)) false → target x) ∧
    (∀ x,target x → cutValue tail output (W gs (input x)) false ∨
        cutValue tail output (W gs (input x)) true) ∧
    (∀ p n,target p → ¬cutValue tail output (W gs (input p)) false →
        cutValue tail output (W gs (input n)) true → ¬target n → ¬features p ⊆ features n) := by
  classical
  rw [← interpolate (fun x => cutValue tail output (W gs (input x)) false)
      (fun x => cutValue tail output (W gs (input x)) true) target features]
  constructor
  · rintro ⟨q,rise,ok⟩
    refine ⟨q,rise,fun x => ?_⟩
    have e : decide (q (features x)) = true ↔ q (features x) := decide_eq_true_iff
    have good := ok x (decide (q (features x))) e
    rw [cutBracket tail hm, e] at good
    exact good
  · rintro ⟨q,rise,ok⟩
    refine ⟨q,rise,fun x b e => ?_⟩
    rw [cutBracket tail hm,e]
    exact ok x

end PEqualNP.Outside.L_meta_9743.MedianRepair
