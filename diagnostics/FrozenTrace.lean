import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_465_aux.Split

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stp x := rfl

theorem len_foldl : ∀ (gs : List Gate) (w : List Bool), (gs.foldl stp w).length = w.length + gs.length
  | [], w => by simp
  | g :: gs, w => by
    rw [List.foldl_cons, len_foldl gs]; simp [stp]; omega

theorem getD_snoc_lt (w : List Bool) (v : Bool) (i : ℕ) (h : i < w.length) :
    (w ++ [v]).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (w : List Bool) (v : Bool) :
    (w ++ [v]).getD w.length false = v := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ge (w : List Bool) (i : ℕ) (h : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_foldl_lt : ∀ (gs : List Gate) (w : List Bool) (i : ℕ), i < w.length →
    (gs.foldl stp w).getD i false = w.getD i false
  | [], w, i, _ => rfl
  | g :: gs, w, i, h => by
    rw [List.foldl_cons, getD_foldl_lt gs (stp w g) i (by simp [stp]; omega)]
    exact getD_snoc_lt _ _ _ h

def MonoGate (g : Gate) : Prop := g.op = GateOp.and ∨ g.op = GateOp.or

def LeW (w1 w2 : List Bool) : Prop := ∀ i, w1.getD i false = true → w2.getD i false = true

theorem eval_mono (g : Gate) (hg : MonoGate g) (w1 w2 : List Bool) (h : LeW w1 w2) :
    g.op.eval (g.inputs.map fun i => w1.getD i false) = true →
    g.op.eval (g.inputs.map fun i => w2.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] <;> simp only [GateOp.eval]
  · simp only [List.all_eq_true, List.mem_map]
    rintro H b ⟨i, hi, rfl⟩
    have := H _ ⟨i, hi, rfl⟩
    simpa using h i (by simpa using this)
  · simp only [List.any_eq_true, List.mem_map]
    rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by simpa using h i (by simpa using hb)⟩

theorem foldl_mono : ∀ (gs : List Gate), (∀ g ∈ gs, MonoGate g) → ∀ (w1 w2 : List Bool),
    w1.length = w2.length → LeW w1 w2 → LeW (gs.foldl stp w1) (gs.foldl stp w2)
  | [], _, w1, w2, _, h => h
  | g :: gs, hm, w1, w2, hl, h => by
    simp only [List.foldl_cons]
    apply foldl_mono gs (fun g' hg' => hm g' (List.mem_cons_of_mem _ hg')) _ _ (by simp [stp, hl])
    intro i hi
    simp only [stp] at hi ⊢
    rcases lt_trichotomy i w1.length with h1 | h1 | h1
    · rw [getD_snoc_lt _ _ _ h1] at hi; rw [getD_snoc_lt _ _ _ (hl ▸ h1)]; exact h i hi
    · subst h1; rw [getD_snoc_eq] at hi; rw [hl, getD_snoc_eq]
      exact eval_mono g (hm g (List.mem_cons_self ..)) w1 w2 h hi
    · rw [getD_ge _ _ (by simp; omega)] at hi; exact absurd hi (by simp)

theorem leW_ofFn (n : ℕ) (x y : Fin n → Bool) (h : ∀ i : Fin n, x i = true → y i = true) :
    LeW (List.ofFn x) (List.ofFn y) := by
  intro i hi
  by_cases hin : i < n
  · simp [List.getD_eq_getElem?_getD, hin] at hi ⊢
    exact h ⟨i, hin⟩ hi
  · rw [getD_ge _ _ (by simp; omega)] at hi; exact absurd hi (by simp)

theorem foldl_replace (pre post : List Gate) (g g' : Gate) (w : List Bool)
    (h : g'.op.eval (g'.inputs.map fun i => (pre.foldl stp w).getD i false) =
      g.op.eval (g.inputs.map fun i => (pre.foldl stp w).getD i false)) :
    (pre ++ g' :: post).foldl stp w = (pre ++ g :: post).foldl stp w := by
  simp only [List.foldl_append, List.foldl_cons, stp, h]

theorem exists_first {α : Type*} (p : α → Prop) [DecidablePred p] : ∀ (l : List α), (∃ a ∈ l, p a) →
    ∃ pre a post, l = pre ++ a :: post ∧ p a ∧ ∀ b ∈ pre, ¬ p b
  | [], ⟨a, ha, _⟩ => by simp at ha
  | c :: l, ⟨a, ha, hpa⟩ => by
    by_cases hc : p c
    · exact ⟨[], c, l, rfl, hc, by simp⟩
    · have : ∃ a ∈ l, p a := by
        rcases List.mem_cons.1 ha with rfl | h
        · exact absurd hpa hc
        · exact ⟨a, h, hpa⟩
      obtain ⟨pre, b, post, rfl, hb, hpre⟩ := exists_first p l this
      refine ⟨c :: pre, b, post, rfl, hb, ?_⟩
      intro d hd
      rcases List.mem_cons.1 hd with rfl | h
      · exact hc
      · exact hpre d h

def notCount (C : Circuit) : ℕ := (C.gates.filter (fun g => g.op.eval [true] = false)).length

def LeF {n : ℕ} (x y : Fin n → Bool) : Prop := ∀ i : Fin n, x i = true → y i = true

theorem not_val (g : Gate) (hg : g.op = GateOp.not) (W : List Bool) :
    g.op.eval (g.inputs.map fun i => W.getD i false) = !(W.getD (g.inputs.headD W.length) false) := by
  rw [hg]; simp only [GateOp.eval]
  cases g.inputs with
  | nil => simp
  | cons i l => simp


def valAt (g : Gate) (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)

def record : List Gate → List Bool → List Bool
  | [], _ => []
  | g::gs, w =>
    let tail := record gs (stp w g)
    if g.op = .not then valAt g w :: tail else tail

def lockGate (g : Gate) (w : List Bool) : Gate :=
  if g.op = .not then ⟨if valAt g w then GateOp.and else GateOp.or, []⟩ else g

def lock : List Gate → List Bool → List Gate
  | [], _ => []
  | g::gs, w => lockGate g w :: lock gs (stp w g)

theorem lock_length (gs : List Gate) (w : List Bool) : (lock gs w).length=gs.length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih => simp [lock, ih]

theorem lock_basis (gs : List Gate) (w : List Bool)
    (H : ∀ g ∈ gs, (MonoGate g ∨ g.op = .not) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ lock gs w, MonoGate g ∧ g.inputs.length ≤ 2 := by
  induction gs generalizing w with
  | nil => simp [lock]
  | cons g gs ih =>
    intro a ha
    rcases List.mem_cons.mp (show a ∈ lockGate g w :: lock gs (stp w g) from ha) with eq | mem
    · subst a
      obtain ⟨h,h2⟩ := H g (List.mem_cons_self ..)
      by_cases hn : g.op=.not
      · cases e : valAt g w <;> simp [lockGate, hn, e, MonoGate]
      · exact (by simpa [lockGate, hn] using And.intro (h.resolve_right hn) h2)
    · exact ih (stp w g) (fun a ab=>H a (List.mem_cons_of_mem _ ab)) a mem

theorem valAnti (g : Gate) (hn : g.op=.not) (u v : List Bool)
    (len : u.length=v.length) (le : LeW u v) :
    valAt g v=true → valAt g u=true := by
  unfold valAt
  rw [not_val g hn,not_val g hn,len]
  intro h
  cases eu : u.getD (g.inputs.headD v.length) false with
  | false => rfl
  | true => have ev:=le _ eu; simp [ev] at h

theorem snocLe (u v : List Bool) (len : u.length=v.length) (le : LeW u v)
    (a b : Bool) (ab : a=true → b=true) : LeW (u++[a]) (v++[b]) := by
  intro i hi
  rcases lt_trichotomy i u.length with h | h | h
  · rw [getD_snoc_lt _ _ _ h] at hi
    rw [getD_snoc_lt _ _ _ (len ▸ h)]
    exact le i hi
  · subst i; rw [getD_snoc_eq] at hi; rw [len,getD_snoc_eq]; exact ab hi
  · rw [getD_ge _ _ (by simp; omega)] at hi; contradiction

theorem lock_sound (gs : List Gate) (lo x hi : List Bool)
    (legal : ∀ g ∈ gs, MonoGate g ∨ g.op=.not)
    (lenL : lo.length=x.length) (lenH : x.length=hi.length)
    (low : LeW lo x) (high : LeW x hi)
    (same : record gs lo=record gs hi) :
    (lock gs lo).foldl stp x=gs.foldl stp x := by
  induction gs generalizing lo x hi with
  | nil => rfl
  | cons g gs ih =>
    have rest : ∀ a∈gs, MonoGate a ∨ a.op=.not := fun a ha=>legal a (List.mem_cons_of_mem _ ha)
    have next (a b : List Bool) (len : a.length=b.length) (le : LeW a b)
        (bit : valAt g a=true → valAt g b=true) : LeW (stp a g) (stp b g) :=
      snocLe a b len le _ _ bit
    have step (xx : stp x (lockGate g lo)=stp x g)
        (le1 : valAt g lo=true → valAt g x=true)
        (le2 : valAt g x=true → valAt g hi=true)
        (tail : record gs (stp lo g)=record gs (stp hi g)) :
        (lock (g::gs) lo).foldl stp x=(g::gs).foldl stp x := by
      simp only [lock,List.foldl_cons,xx]
      exact ih _ _ _ rest (by simp [stp,lenL]) (by simp [stp,lenH])
        (next lo x lenL low le1) (next x hi lenH high le2) tail
    by_cases hn : g.op=.not
    · simp only [record,hn,if_true,List.cons.injEq] at same
      have antiL := valAnti g hn lo x lenL low
      have antiH := valAnti g hn x hi lenH high
      have eqx : valAt g x=valAt g lo := by
        cases el : valAt g lo <;> cases ex : valAt g x <;> simp_all
      apply step _ (fun e=>eqx.trans e) (fun e=>same.1.symm.trans (eqx.symm.trans e)) same.2
      cases e : valAt g lo <;> simp [lockGate,hn,e,stp,GateOp.eval,←valAt,eqx]
    · have mon := (legal g (List.mem_cons_self ..)).resolve_right hn
      exact step (by simp [lockGate,hn]) (eval_mono g mon _ _ low) (eval_mono g mon _ _ high)
        (by simpa [record,hn] using same)

def locked (C : Circuit) (lo : List Bool) : Circuit := ⟨lock C.gates lo,C.output⟩

theorem locked_mono (C : Circuit) (lo : List Bool) (legal : FanInTwo C) :
    Monotone2 (locked C lo) := by
  intro g hg
  obtain ⟨hm,h2⟩ := lock_basis C.gates lo (fun a ha=>by
    obtain ⟨op,sz⟩ := legal a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at op
    exact ⟨by unfold MonoGate; tauto,sz⟩) g hg
  exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,MonoGate] using hm,h2⟩

theorem locked_eval (C : Circuit) (legal : FanInTwo C) (lo x hi : List Bool)
    (h1 : lo.length=x.length) (h2 : x.length=hi.length) (h3 : LeW lo x) (h4 : LeW x hi)
    (same : record C.gates lo=record C.gates hi) :
    (locked C lo).eval x=C.eval x := by
  have eqw:=lock_sound C.gates lo x hi (fun a ha=>by
    obtain ⟨op,_⟩ := legal a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at op
    unfold MonoGate; tauto) h1 h2 h3 h4 same
  unfold Circuit.eval
  rw [wires_eq,wires_eq]
  exact congrArg (fun (v : List Bool)=>v.getD C.output false) eqw

end PEqualNP.Outside.L_clb_465_aux.Split
