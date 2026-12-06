import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27721_aux

def required (sources code : List Nat) (e : Nat × Nat) : Bool :=
  (List.range sources.length).any fun i =>
    (List.range sources.length).any fun j =>
      (sources.getD i 0 == e.1) && (sources.getD j 0 == e.2) &&
        (code.getD i 0 == code.getD j 0)

def noLoner (code : List Nat) : Bool :=
  (List.range code.length).all fun i =>
    (List.range code.length).any fun j =>
      (i != j) && (code.getD i 0 == code.getD j 0)

abbrev Formula := List (List ℕ)

def lit (A : ℕ → Bool) (l : ℕ) : Bool := A (l / 2) != (l % 2 == 1)

def mixed (A : ℕ → Bool) (C : List ℕ) : Prop :=
  ∃ i : ℕ, i < C.length ∧ ∃ j : ℕ, j < C.length ∧ lit A (C.getD i 0) ≠ lit A (C.getD j 0)

def good (F : Formula) (A : ℕ → Bool) (c : ℕ) : Prop := mixed A (F.getD c [])

def checkRow (A : ℕ → Bool) (C : List ℕ) : Bool :=
  C.any (lit A) && C.any (fun l => !(lit A l))

lemma getMem {C : List ℕ} {i : ℕ} (hi : i < C.length) : C.getD i 0 ∈ C := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

lemma checkRow_sound {A : ℕ → Bool} {C : List ℕ} (h : checkRow A C = true) : mixed A C := by
  obtain ⟨p, hp, ht⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).1
  obtain ⟨q, hq, hf⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j, hj, he'⟩ := List.mem_iff_getElem.mp hq
  refine ⟨i, hi, j, hj, ?_⟩
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, he, he', ht]
  cases hb : lit A q <;> simp_all

def checkExcept (F : Formula) (A : ℕ → Bool) (skip : Option ℕ) : Bool :=
  F.zipIdx.all (fun x => (some x.2 == skip) || checkRow A x.1)

lemma checkExcept_sound {F : Formula} {A : ℕ → Bool} {skip : Option ℕ}
    (hv : checkExcept F A skip = true) (i : ℕ) (hi : i < F.length) (hd : some i ≠ skip) :
    good F A i := by
  have hlen : i < F.zipIdx.length := by simpa using hi
  have hmem : (F.getD i [], i) ∈ F.zipIdx := by
    have hm := List.getElem_mem (l := F.zipIdx) hlen
    rwa [List.getElem_zipIdx, Nat.zero_add, ← List.getD_eq_getElem _ _ hi] at hm
  have h := List.all_eq_true.mp hv (F.getD i [], i) hmem
  have he : (some i == skip) = false := by simpa using hd
  rw [he, Bool.false_or] at h
  exact checkRow_sound h

lemma assignment_sound {F : Formula} {w : ℕ} (h : checkExcept F w.testBit none = true) :
    ∃ A : ℕ → Bool, ∀ i : ℕ, i < F.length → good F A i :=
  ⟨w.testBit, fun i hi => checkExcept_sound h i hi (by simp)⟩

def checkDeletes (F : Formula) (rows : List ℕ) : Bool :=
  (List.range F.length).all (fun i => checkExcept F (rows.getD i 0).testBit (some i))

lemma deletions_sound {F : Formula} {rows : List ℕ} (h : checkDeletes F rows = true) :
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → good F A d := by
  intro c hc
  refine ⟨(rows.getD c 0).testBit, fun d hd hne => ?_⟩
  exact checkExcept_sound (List.all_eq_true.mp h c (List.mem_range.mpr hc))
    d hd (fun e => hne (Option.some.inj e))

def image (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

def mapsInto (C F : Formula) (f : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, c < C.length → ∃ d : ℕ, d < F.length ∧ (C.getD c []).map (image f) = F.getD d []

def square (F : Formula) : Prop :=
  (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
  (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧
    (F.getD c []).getD p 0 / 2 = v)

def checkSquare (F : Formula) : Bool :=
  F.all (fun C => C.all (fun l => decide (l / 2 < F.length))) &&
    (List.range F.length).all (fun v => F.any (fun C => C.any (fun l => decide (l / 2 = v))))

lemma checkSquare_sound {F : Formula} (h : checkSquare F = true) : square F := by
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · intro c hc p hp
    have hm : F.getD c [] ∈ F := by
      rw [List.getD_eq_getElem _ _ hc]
      exact List.getElem_mem hc
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ha _ hm) _ (getMem hp))
  · intro v hv
    obtain ⟨C, hC, htest⟩ := List.any_eq_true.mp (List.all_eq_true.mp hb v (List.mem_range.mpr hv))
    obtain ⟨l, hl, he⟩ := List.any_eq_true.mp htest
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hC
    obtain ⟨p, hp, he'⟩ := List.mem_iff_getElem.mp hl
    have hh : F.getD c [] = F[c] := List.getD_eq_getElem _ _ hc
    refine ⟨c, hc, p, hh.symm ▸ hp, ?_⟩
    rw [hh, List.getD_eq_getElem _ _ hp, he']
    exact of_decide_eq_true he

def checkMap (C F : Formula) (f : ℕ → ℕ) (origins : List ℕ) : Bool :=
  (List.range C.length).all fun c =>
    let d := origins.getD c 0
    decide (d < F.length) && decide ((C.getD c []).map (image f) = F.getD d [])

lemma checkMap_sound {C F : Formula} {f : ℕ → ℕ} {origins : List ℕ}
    (h : checkMap C F f origins = true) : mapsInto C F f := by
  intro c hc
  have e := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h c (List.mem_range.mpr hc))
  exact ⟨origins.getD c 0, of_decide_eq_true e.1, of_decide_eq_true e.2⟩

def pull (A : ℕ → Bool) (f : ℕ → ℕ) (v : ℕ) : Bool :=
  A (f v / 2) != (f v % 2 == 1)

lemma image_var (f : ℕ → ℕ) (l : ℕ) : image f l / 2 = f (l / 2) / 2 := by
  unfold image
  omega

lemma image_lit (A : ℕ → Bool) (f : ℕ → ℕ) (l : ℕ) :
    lit (pull A f) l = lit A (image f l) := by
  have hp : image f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by unfold image; omega
  have r : f (l / 2) % 2 = 0 ∨ f (l / 2) % 2 = 1 := by omega
  have s : l % 2 = 0 ∨ l % 2 = 1 := by omega
  unfold lit pull
  rw [image_var, hp]
  rcases r with h | h <;> rcases s with j | j <;> rw [h, j] <;> cases A (f (l / 2) / 2) <;> decide

lemma map_good {F : Formula} {A : ℕ → Bool} {f : ℕ → ℕ} {c d : ℕ} {C : Formula}
    (he : (C.getD c []).map (image f) = F.getD d []) (h : good F A d) :
    good C (pull A f) c := by
  have len : (F.getD d []).length = (C.getD c []).length := by
    rw [← he, List.length_map]
  obtain ⟨p, hp, q, hq, hne⟩ := h
  have hP : p < (C.getD c []).length := len ▸ hp
  have hQ : q < (C.getD c []).length := len ▸ hq
  have atIndex (i : ℕ) (hi : i < (C.getD c []).length) :
      image f ((C.getD c []).getD i 0) = (F.getD d []).getD i 0 := by
    have hi' : i < ((C.getD c []).map (image f)).length := by simpa using hi
    calc
      _ = ((C.getD c []).map (image f)).getD i 0 := by
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi', List.getElem_map]
      _ = _ := by rw [he]
  refine ⟨p, hP, q, hQ, ?_⟩
  simpa only [image_lit, atIndex p hP, atIndex q hQ] using (show
      lit A ((F.getD d []).getD p 0) ≠ lit A ((F.getD d []).getD q 0) from hne)

lemma pullback {C F : Formula} {f : ℕ → ℕ} {A : ℕ → Bool}
    (hm : mapsInto C F f) (hg : ∀ d : ℕ, d < F.length → good F A d) :
    ∀ c : ℕ, c < C.length → good C (pull A f) c := by
  intro c hc
  obtain ⟨d, hd, he⟩ := hm c hc
  exact map_good he (hg d hd)

def clauseLit (F : Formula) (c p : ℕ) : ℕ := (F.getD c []).getD p 0

def clauseVar (F : Formula) (c p : ℕ) : ℕ := clauseLit F c p / 2

def Shape (F : Formula) : Prop :=
  ∀ d : Fin F.length, (F.getD d.val []).length = 3 ∧
    ∀ p q : Fin 3, clauseVar F d.val p.val = clauseVar F d.val q.val → p = q

instance (F : Formula) : Decidable (Shape F) := by unfold Shape; infer_instance

structure Lift (C F : Formula) (f : ℕ → ℕ) where
  origin : Fin C.length → Fin F.length
  agree : ∀ c : Fin C.length, (C.getD c.val []).map (image f) = F.getD (origin c).val []

noncomputable def availableLift {C F : Formula} {f : ℕ → ℕ} (hm : mapsInto C F f) : Lift C F f :=
  ⟨fun c => ⟨(hm c.val c.isLt).choose, (hm c.val c.isLt).choose_spec.1⟩,
    fun c => (hm c.val c.isLt).choose_spec.2⟩

abbrev Occ (C : Formula) := Fin C.length × Fin 3

def origPos {C F : Formula} {f : ℕ → ℕ} (L : Lift C F f) (z : Occ C) : ℕ × ℕ :=
  ((L.origin z.1).val, z.2.val)

def localVar {C : Formula} (z : Occ C) : ℕ := clauseVar C z.1.val z.2.val

lemma liftedWidth {C F : Formula} {f : ℕ → ℕ} (L : Lift C F f) (sh : Shape F) (c : Fin C.length) :
    (C.getD c.val []).length = 3 := by
  have e := congrArg List.length (L.agree c)
  simpa only [List.length_map, (sh (L.origin c)).1] using e

lemma liftedVar {C F : Formula} {f : ℕ → ℕ} (L : Lift C F f) (sh : Shape F) (z : Occ C) :
    f (localVar z) / 2 = clauseVar F (L.origin z.1).val z.2.val := by
  have hp : z.2.val < (C.getD z.1.val []).length := by rw [liftedWidth L sh]; exact z.2.isLt
  have hp' : z.2.val < ((C.getD z.1.val []).map (image f)).length := by simpa using hp
  have e := congrArg (fun xs : List ℕ => xs.getD z.2.val 0) (L.agree z.1)
  change ((C.getD z.1.val []).map (image f)).getD z.2.val 0 = _ at e
  rw [List.getD_eq_getElem _ _ hp', List.getElem_map] at e
  have eg : image f (clauseLit C z.1.val z.2.val) = clauseLit F (L.origin z.1).val z.2.val := by
    simpa only [clauseLit, List.getD_eq_getElem _ _ hp] using e
  change f (clauseLit C z.1.val z.2.val / 2) / 2 = _
  rw [← image_var f, eg]
  rfl

structure Edge where
  axis : ℕ
  lo : ℕ
  lp : Fin 3
  hi : ℕ
  hp : Fin 3
  mask : ℕ
  hiChild : Bool

def zeroEdge : Edge := ⟨0, 0, 0, 0, 0, 0, false⟩

def Edge.left (e : Edge) : ℕ × ℕ := (e.lo, e.lp.val)

def Edge.right (e : Edge) : ℕ × ℕ := (e.hi, e.hp.val)

def Edge.child (e : Edge) : ℕ × ℕ := if e.hiChild then e.right else e.left

def Edge.parent (e : Edge) : ℕ × ℕ := if e.hiChild then e.left else e.right

def Rank := ℕ × ℕ → ℕ

def edgeModel (e : Edge) (v : Bool) (i : ℕ) : Bool :=
  if i = e.axis then v else e.mask.testBit i

def ValidEdge (F : Formula) (rank : Rank) (e : Edge) : Prop :=
  e.lo ≠ e.hi ∧ clauseVar F e.lo e.lp.val = e.axis ∧ clauseVar F e.hi e.hp.val = e.axis ∧
    rank e.parent < rank e.child ∧
    checkExcept F (edgeModel e false) (some e.lo) = true ∧
    checkExcept F (edgeModel e true) (some e.hi) = true

instance (F : Formula) (R : Rank) (e : Edge) : Decidable (ValidEdge F R e) := by
  unfold ValidEdge
  infer_instance

def checkedEdges (F : Formula) (R : Rank) (E : List Edge) : Bool :=
  E.all (fun e => decide (ValidEdge F R e))

lemma checkedEdges_append {F : Formula} {R : Rank} {a b : List Edge}
    (ha : checkedEdges F R a = true) (hb : checkedEdges F R b = true) :
    checkedEdges F R (a ++ b) = true := by
  unfold checkedEdges at *
  simp [List.all_append, ha, hb]

lemma checkedEdges_sound {F : Formula} {R : Rank} {E : List Edge} (h : checkedEdges F R E = true)
    (i : Fin E.length) : ValidEdge F R E[i.val] :=
  of_decide_eq_true (List.all_eq_true.mp h E[i.val] (List.getElem_mem i.isLt))

lemma sharing {C F : Formula} {f : ℕ → ℕ} (L : Lift C F f) (sh : Shape F)
    (unsat : ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < C.length → good C A c)
    (e : Edge) {R : Rank} (he : ValidEdge F R e) :
    ∃ c d : Fin C.length, (L.origin c).val = e.lo ∧ (L.origin d).val = e.hi ∧
      localVar (c, e.lp) = localVar (d, e.hp) := by
  classical
  obtain ⟨hne, hlo, hhi, _, h0, h1⟩ := he
  by_contra no
  let mark (v : ℕ) : Bool :=
    decide (∃ c : Fin C.length, (L.origin c).val = e.lo ∧ localVar (c, e.lp) = v)
  let A (v : ℕ) := (if f v / 2 = e.axis then mark v else e.mask.testBit (f v / 2)) != (f v % 2 == 1)
  have proves (c : Fin C.length) (b : Bool) (hgood : good F (edgeModel e b) (L.origin c).val)
      (hm : ∀ p : Fin 3, clauseVar F (L.origin c).val p.val = e.axis → mark (localVar (c, p)) = b) :
      good C A c.val := by
    obtain ⟨p, hp, q, hq, hn⟩ := map_good (L.agree c) hgood
    have atPos (i : ℕ) (hi : i < (C.getD c.val []).length) :
        lit A (clauseLit C c.val i) = lit (pull (edgeModel e b) f) (clauseLit C c.val i) := by
      let j : Fin 3 := ⟨i, (liftedWidth L sh c) ▸ hi⟩
      have hmap : f (clauseLit C c.val i / 2) / 2 = clauseVar F (L.origin c).val i := liftedVar L sh (c, j)
      by_cases h : f (clauseLit C c.val i / 2) / 2 = e.axis
      · have hbit : mark (clauseLit C c.val i / 2) = b := hm j (hmap.symm.trans h)
        simp [lit, A, pull, edgeModel, h, hbit]
      · simp [lit, A, pull, edgeModel, h]
    refine ⟨p, hp, q, hq, ?_⟩
    change lit A (clauseLit C c.val p) ≠ lit A (clauseLit C c.val q)
    rw [atPos p hp, atPos q hq]
    exact hn
  apply unsat
  refine ⟨A, fun c hc => ?_⟩
  let i : Fin C.length := ⟨c, hc⟩
  let d := L.origin i
  change good C A i.val
  by_cases a : d.val = e.lo
  · apply proves i true (checkExcept_sound h1 d.val d.isLt (by simp [a, hne]))
    intro p hp
    have ep : p = e.lp := (sh d).2 p e.lp (hp.trans (by simpa [a] using hlo.symm))
    subst p
    exact decide_eq_true ⟨i, a, rfl⟩
  by_cases b : d.val = e.hi
  · apply proves i false (checkExcept_sound h0 d.val d.isLt (by simp [a]))
    intro p hp
    have ep : p = e.hp := (sh d).2 p e.hp (hp.trans (by simpa [b] using hhi.symm))
    subst p
    apply decide_eq_false
    rintro ⟨j, hj, hv⟩
    exact no ⟨j, i, hj, b, hv⟩
  · by_cases hmem : ∃ p : Fin 3, clauseVar F d.val p.val = e.axis
    · obtain ⟨p, hp⟩ := hmem
      let z := mark (localVar (i, p))
      have hg : good F (edgeModel e z) d.val := by
        cases h : z
        · exact checkExcept_sound h0 d.val d.isLt (by simp [a])
        · exact checkExcept_sound h1 d.val d.isLt (by simp [b])
      apply proves i z hg
      intro q hq
      have hqp : q = p := (sh d).2 q p (hq.trans hp.symm)
      rw [hqp]
    · apply proves i false (checkExcept_sound h0 d.val d.isLt (by simp [a]))
      intro p hp
      exact (hmem ⟨p, hp⟩).elim

def Minimal (C : Formula) : Prop :=
  ∀ c : ℕ, c < C.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < C.length → d ≠ c → good C A d

def Unsat (C : Formula) : Prop := ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < C.length → good C A c

lemma differentPos {C F : Formula} {f : ℕ → ℕ} (L : Lift C F f) (sh : Shape F)
    (c : Fin C.length) (p q : Fin 3) (h : localVar (c, p) = localVar (c, q)) : p = q :=
  (sh (L.origin c)).2 p q
    ((liftedVar L sh (c, p)).symm.trans ((congrArg (fun v => f v / 2) h).trans (liftedVar L sh (c, q))))

lemma degreeTwo {C F : Formula} {f : ℕ → ℕ} (L : Lift C F f) (sh : Shape F)
    (bad : Unsat C) (minC : Minimal C) (z : Occ C) :
    ∃ w : Occ C, w.1 ≠ z.1 ∧ localVar w = localVar z := by
  classical
  by_contra! no
  obtain ⟨A, hA⟩ := minC z.1.val z.1.isLt
  have hz : ¬ good C A z.1.val := by
    intro h
    exact bad ⟨A, fun c hc => by
      by_cases e : c = z.1.val
      · simpa only [e] using h
      · exact hA c hc e⟩
  let B (v : ℕ) : Bool := if v = localVar z then !A v else A v
  let q : Fin 3 := if z.2 = 0 then 1 else 0
  have neq : q ≠ z.2 := by
    by_cases e : z.2 = 0
    · simp [q, e]
    · simp [q, e, Ne.symm e]
  have valNe : localVar (z.1, q) ≠ localVar z := fun h => neq (differentPos L sh z.1 q z.2 h)
  have on (c : Fin C.length) (p : Fin 3) (h : localVar (c, p) ≠ localVar z) :
      lit B (clauseLit C c.val p.val) = lit A (clauseLit C c.val p.val) := by
    have hn : clauseLit C c.val p.val / 2 ≠ localVar z := h
    simp [lit, B, hn]
  have pLt (c : Fin C.length) (p : Fin 3) : p.val < (C.getD c.val []).length := by
    rw [liftedWidth L sh]; exact p.isLt
  apply bad
  refine ⟨B, fun c hc => ?_⟩
  by_cases e : c = z.1.val
  · subst c
    have same : lit A (clauseLit C z.1.val z.2.val) = lit A (clauseLit C z.1.val q.val) := by
      by_contra h
      exact hz ⟨z.2.val, pLt z.1 z.2, q.val, pLt z.1 q, h⟩
    refine ⟨z.2.val, pLt z.1 z.2, q.val, pLt z.1 q, ?_⟩
    change lit B (clauseLit C z.1.val z.2.val) ≠ lit B (clauseLit C z.1.val q.val)
    rw [on z.1 q valNe, ← same]
    have hV : clauseLit C z.1.val z.2.val / 2 = localVar z := rfl
    simp only [lit, hV, B, ite_eq_left rfl]
    cases A (localVar z) <;> cases (clauseLit C z.1.val z.2.val % 2 == 1) <;> decide
  · let i : Fin C.length := ⟨c, hc⟩
    obtain ⟨p, hp, r, hr, hab⟩ := hA c hc e
    let p' : Fin 3 := ⟨p, (liftedWidth L sh i) ▸ hp⟩
    let r' : Fin 3 := ⟨r, (liftedWidth L sh i) ▸ hr⟩
    have nc : i ≠ z.1 := fun h => e (congrArg Fin.val h)
    refine ⟨p, hp, r, hr, ?_⟩
    change lit B (clauseLit C i.val p'.val) ≠ lit B (clauseLit C i.val r'.val)
    rw [on i p' (no (i, p') nc), on i r' (no (i, r') nc)]
    exact hab

lemma originOnto {C F : Formula} {f : ℕ → ℕ} (L : Lift C F f)
    (bad : Unsat C) (hF : Minimal F) : Function.Surjective L.origin := by
  intro d
  by_contra! no
  obtain ⟨A, hA⟩ := hF d.val d.isLt
  apply bad
  refine ⟨pull A f, fun c hc => ?_⟩
  let i : Fin C.length := ⟨c, hc⟩
  exact map_good (L.agree i) (hA _ (L.origin i).isLt (fun h => no i (Fin.ext h)))

def hasAxis (F : Formula) (d v : ℕ) : Prop := ∃ p : Fin 3, clauseVar F d p.val = v

instance (F : Formula) (d v : ℕ) : Decidable (hasAxis F d v) := by unfold hasAxis; infer_instance

noncomputable def axisPos (F : Formula) (d v : ℕ) : Fin 3 := by
  classical
  exact if h : hasAxis F d v then h.choose else 0

lemma axisPos_valid {F : Formula} {d v : ℕ} (h : hasAxis F d v) :
    clauseVar F d (axisPos F d v).val = v := by
  unfold axisPos
  simpa only [dite_eq_left h] using h.choose_spec

noncomputable def aliasTable {C F : Formula} {f : ℕ → ℕ} (L : Lift C F f)
    (ord : List (Fin C.length)) (v : ℕ) : List ℕ :=
  (ord.filter (fun c => decide (hasAxis F (L.origin c).val v))).map
    (fun c => localVar (c, axisPos F (L.origin c).val v))

def axisRows (F : Formula) (v : ℕ) : List ℕ :=
  (List.range F.length).filter (fun d => decide (hasAxis F d v))

def axisEdges (E : List Edge) (v : ℕ) : List (ℕ × ℕ) :=
  (E.filter (fun e => e.axis == v)).map (fun e => (e.lo, e.hi))

def extrasRows (F : Formula) (a b : ℕ) : List ℕ := [a, b].filter (fun d => decide (d < F.length))

def withExtras (F : Formula) (v a b : ℕ) : List ℕ :=
  axisRows F v ++ (extrasRows F a b).filter (fun d => decide (hasAxis F d v))

def slots (rows : List ℕ) (m i j : ℕ) : List ℕ :=
  rows ++ [rows.getD i m, rows.getD j m].filter (fun d => decide (d < m))

lemma slotIndex (rows : List ℕ) (d : ℕ) : rows.idxOf d < rows.length + 1 :=
  Nat.lt_succ_of_le List.idxOf_le_length

lemma slots_eq (F : Formula) (v a b : ℕ) :
    slots (axisRows F v) F.length ((axisRows F v).idxOf a) ((axisRows F v).idxOf b) =
      withExtras F v a b := by
  have inRows (d : ℕ) : d ∈ axisRows F v ↔ d < F.length ∧ hasAxis F d v := by
    simp [axisRows]
  have picked (d : ℕ) :
      (axisRows F v).getD ((axisRows F v).idxOf d) F.length =
        if d < F.length ∧ hasAxis F d v then d else F.length := by
    by_cases p : d < F.length ∧ hasAxis F d v
    · rw [ite_eq_left p, List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem ((inRows d).mpr p))]
      exact List.getElem_idxOf _
    · rw [ite_eq_right p]
      apply List.getD_eq_default
      exact Nat.le_of_not_lt (fun h => p ((inRows d).mp (List.idxOf_lt_length_iff.mp h)))
  unfold slots withExtras extrasRows
  simp only [picked, List.filter_filter]
  by_cases ha : a < F.length <;> by_cases hb : b < F.length <;>
    by_cases va : hasAxis F a v <;> by_cases vb : hasAxis F b v <;> simp [ha, hb, va, vb]

lemma mapGetD {α β : Type} (xs : List α) (fn : α → β) {i : ℕ}
    (hi : i < xs.length) (a : α) (b : β) :
    (xs.map fn).getD i b = fn (xs.getD i a) := by
  have h : i < (xs.map fn).length := by simpa using hi
  rw [List.getD_eq_getElem _ _ h, List.getElem_map, List.getD_eq_getElem _ _ hi]

lemma twoExtras {xs : List ℕ} {n : ℕ} (h : xs.length ≤ 2) (valid : ∀ i ∈ xs, i < n) :
    ∃ a b : Fin (n + 1), xs = [a.val, b.val].filter (fun d => decide (d < n)) := by
  cases xs with
  | nil => exact ⟨⟨n, by omega⟩, ⟨n, by omega⟩, by simp⟩
  | cons x t =>
    have hx := valid x (by simp)
    cases t with
    | nil => exact ⟨⟨x, by omega⟩, ⟨n, by omega⟩, by simp [hx]⟩
    | cons y s =>
      have hy := valid y (by simp)
      have hs : s = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
      subst s
      exact ⟨⟨x, by omega⟩, ⟨y, by omega⟩, by simp [hx, hy]⟩

lemma orderedTwo {α : Type} (key : α → ℕ) (xs : List α) (n : ℕ) (short : xs.length ≤ 2)
    (valid : ∀ i ∈ xs, key i < n) :
    ∃ (ys : List α), ys.Perm xs ∧ ∃ a b : Fin (n+1), a.val ≤ b.val ∧
      ys.map key = [a.val, b.val].filter (fun p => decide (p < n)) := by
  cases xs with
  | nil => exact ⟨[], .refl _, ⟨n, by omega⟩, ⟨n, by omega⟩, le_rfl, by simp⟩
  | cons x t =>
    have hx := valid x (by simp)
    cases t with
    | nil => exact ⟨[x], .refl _, ⟨key x, by omega⟩, ⟨n, by omega⟩, hx.le, by simp [hx]⟩
    | cons y s =>
      have hy := valid y (by simp)
      have hs : s = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at short; omega)
      subst s
      by_cases h : key x ≤ key y
      · exact ⟨[x, y], .refl _, ⟨key x, by omega⟩, ⟨key y, by omega⟩, h, by simp [hx, hy]⟩
      · exact ⟨[y, x], .swap x y [], ⟨key y, by omega⟩, ⟨key x, by omega⟩,
          (Nat.lt_of_not_ge h).le, by simp [hx, hy]⟩

def fibers (s : List ℕ) (v : ℕ) : Finset (Fin s.length) :=
  Finset.univ.filter (fun i => s[i.val] = v)

lemma two_in_fiber {s : List ℕ} {v i j : ℕ} (hi : i < s.length) (hj : j < s.length)
    (ne : i ≠ j) (a : s.getD i 0 = v) (b : s.getD j 0 = v) :
    2 ≤ (fibers s v).card := by
  let p : Fin s.length := ⟨i, hi⟩
  let q : Fin s.length := ⟨j, hj⟩
  have hn : p ≠ q := fun h => ne (congrArg Fin.val h)
  have hp : p ∈ fibers s v := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa only [List.getD_eq_getElem _ _ hi] using a⟩
  have hq : q ∈ fibers s v := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa only [List.getD_eq_getElem _ _ hj] using b⟩
  have h : ({p, q} : Finset (Fin s.length)) ⊆ fibers s v := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | hs
    · exact hp
    · simpa only [Finset.mem_singleton.mp hs] using hq
  simpa [hn] using Finset.card_le_card h

lemma getD_occurs {s : List ℕ} {i : ℕ} (hi : i < s.length) : s.getD i 0 ∈ s.toFinset := by
  apply List.mem_toFinset.mpr
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

lemma getD_representative {s : List ℕ} {v : ℕ} (hv : v ∈ s.toFinset) :
    ∃ i, i < s.length ∧ s.getD i 0 = v := by
  obtain ⟨i, h⟩ := List.get_of_mem (List.mem_toFinset.mp hv)
  exact ⟨i.val, i.isLt, (List.getD_eq_getElem _ _ i.isLt).trans h⟩

def bigGroups (s : List ℕ) : Finset ℕ :=
  s.toFinset.filter (fun v => 2 ≤ (fibers s v).card)

def smallGroups (s : List ℕ) : Finset ℕ := s.toFinset \ bigGroups s

def componentScore (s : List ℕ) : ℕ := (bigGroups s).card + (smallGroups s).card / 2

def Refines (s a : List ℕ) : Prop :=
  s.length = a.length ∧ ∀ i j, i < s.length → j < s.length →
    s.getD i 0 = s.getD j 0 → a.getD i 0 = a.getD j 0

lemma componentScore_sound {s a : List ℕ} (sr : Refines s a) (hn : noLoner a = true) :
    a.toFinset.card ≤ componentScore s := by
  classical
  let out (v : ℕ) : ℕ := a.getD (s.idxOf v) 0
  have holds (i : ℕ) (hi : i < s.length) : out (s.getD i 0) = a.getD i 0 := by
    have inS : s.getD i 0 ∈ s := List.mem_toFinset.mp (getD_occurs hi)
    have h := List.idxOf_lt_length_of_mem inS
    apply sr.2 _ _ h hi
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_idxOf _
  let large := (bigGroups s).image out
  let other := a.toFinset \ large
  have largeSub : large ⊆ a.toFinset := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨i, hi, rfl⟩ := getD_representative (Finset.mem_filter.mp hw).1
    rw [holds i hi]
    exact getD_occurs (sr.1 ▸ hi)
  have count := Finset.card_sdiff_of_subset largeSub
  have each (v : ℕ) (hv : v ∈ other) :
      2 ≤ ((smallGroups s).filter (fun x => out x = v)).card := by
    obtain ⟨va, vb⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨i, hi, hai⟩ := getD_representative va
    have htest := List.all_eq_true.mp hn i (List.mem_range.mpr hi)
    obtain ⟨j, hj0, hx⟩ := List.any_eq_true.mp htest
    have hj := List.mem_range.mp hj0
    obtain ⟨nij, ha⟩ := Bool.and_eq_true_iff.mp hx
    have ne := bne_iff_ne.mp nij
    have hjv := (beq_iff_eq.mp ha).symm.trans hai
    have his : i < s.length := sr.1.symm ▸ hi
    have hjs : j < s.length := sr.1.symm ▸ hj
    let p := s.getD i 0
    let q := s.getD j 0
    have hp : out p = v := (holds i his).trans hai
    have hq : out q = v := (holds j hjs).trans hjv
    have small {x : ℕ} (hx : x ∈ s.toFinset) (h : out x = v) : x ∈ smallGroups s :=
      Finset.mem_sdiff.mpr ⟨hx, fun big => vb (Finset.mem_image.mpr ⟨x, big, h⟩)⟩
    have hps := small (getD_occurs his) hp
    have hqs := small (getD_occurs hjs) hq
    have distinct : p ≠ q := by
      intro eq
      exact (Finset.mem_sdiff.mp hps).2 (Finset.mem_filter.mpr
        ⟨getD_occurs his, two_in_fiber his hjs ne rfl eq.symm⟩)
    have part : ({p, q} : Finset ℕ) ⊆ (smallGroups s).filter (fun x => out x = v) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hs
      · exact Finset.mem_filter.mpr ⟨hps, hp⟩
      · rw [Finset.mem_singleton.mp hs]
        exact Finset.mem_filter.mpr ⟨hqs, hq⟩
    simpa [distinct] using Finset.card_le_card part
  have hk : 2 * other.card ≤ (smallGroups s).card := by
    calc
      2 * other.card = other.sum (fun _ => 2) := by simp [Nat.mul_comm]
      _ ≤ other.sum (fun v => ((smallGroups s).filter (fun x => out x = v)).card) :=
        Finset.sum_le_sum each
      _ = ((smallGroups s).filter (fun x => out x ∈ other)).card :=
        Finset.sum_card_fiberwise_eq_card_filter _ _ _
      _ ≤ (smallGroups s).card := Finset.card_le_card (Finset.filter_subset _ _)
  have hbig : large.card ≤ (bigGroups s).card := Finset.card_image_le
  change other.card = a.toFinset.card - large.card at count
  have hlarge := Finset.card_le_card largeSub
  unfold componentScore
  omega

def mergeSlots (s : List ℕ) (i j : ℕ) : List ℕ :=
  s.map (fun x => if x = s.getD i 0 then s.getD j 0 else x)

lemma mergeSlots_sound {s a : List ℕ} (h : Refines s a) {i j : ℕ}
    (hi : i < s.length) (hj : j < s.length) (he : a.getD i 0 = a.getD j 0) :
    Refines (mergeSlots s i j) a := by
  refine ⟨by simpa [mergeSlots] using h.1, ?_⟩
  intro u v hu hv eq
  have hu' : u < s.length := by simpa [mergeSlots] using hu
  have hv' : v < s.length := by simpa [mergeSlots] using hv
  unfold mergeSlots at eq
  rw [mapGetD _ _ hu' 0 0, mapGetD _ _ hv' 0 0] at eq
  by_cases eu : s.getD u 0 = s.getD i 0 <;> by_cases ev : s.getD v 0 = s.getD i 0
  · exact (h.2 u i hu' hi eu).trans (h.2 v i hv' hi ev).symm
  · simp only [ite_eq_left eu, ite_eq_right ev] at eq
    exact (h.2 u i hu' hi eu).trans (he.trans (h.2 j v hj hv' eq))
  · simp only [ite_eq_right eu, ite_eq_left ev] at eq
    exact (h.2 u j hu' hj eq).trans (he.symm.trans (h.2 i v hi hv' ev.symm))
  · simp only [ite_eq_right eu, ite_eq_right ev] at eq
    exact h.2 u v hu' hv' eq

def meetings (source : List ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  ((List.range source.length).filter (fun i => source.getD i 0 == e.1)).flatMap fun i =>
    ((List.range source.length).filter (fun j => source.getD j 0 == e.2)).map (fun j => (i, j))

lemma mem_meetings {source : List ℕ} {e : ℕ × ℕ} {i j : ℕ} :
    (i, j) ∈ meetings source e ↔
      i < source.length ∧ j < source.length ∧ source.getD i 0 = e.1 ∧ source.getD j 0 = e.2 := by
  simp only [meetings, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨hi, ie⟩, _, ⟨hj, je⟩, rfl, rfl⟩
    exact ⟨hi, hj, ie, je⟩
  · rintro ⟨hi, hj, he, hf⟩
    exact ⟨i, ⟨hi, he⟩, j, ⟨hj, hf⟩, rfl, rfl⟩

def joinLoop (src : List ℕ) (b : ℕ) (s : List ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (componentScore s ≤ b)
  | e :: tail =>
    if componentScore s ≤ b then true else
      let opts := meetings src e
      if opts.any (fun ij => s.getD ij.1 0 == s.getD ij.2 0) then joinLoop src b s tail else
        opts.all (fun ij => joinLoop src b (mergeSlots s ij.1 ij.2) tail)

lemma joinLoop_sound {src a : List ℕ} {b : ℕ} {edges : List (ℕ × ℕ)}
    (len : a.length = src.length) (hn : noLoner a = true)
    (valid : edges.all (required src a) = true) {s : List ℕ} (sr : Refines s a)
    (h : joinLoop src b s edges = true) : a.toFinset.card ≤ b := by
  induction edges generalizing s with
  | nil =>
    exact (componentScore_sound sr hn).trans (of_decide_eq_true h)
  | cons e tail ih =>
    have vhead := (Bool.and_eq_true_iff.mp valid).1
    have vtail := (Bool.and_eq_true_iff.mp valid).2
    by_cases hs : componentScore s ≤ b
    · exact (componentScore_sound sr hn).trans hs
    · rw [joinLoop, ite_eq_right hs] at h
      change (if (meetings src e).any (fun ij => s.getD ij.1 0 == s.getD ij.2 0) = true then
        joinLoop src b s tail else
        (meetings src e).all (fun ij => joinLoop src b (mergeSlots s ij.1 ij.2) tail)) = true at h
      by_cases hseen : (meetings src e).any (fun ij => s.getD ij.1 0 == s.getD ij.2 0) = true
      · rw [ite_eq_left hseen] at h
        exact ih vtail sr h
      · rw [ite_eq_right hseen] at h
        simp only [required, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at vhead
        obtain ⟨i, hi, j, hj, ⟨hp, hq⟩, he⟩ := vhead
        have opt : (i, j) ∈ meetings src e := mem_meetings.mpr ⟨hi, hj, hp, hq⟩
        have ne : s.length = src.length := sr.1.trans len
        exact ih vtail (mergeSlots_sound sr (ne.symm ▸ hi) (ne.symm ▸ hj) he)
          (List.all_eq_true.mp h (i, j) opt)

def joinChecks (src : List ℕ) (edges : List (ℕ × ℕ)) (b : ℕ) : Bool :=
  joinLoop src b (List.range src.length) edges

lemma joinChecks_sound {src : List ℕ} {edges : List (ℕ × ℕ)} {b : ℕ}
    (cert : joinChecks src edges b = true) (q : List ℕ)
    (len : q.length = src.length) (hn : noLoner q = true)
    (valid : edges.all (required src q) = true) : q.toFinset.card ≤ b := by
  have plain : Refines (List.range src.length) q := by
    refine ⟨by simpa using len.symm, fun i j hi hj eq => ?_⟩
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, List.getElem_range, List.getElem_range] at eq
    rw [eq]
  exact joinLoop_sound len hn valid plain cert

set_option maxHeartbeats 3000000 in
lemma boundedFoldWith {C F : Formula} {f : ℕ → ℕ} {V : ℕ} {R : Rank} {E : List Edge}
    (sh : Shape F) (axes : ∀ (d : Fin F.length) (p : Fin 3), clauseVar F d.val p.val < V)
    (eh : checkedEdges F R E = true) (minF : Minimal F) (sq : square C)
    (bad : Unsat C) (minC : Minimal C) (maps : mapsInto C F f) (size : C.length ≤ F.length + 2)
    (upper : ℕ → ℕ → ℕ → ℕ)
    (localBound : ∀ (v : Fin V) (a b : Fin (F.length + 1)),
      joinChecks (withExtras F v.val a.val b.val) (axisEdges E v.val) (upper v.val a.val b.val) = true)
    (finish : ∀ (L : Lift C F f) (ord : List (Fin C.length)) (_ : Fin C.length)
      (_ : ∀ c : Fin C.length, c ∈ ord) (a b : Fin (F.length + 1)),
      a.val ≤ b.val →
      ord.length = C.length →
      ord.map (fun c => (L.origin c).val) = List.range F.length ++ extrasRows F a.val b.val →
      (∀ v < V, (aliasTable L ord v).toFinset.card ≤ upper v a.val b.val) →
      C.length ≤ ((Finset.range V).sum fun v => upper v a.val b.val) → False) :
    False := by
  classical
  let L := availableLift maps
  have neC : 0 < C.length := by
    by_contra! h
    exact bad ⟨fun _ => false, fun c hc => (by omega : False).elim⟩
  let fallback : Fin C.length := ⟨0, neC⟩
  choose rep hRep using originOnto L bad minF
  have inj : Function.Injective rep := by
    intro a b h
    exact (hRep a).symm.trans ((congrArg L.origin h).trans (hRep b))
  let rest : Finset (Fin C.length) := Finset.univ \ Finset.univ.image rep
  have sub : Finset.univ.image rep ⊆ (Finset.univ : Finset (Fin C.length)) := Finset.subset_univ _
  have cardRep : (Finset.univ.image rep).card = F.length := by simp [Finset.card_image_of_injective _ inj]
  have most : F.length ≤ C.length := by
    simpa only [cardRep, Finset.card_univ, Fintype.card_fin] using Finset.card_le_card sub
  have count : rest.toList.length = C.length - F.length := by
    simp [rest, Finset.card_sdiff_of_subset sub, cardRep]
  let origin (c : Fin C.length) := (L.origin c).val
  obtain ⟨extras, perm, a, b, sorted, pad⟩ := orderedTwo origin rest.toList F.length
    (by rw [count]; omega) (fun j _ => (L.origin j).isLt)
  have extrasLen : extras.length = C.length - F.length := perm.length_eq.trans count
  let ord := List.ofFn rep ++ extras
  have allC (c : Fin C.length) : c ∈ ord := by
    by_cases h : ∃ a, rep a = c
    · exact List.mem_append_left _ (List.mem_ofFn.mpr h)
    · exact List.mem_append_right _ (perm.mem_iff.mpr (Finset.mem_toList.mpr (by simp [rest, h])))
  have cLen : C.length = F.length + (extrasRows F a.val b.val).length := by
    change _ = _ + ([a.val, b.val].filter _).length
    rw [← pad, List.length_map, extrasLen]
    omega
  have first : (List.ofFn rep).map origin = List.range F.length := by
    apply List.ext_getElem (by simp)
    intro i h h'
    rw [List.getElem_map, List.getElem_ofFn, List.getElem_range]
    exact congrArg Fin.val (hRep ⟨i, by simpa using h'⟩)
  let rowSet (v : ℕ) := ord.filter (fun c => decide (hasAxis F (origin c) v))
  let labelOf (v : ℕ) (c : Fin C.length) := localVar (c, axisPos F (origin c) v)
  let labels (v : ℕ) := (rowSet v).map (labelOf v)
  have src (v : ℕ) : (rowSet v).map origin = withExtras F v a.val b.val := by
    change (ord.filter ((fun d => decide (hasAxis F d v)) ∘ origin)).map origin = _
    rw [← List.filter_map, show ord.map origin = List.range F.length ++ extrasRows F a.val b.val by
      rw [List.map_append, first, pad]; rfl]
    unfold withExtras axisRows
    rw [List.filter_append]
  have occurs (v : ℕ) (c : Fin C.length) (p : Fin 3)
      (h : clauseVar F (origin c) p.val = v) : c ∈ rowSet v ∧ labelOf v c = localVar (c, p) := by
    have ex : hasAxis F (origin c) v := ⟨p, h⟩
    refine ⟨List.mem_filter.mpr ⟨allC c, decide_eq_true ex⟩, ?_⟩
    have ep : axisPos F (origin c) v = p := (sh (L.origin c)).2 _ _ (axisPos_valid ex |>.trans h.symm)
    simp only [labelOf, ep]
  have hn (v : ℕ) : noLoner (labels v) = true := by
    simp only [noLoner, List.all_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    intro i hi
    have hi' : i < (rowSet v).length := by simpa [labels] using hi
    let c := (rowSet v).getD i fallback
    have hmem : c ∈ rowSet v := by
      change (rowSet v).getD i fallback ∈ rowSet v
      rw [List.getD_eq_getElem _ _ hi']
      exact List.getElem_mem hi'
    have hv : hasAxis F (origin c) v := of_decide_eq_true (List.mem_filter.mp hmem).2
    obtain ⟨⟨d, p⟩, hne, he⟩ := degreeTwo L sh bad minC (c, axisPos F (origin c) v)
    have hfa : clauseVar F (origin d) p.val = v :=
      (liftedVar L sh (d, p)).symm.trans
        ((congrArg (fun u => f u / 2) he).trans
          ((liftedVar L sh (c, axisPos F (origin c) v)).trans (axisPos_valid hv)))
    obtain ⟨hd, ha⟩ := occurs v d p hfa
    obtain ⟨j, hj⟩ := List.get_of_mem hd
    have hd' : (rowSet v).getD j.val fallback = d := by
      rw [List.getD_eq_getElem _ _ j.isLt]
      exact hj
    refine ⟨j.val, by simp [labels, j.isLt], fun eq => hne ?_, ?_⟩
    · rw [← hd', ← eq]
    · change ((rowSet v).map (labelOf v)).getD i 0 = ((rowSet v).map (labelOf v)).getD j.val 0
      rw [mapGetD _ _ hi', mapGetD _ _ j.isLt, hd', ha]
      exact he.symm
  have he (v : ℕ) : (axisEdges E v).all (required ((rowSet v).map origin) (labels v)) = true := by
    apply List.all_eq_true.mpr
    intro ab hab
    obtain ⟨e, eh', rfl⟩ := List.mem_map.mp hab
    obtain ⟨em, ev⟩ := List.mem_filter.mp eh'
    obtain ⟨j, hj⟩ := List.get_of_mem em
    have edge := checkedEdges_sound eh j
    change ValidEdge F R (E.get j) at edge
    rw [hj] at edge
    have east : e.axis = v := beq_iff_eq.mp ev
    obtain ⟨c, d, hc, hd, h⟩ := sharing L sh bad e edge
    have ec : clauseVar F (origin c) e.lp.val = v := by rw [show origin c = e.lo from hc, edge.2.1, east]
    have ed : clauseVar F (origin d) e.hp.val = v := by rw [show origin d = e.hi from hd, edge.2.2.1, east]
    obtain ⟨mc, ac⟩ := occurs v c e.lp ec
    obtain ⟨md, ad⟩ := occurs v d e.hp ed
    obtain ⟨p, pe⟩ := List.get_of_mem mc
    obtain ⟨q, qe⟩ := List.get_of_mem md
    have pg : (rowSet v).getD p.val fallback = c := by rw [List.getD_eq_getElem _ _ p.isLt]; exact pe
    have qg : (rowSet v).getD q.val fallback = d := by rw [List.getD_eq_getElem _ _ q.isLt]; exact qe
    simp only [required, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, List.length_map]
    refine ⟨p.val, p.isLt, q.val, q.isLt, ⟨?_, ?_⟩, ?_⟩
    · rw [mapGetD _ _ p.isLt fallback, pg]; exact hc
    · rw [mapGetD _ _ q.isLt fallback, qg]; exact hd
    · change ((rowSet v).map (labelOf v)).getD p.val 0 = ((rowSet v).map (labelOf v)).getD q.val 0
      rw [mapGetD _ _ p.isLt, mapGetD _ _ q.isLt, pg, qg, ac, ad]
      exact h
  have cap (v : ℕ) (hv : v < V) : (labels v).toFinset.card ≤ upper v a.val b.val := by
    have hc := localBound ⟨v, hv⟩ a b
    rw [← src v] at hc
    exact joinChecks_sound hc (labels v) (by simp [labels]) (hn v) (he v)
  let s := (Finset.range V).biUnion (fun v => (labels v).toFinset)
  have hl : Finset.range C.length ⊆ s := by
    intro u hu
    obtain ⟨c, hc, p, hp, vala⟩ := sq.2 u (Finset.mem_range.mp hu)
    let d : Fin C.length := ⟨c, hc⟩
    let q : Fin 3 := ⟨p, (liftedWidth L sh d) ▸ hp⟩
    let v := clauseVar F (origin d) q.val
    obtain ⟨dm, valb⟩ := occurs v d q rfl
    apply Finset.mem_biUnion.mpr
    refine ⟨v, Finset.mem_range.mpr (axes (L.origin d) q), List.mem_toFinset.mpr ?_⟩
    exact List.mem_map.mpr ⟨d, dm, valb.trans vala⟩
  have ha := Finset.card_le_card hl
  have hb : s.card ≤ ((Finset.range V).sum fun v => (labels v).toFinset.card) := Finset.card_biUnion_le
  have hc : ((Finset.range V).sum fun v => (labels v).toFinset.card) ≤
      ((Finset.range V).sum fun v => upper v a.val b.val) :=
    Finset.sum_le_sum (fun v hv => cap v (Finset.mem_range.mp hv))
  simp only [Finset.card_range] at ha
  have orderLen : ord.length = C.length := by simp [ord, extrasLen]; omega
  have orderSrc : ord.map origin = List.range F.length ++ extrasRows F a.val b.val := by
    rw [List.map_append, first, pad]
    rfl
  exact finish L ord fallback allC a b sorted orderLen orderSrc cap (ha.trans (hb.trans hc))

def axisSlots (axes : List ℕ) (v : ℕ) : List ℕ :=
  (List.range axes.length).filter (fun i => axes.getD i 0 == v)

def clip (axes data : List ℕ) (v : ℕ) : List ℕ :=
  (axisSlots axes v).map (fun i => data.getD i 0)

lemma mem_axisSlots {axes : List ℕ} {v i : ℕ} :
    i ∈ axisSlots axes v ↔ i < axes.length ∧ axes.getD i 0 = v := by
  simp [axisSlots]

lemma totalScore_sound {V : ℕ} {ax a s : List ℕ} (size : ax.length = a.length)
    (axes : ∀ i < ax.length, ax.getD i 0 < V)
    (sameAxis : ∀ i j, i < ax.length → j < ax.length →
      a.getD i 0 = a.getD j 0 → ax.getD i 0 = ax.getD j 0)
    (many : ∀ i < a.length, ∃ j < a.length, i ≠ j ∧ a.getD i 0 = a.getD j 0)
    (refin : Refines s a) (score : ℕ → ℕ)
    (use : ∀ v < V, (clip ax a v).toFinset.card ≤ componentScore (clip ax s v) →
      (clip ax a v).toFinset.card ≤ score v) :
    a.toFinset.card ≤ (Finset.range V).sum score := by
  classical
  have lens : ax.length = s.length := size.trans refin.1.symm
  have part (v : ℕ) : Refines (clip ax s v) (clip ax a v) := by
    refine ⟨by simp [clip], fun i j hi hj eq => ?_⟩
    have h0 : i < (axisSlots ax v).length := by simpa [clip] using hi
    have h1 : j < (axisSlots ax v).length := by simpa [clip] using hj
    have m0 := (mem_axisSlots.mp (getMem h0)).1
    have m1 := (mem_axisSlots.mp (getMem h1)).1
    unfold clip at eq ⊢
    rw [mapGetD _ _ h0 0 0, mapGetD _ _ h1 0 0] at eq ⊢
    exact refin.2 _ _ (lens ▸ m0) (lens ▸ m1) eq
  have degree (v : ℕ) : noLoner (clip ax a v) = true := by
    simp only [noLoner, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      bne_iff_ne, beq_iff_eq]
    intro i hi
    have hi' : i < (axisSlots ax v).length := by simpa [clip] using hi
    let r := (axisSlots ax v).getD i 0
    have hr : r < ax.length ∧ ax.getD r 0 = v := mem_axisSlots.mp (getMem hi')
    obtain ⟨u, hu, ne, eq⟩ := many r (size ▸ hr.1)
    have hu' : u < ax.length := size.symm ▸ hu
    have hSlot := mem_axisSlots.mpr ⟨hu', (sameAxis r u hr.1 hu' eq).symm.trans hr.2⟩
    obtain ⟨k, hk⟩ := List.get_of_mem hSlot
    have hk' : (axisSlots ax v).getD k.val 0 = u := by
      rw [List.getD_eq_getElem _ _ k.isLt]; exact hk
    refine ⟨k.val, by simp [clip, k.isLt], fun e => ne ?_, ?_⟩
    · rw [← hk', ← e]
    · unfold clip
      rw [mapGetD _ _ hi' 0 0, mapGetD _ _ k.isLt 0 0, hk']
      exact eq
  let full := (Finset.range V).biUnion (fun v => (clip ax a v).toFinset)
  have cover : a.toFinset ⊆ full := by
    intro u hu
    obtain ⟨i, hi, val⟩ := getD_representative hu
    have hi' : i < ax.length := size.symm ▸ hi
    let v := ax.getD i 0
    apply Finset.mem_biUnion.mpr
    refine ⟨v, Finset.mem_range.mpr (axes i hi'), List.mem_toFinset.mpr ?_⟩
    exact List.mem_map.mpr ⟨i, mem_axisSlots.mpr ⟨hi', rfl⟩, val⟩
  exact (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun v hv => use v (Finset.mem_range.mp hv) (componentScore_sound (part v) (degree v))))

abbrev ChoiceList := List (ℕ × ℕ)

def equalityChoice (a : List ℕ) (xs : ChoiceList) : Prop :=
  ∃ pair ∈ xs, pair.1 < a.length ∧ pair.2 < a.length ∧ a.getD pair.1 0 = a.getD pair.2 0

lemma distinctInitial {s : List ℕ} : Refines (List.range s.length) s := by
  refine ⟨by simp, fun i j hi hj eq => ?_⟩
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, List.getElem_range, List.getElem_range] at eq
  rw [eq]

def slotLit (F : Formula) (orig : List ℕ) (i : ℕ) : ℕ :=
  clauseLit F (orig.getD (i / 3) 0) (i % 3)

def axisVector (F : Formula) (orig : List ℕ) : List ℕ :=
  (List.range (3 * orig.length)).map fun i => slotLit F orig i / 2

def painted (F : Formula) (orig : List ℕ) (pal i : ℕ) : Bool :=
  pal.testBit i != (slotLit F orig i % 2 == 1)

def goodPaint (F : Formula) (orig : List ℕ) (pal : ℕ) : Bool :=
  (List.range orig.length).all fun i =>
    let a := painted F orig pal (3 * i)
    (a != painted F orig pal (3 * i + 1)) || (a != painted F orig pal (3 * i + 2))

def clashChoices (F : Formula) (orig : List ℕ) (pal : ℕ) : ChoiceList :=
  (List.range (3 * orig.length)).flatMap fun i =>
    ((List.range (3 * orig.length)).filter (fun j =>
      (decide (i < j) && (slotLit F orig i / 2 == slotLit F orig j / 2)) &&
        (pal.testBit i != pal.testBit j))).map (fun j => (i, j))

def edgeChoices (orig : List ℕ) (e : Edge) : ChoiceList :=
  ((List.range orig.length).filter (fun i => orig.getD i 0 == e.lo)).flatMap fun i =>
    ((List.range orig.length).filter (fun j => orig.getD j 0 == e.hi)).map
      (fun j => (3 * i + e.lp.val, 3 * j + e.hp.val))

structure Raster (C F : Formula) (f : ℕ → ℕ) where
  lift : Lift C F f
  shape : Shape F
  order : List (Fin C.length)
  covered : ∀ c : Fin C.length, c ∈ order
  backup : Fin C.length

def Raster.orig {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f) : List ℕ :=
  R.order.map fun c => (R.lift.origin c).val

def Raster.atSlot {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f) (i : ℕ) : Occ C :=
  (R.order.getD (i / 3) R.backup, ⟨i % 3, Nat.mod_lt _ (by decide)⟩)

def Raster.aliases {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f) : List ℕ :=
  (List.range (3 * R.order.length)).map fun i => localVar (R.atSlot i)

lemma Raster.orig_len {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f) :
    R.orig.length = R.order.length := by simp [Raster.orig]

lemma Raster.aliases_len {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f) :
    R.aliases.length = 3 * R.order.length := by simp [Raster.aliases]

lemma Raster.read {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f) {i : ℕ}
    (hi : i < 3 * R.order.length) : R.aliases.getD i 0 = localVar (R.atSlot i) := by
  unfold Raster.aliases
  rw [mapGetD _ _ (by simpa using hi) 0 0, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_range]

lemma Raster.dest {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f) {i : ℕ}
    (hi : i < 3 * R.order.length) :
    R.orig.getD (i / 3) 0 = (R.lift.origin (R.atSlot i).1).val := by
  have h : i / 3 < R.order.length := by omega
  exact mapGetD R.order (fun c => (R.lift.origin c).val) h R.backup 0

lemma Raster.encode {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f) (p : Occ C) :
    ∃ i, i < 3 * R.order.length ∧ R.atSlot i = p := by
  obtain ⟨j, hj⟩ := List.get_of_mem (R.covered p.1)
  have hp := p.2.isLt
  have hj' := j.isLt
  refine ⟨3 * j.val + p.2.val, by omega, Prod.ext ?_ (Fin.ext (by change _ % 3 = _; omega))⟩
  change R.order.getD ((3 * j.val + p.2.val) / 3) R.backup = p.1
  rw [show (3 * j.val + p.2.val) / 3 = j.val by omega, List.getD_eq_getElem _ _ j.isLt]
  exact hj

lemma Raster.slotAxis {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f) {i : ℕ}
    (hi : i < 3 * R.order.length) : slotLit F R.orig i / 2 = f (R.aliases.getD i 0) / 2 := by
  rw [R.read hi, liftedVar R.lift R.shape]
  simp only [slotLit, R.dest hi, Raster.atSlot, clauseVar]

lemma Raster.axisRead {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f) {i : ℕ}
    (hi : i < 3 * R.order.length) :
    (axisVector F R.orig).getD i 0 = slotLit F R.orig i / 2 := by
  have hb : i < (List.range (3 * R.orig.length)).length := by simpa [R.orig_len] using hi
  unfold axisVector
  rw [mapGetD _ _ hb 0 0, List.getD_eq_getElem _ _ hb, List.getElem_range]

lemma Raster.capacity {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f) {V : ℕ}
    (axes : ∀ (d : Fin F.length) (p : Fin 3), clauseVar F d.val p.val < V)
    (bad : Unsat C) (minC : Minimal C) (sq : square C) (score : List ℕ → ℕ → ℕ)
    (localScore : ∀ s v, v < V →
      (clip (axisVector F R.orig) R.aliases v).toFinset.card ≤ componentScore (clip (axisVector F R.orig) s v) →
      (clip (axisVector F R.orig) R.aliases v).toFinset.card ≤ score s v) :
    C.length ≤ R.aliases.toFinset.card ∧
      ∀ s, Refines s R.aliases → R.aliases.toFinset.card ≤ (Finset.range V).sum (score s) := by
  constructor
  · have inc : Finset.range C.length ⊆ R.aliases.toFinset := by
      intro u hu
      obtain ⟨c, hc, p, hp, eq⟩ := sq.2 u (Finset.mem_range.mp hu)
      let d : Fin C.length := ⟨c, hc⟩
      let q : Fin 3 := ⟨p, (liftedWidth R.lift R.shape d) ▸ hp⟩
      obtain ⟨i, hi, he⟩ := R.encode (d, q)
      have ha : i < R.aliases.length := by simpa [R.aliases_len] using hi
      have e : R.aliases.getD i 0 = u := by rw [R.read hi, he]; exact eq
      exact e ▸ getD_occurs ha
    simpa using Finset.card_le_card inc
  · intro s hs
    have lenAx : (axisVector F R.orig).length = 3 * R.order.length := by simp [axisVector, R.orig_len]
    refine totalScore_sound (lenAx.trans R.aliases_len.symm) ?_ ?_ ?_ hs (score s) (localScore s)
    · intro i hi
      have h : i < 3 * R.order.length := lenAx ▸ hi
      rw [R.axisRead h]
      simpa only [slotLit, R.dest h, Raster.atSlot, clauseVar] using
        axes (R.lift.origin (R.atSlot i).1) (R.atSlot i).2
    · intro i j hi hj eq
      have p : i < 3 * R.order.length := lenAx ▸ hi
      have q : j < 3 * R.order.length := lenAx ▸ hj
      rw [R.axisRead p, R.axisRead q, R.slotAxis p, R.slotAxis q, eq]
    · intro i hi
      have ha : i < 3 * R.order.length := R.aliases_len ▸ hi
      obtain ⟨q, hn, he⟩ := degreeTwo R.lift R.shape bad minC (R.atSlot i)
      obtain ⟨j, hj, eq⟩ := R.encode q
      exact ⟨j, R.aliases_len.symm ▸ hj,
        fun e => hn (congrArg Prod.fst (eq.symm.trans (congrArg R.atSlot e.symm))),
        by rw [R.read ha, R.read hj, eq]; exact he.symm⟩

lemma Raster.packed {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f) (i : ℕ) (p : Fin 3) :
    R.atSlot (3 * i + p.val) = (R.order.getD i R.backup, p) := by
  have h := p.isLt
  have ha : (3 * i + p.val) / 3 = i := by omega
  have hb : (3 * i + p.val) % 3 = p.val := by omega
  exact Prod.ext (by simp only [Raster.atSlot, ha]) (Fin.ext (by simpa only [Raster.atSlot] using hb))

lemma Raster.edgeConflicts {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f)
    (bad : Unsat C) {rk : Rank} {e : Edge} (test : ValidEdge F rk e) :
    equalityChoice R.aliases (edgeChoices R.orig e) := by
  obtain ⟨c, d, hc, hd, same⟩ := sharing R.lift R.shape bad e test
  obtain ⟨i, hi⟩ := List.get_of_mem (R.covered c)
  obtain ⟨j, hj⟩ := List.get_of_mem (R.covered d)
  let x := 3 * i.val + e.lp.val
  let y := 3 * j.val + e.hp.val
  have hx : x < 3 * R.order.length := by have := i.isLt; have := e.lp.isLt; dsimp [x]; omega
  have hy : y < 3 * R.order.length := by have := j.isLt; have := e.hp.isLt; dsimp [y]; omega
  have hi' : R.order.getD i.val R.backup = c := by rw [List.getD_eq_getElem _ _ i.isLt]; exact hi
  have hj' : R.order.getD j.val R.backup = d := by rw [List.getD_eq_getElem _ _ j.isLt]; exact hj
  have locL : R.orig.getD i.val 0 = e.lo := by
    unfold Raster.orig
    rw [mapGetD _ _ i.isLt R.backup 0, hi']
    exact hc
  have locR : R.orig.getD j.val 0 = e.hi := by
    unfold Raster.orig
    rw [mapGetD _ _ j.isLt R.backup 0, hj']
    exact hd
  refine ⟨(x, y), ?_, R.aliases_len.symm ▸ hx, R.aliases_len.symm ▸ hy, ?_⟩
  · apply List.mem_flatMap.mpr
    exact ⟨i.val, List.mem_filter.mpr ⟨List.mem_range.mpr (R.orig_len.symm ▸ i.isLt),
        beq_iff_eq.mpr locL⟩,
      List.mem_map.mpr ⟨j.val, List.mem_filter.mpr ⟨List.mem_range.mpr (R.orig_len.symm ▸ j.isLt),
        beq_iff_eq.mpr locR⟩, rfl⟩⟩
  · rw [R.read hx, R.read hy, show x = 3 * i.val + e.lp.val from rfl,
      show y = 3 * j.val + e.hp.val from rfl, R.packed, R.packed, hi', hj']
    exact same

lemma Raster.mappedLiteral {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f) {i : ℕ}
    (hi : i < 3 * R.order.length) :
    image f (clauseLit C (R.atSlot i).1.val (R.atSlot i).2.val) = slotLit F R.orig i := by
  let c := (R.atSlot i).1
  let j := (R.atSlot i).2.val
  have h : j < (C.getD c.val []).length := by
    rw [liftedWidth R.lift R.shape]; exact (R.atSlot i).2.isLt
  have hp := congrArg (fun z : List ℕ => z.getD j 0) (R.lift.agree c)
  change ((C.getD c.val []).map (image f)).getD j 0 = _ at hp
  rw [mapGetD _ _ h 0 0] at hp
  simpa only [c, j, slotLit, R.dest hi, Raster.atSlot, clauseLit] using hp

lemma mem_clashes {F : Formula} {orig : List ℕ} {p i j : ℕ}
    (hi : i < 3 * orig.length) (hj : j < 3 * orig.length) (lt : i < j)
    (same : slotLit F orig i / 2 = slotLit F orig j / 2) (ne : p.testBit i ≠ p.testBit j) :
    (i, j) ∈ clashChoices F orig p := by
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj, ?_⟩, rfl⟩⟩
  simp [lt, same, ne]

lemma Raster.paintConflicts {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f)
    (bad : Unsat C) {paint : ℕ} (hp : goodPaint F R.orig paint = true) :
    equalityChoice R.aliases (clashChoices F R.orig paint) := by
  classical
  by_contra no
  have coherent (i j : ℕ) (hi : i < R.aliases.length) (hj : j < R.aliases.length)
      (he : R.aliases.getD i 0 = R.aliases.getD j 0) : paint.testBit i = paint.testBit j := by
    by_contra b
    have h0 : i < 3 * R.order.length := R.aliases_len ▸ hi
    have h1 : j < 3 * R.order.length := R.aliases_len ▸ hj
    have axis : slotLit F R.orig i / 2 = slotLit F R.orig j / 2 := by rw [R.slotAxis h0, R.slotAxis h1, he]
    rcases lt_trichotomy i j with o | e | o
    · exact no ⟨(i, j), mem_clashes (R.orig_len.symm ▸ h0) (R.orig_len.symm ▸ h1) o axis b, hi, hj, he⟩
    · exact b (congrArg paint.testBit e)
    · exact no ⟨(j, i), mem_clashes (R.orig_len.symm ▸ h1) (R.orig_len.symm ▸ h0) o axis.symm (Ne.symm b), hj, hi, he.symm⟩
  let A (u : ℕ) := paint.testBit (R.aliases.idxOf u) != (f u % 2 == 1)
  have atPaint (i : ℕ) (hi : i < 3 * R.order.length) :
      lit A (clauseLit C (R.atSlot i).1.val (R.atSlot i).2.val) = painted F R.orig paint i := by
    let l := clauseLit C (R.atSlot i).1.val (R.atSlot i).2.val
    have ha : i < R.aliases.length := R.aliases_len.symm ▸ hi
    have hu : R.aliases.getD i 0 ∈ R.aliases := List.mem_toFinset.mp (getD_occurs ha)
    have idlt := List.idxOf_lt_length_of_mem hu
    have he : R.aliases.getD (R.aliases.idxOf (R.aliases.getD i 0)) 0 = R.aliases.getD i 0 := by
      rw [List.getD_eq_getElem _ _ idlt]
      exact List.getElem_idxOf _
    have b := coherent _ i idlt ha he
    have eq : R.aliases.getD i 0 = l / 2 := R.read hi
    change lit A l = _
    calc
      lit A l = lit (pull (fun _ => paint.testBit i) f) l := by
        simp only [lit, A, pull, ← eq, b]
      _ = lit (fun _ => paint.testBit i) (image f l) := image_lit _ _ _
      _ = _ := by rw [show image f l = slotLit F R.orig i from R.mappedLiteral hi]; rfl
  apply bad
  refine ⟨A, fun c hc => ?_⟩
  let d : Fin C.length := ⟨c, hc⟩
  obtain ⟨j, hj⟩ := List.get_of_mem (R.covered d)
  have jj : R.order.getD j.val R.backup = d := by rw [List.getD_eq_getElem _ _ j.isLt]; exact hj
  have bitEq (p : Fin 3) :
      lit A (clauseLit C c p.val) = painted F R.orig paint (3 * j.val + p.val) := by
    have h := j.isLt
    have q := p.isLt
    have hz := atPaint (3 * j.val + p.val) (by omega)
    simpa only [R.packed, jj] using hz
  have hb := List.all_eq_true.mp hp j.val (List.mem_range.mpr (R.orig_len.symm ▸ j.isLt))
  have h0 (p : Fin 3) : p.val < (C.getD c []).length := by
    rw [liftedWidth R.lift R.shape d]; exact p.isLt
  have both := Bool.or_eq_true_iff.mp hb
  change (painted F R.orig paint (3 * j.val) != painted F R.orig paint (3 * j.val + 1)) = true ∨
    (painted F R.orig paint (3 * j.val) != painted F R.orig paint (3 * j.val + 2)) = true at both
  rcases both with e | e
  · refine ⟨0, h0 0, 1, h0 1, ?_⟩
    intro same
    exact (bne_iff_ne.mp e) ((bitEq 0).symm.trans (same.trans (bitEq 1)))
  · refine ⟨0, h0 0, 2, h0 2, ?_⟩
    intro same
    exact (bne_iff_ne.mp e) ((bitEq 0).symm.trans (same.trans (bitEq 2)))

def insertChoice (part : ChoiceList) : List ChoiceList → List ChoiceList
  | [] => [part]
  | x :: tail =>
    if part.length ≤ x.length then part :: x :: tail else x :: insertChoice part tail

def sortChoices : List ChoiceList → List ChoiceList
  | [] => []
  | x :: tail => insertChoice x (sortChoices tail)

lemma mem_insertChoice {p q : ChoiceList} (xs : List ChoiceList) :
    p ∈ insertChoice q xs ↔ p = q ∨ p ∈ xs := by
  induction xs with
  | nil => simp [insertChoice]
  | cons x tail ih =>
    by_cases h : q.length ≤ x.length
    · simp [insertChoice, h]
    · simp only [insertChoice, ite_eq_right h, List.mem_cons, ih]
      tauto

lemma mem_sortChoices {p : ChoiceList} (xs : List ChoiceList) : p ∈ sortChoices xs ↔ p ∈ xs := by
  induction xs with
  | nil => simp [sortChoices]
  | cons x tail ih => simp only [sortChoices, mem_insertChoice, ih, List.mem_cons]

def orderedChoices (F : Formula) (E : List Edge) (order : List ℕ) (paints : List ℕ) : List ChoiceList :=
  sortChoices (E.map (edgeChoices order) ++ paints.map (clashChoices F order))

lemma mem_orderedChoices {F : Formula} {E : List Edge} {order paints : List ℕ} {p : ChoiceList}
    (h : p ∈ orderedChoices F E order paints) :
    p ∈ E.map (edgeChoices order) ++ paints.map (clashChoices F order) :=
  (mem_sortChoices _).mp h

lemma Raster.aliasBelow {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f) (v : ℕ) :
    (clip (axisVector F R.orig) R.aliases v).toFinset ⊆ (aliasTable R.lift R.order v).toFinset := by
  intro x hx
  obtain ⟨i, hi, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  obtain ⟨hi', axis⟩ := mem_axisSlots.mp hi
  have h : i < 3 * R.order.length := by simpa [axisVector, R.orig_len] using hi'
  let c := (R.atSlot i).1
  let p := (R.atSlot i).2
  have pToV : clauseVar F (R.lift.origin c).val p.val = v := by
    rw [R.axisRead h] at axis
    simpa only [c, p, Raster.atSlot, clauseVar, slotLit, R.dest h] using axis
  have hxv : hasAxis F (R.lift.origin c).val v := ⟨p, pToV⟩
  have eq : axisPos F (R.lift.origin c).val v = p :=
    (R.shape (R.lift.origin c)).2 _ _ ((axisPos_valid hxv).trans pToV.symm)
  apply List.mem_toFinset.mpr
  exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨R.covered c, decide_eq_true hxv⟩,
    by rw [eq, ← R.read h]; exact he⟩

def focusScore (axes : List ℕ) (upper : ℕ → ℕ) (focus state : List ℕ) (v : ℕ) : ℕ :=
  if v ∈ focus then min (upper v) (componentScore (clip axes state v)) else upper v

lemma fiberCount (s : List ℕ) (v : ℕ) : (fibers s v).card = s.count v := by
  let ids := List.finRange s.length
  have hs : ids.toFinset = (Finset.univ : Finset (Fin s.length)) := by
    ext j
    simp [ids]
  have nd : ids.Nodup := List.nodup_finRange _
  unfold fibers
  rw [← hs, nd.card_eq_countP]
  have mapped : ids.map (fun i => s[i.val]) = s := by
    rw [show ids.map (fun i => s[i.val]) = List.ofFn (fun i : Fin s.length => s[i.val]) by
      rw [List.ofFn_eq_map]]
    exact List.ofFn_get s
  conv_rhs => rw [← mapped]
  simp only [List.count, List.countP_map]
  apply congrArg (fun test => ids.countP test)
  funext i
  by_cases h : s[i.val] = v <;> simp [h]

def quickScore (s : List ℕ) : ℕ :=
  let uniq := s.dedup
  let mult := uniq.countP (fun v => decide (2 ≤ s.count v))
  mult + (uniq.length - mult) / 2

lemma quickScore_eq (s : List ℕ) : quickScore s = componentScore s := by
  have hb : (bigGroups s).card = s.dedup.countP (fun v => decide (2 ≤ s.count v)) := by
    unfold bigGroups
    rw [← List.toFinset_dedup (l := s), (List.nodup_dedup s).card_eq_countP]
    simp only [fiberCount]
  have hs : (smallGroups s).card = s.dedup.length - (bigGroups s).card := by
    unfold smallGroups
    have sub : bigGroups s ⊆ s.toFinset := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset sub, List.card_toFinset]
  simp only [quickScore, componentScore, hs, hb]


abbrev ScorePlan := ℕ × List (ℕ × ℕ × List ℕ)
abbrev PaintPlan := ScorePlan × List ChoiceList

def scorePlan (V : ℕ) (ax : List ℕ) (upper : ℕ → ℕ) (focus : List ℕ) : ScorePlan :=
  ((Finset.range V).sum (fun v => if v ∈ focus then 0 else upper v),
    ((List.range V).filter (fun v => decide (v ∈ focus))).map (fun v => (v, upper v, axisSlots ax v)))

def runPlan (p : ScorePlan) (s : List ℕ) : ℕ :=
  p.1 + (p.2.map (fun q => min q.2.1 (quickScore (q.2.2.map (fun i => s.getD i 0))))).sum

lemma runPlan_eq (V : ℕ) (ax : List ℕ) (upper : ℕ → ℕ) (focus s : List ℕ) :
    runPlan (scorePlan V ax upper focus) s = (Finset.range V).sum (focusScore ax upper focus s) := by
  let b (v : ℕ) := (v, upper v, axisSlots ax v)
  let g (d : ℕ × ℕ × List ℕ) := min d.2.1 (quickScore (d.2.2.map fun i => s.getD i 0))
  have he : (((List.range V).filter (fun v => decide (v ∈ focus))).map b).toFinset =
      ((Finset.range V).filter (fun v => v ∈ focus)).image b := by
    ext x
    simp [List.mem_range]
  have hn : (((List.range V).filter (fun v => decide (v ∈ focus))).map b).Nodup :=
    ((List.nodup_range (n := V)).filter _).map (fun _ _ e => congrArg Prod.fst e)
  change (Finset.range V).sum (fun v => if v ∈ focus then 0 else upper v) +
    ((((List.range V).filter (fun v => decide (v ∈ focus))).map b).map g).sum = _
  rw [← List.sum_toFinset g hn, he, Finset.sum_image (fun _ _ _ _ eq => congrArg Prod.fst eq)]
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases k : v ∈ focus <;> simp [k, b, focusScore, clip, quickScore_eq]



def clauseTrue (A : ℕ → Bool) (C : List ℕ) : Prop := ∃ l ∈ C, lit A l = true

def flip (l : ℕ) : ℕ := 2 * (l / 2) + (1 - l % 2)

lemma flip_sound (A : ℕ → Bool) (l : ℕ) : lit A (flip l) = !(lit A l) := by
  have p : (flip l) / 2 = l / 2 := by unfold flip; omega
  have q : (flip l) % 2 = 1 - l % 2 := by unfold flip; omega
  have r : l % 2 = 0 ∨ l % 2 = 1 := by omega
  unfold lit
  rw [p, q]
  rcases r with h | h <;> rw [h] <;> cases A (l / 2) <;> decide

def toCnf (F : Formula) (skip : Option ℕ) : Formula :=
  ((List.range F.length).filter (fun c => some c != skip)).flatMap
    (fun c => let C := F.getD c []; [C, C.map flip])

lemma toCnf_sound {F : Formula} {skip : Option ℕ} (A : ℕ → Bool)
    (h : ∀ c : ℕ, c < F.length → some c ≠ skip → good F A c) :
    ∀ C ∈ toCnf F skip, clauseTrue A C := by
  intro C hc
  obtain ⟨i, hm, hm'⟩ := List.mem_flatMap.mp hc
  obtain ⟨hbound, hskip⟩ := List.mem_filter.mp hm
  obtain ⟨p, hp, q, hq, hne⟩ := h i (List.mem_range.mp hbound) (by simpa using hskip)
  let R := F.getD i []
  let l := R.getD p 0
  let r := R.getD q 0
  have L : l ∈ R := getMem hp
  have P : r ∈ R := getMem hq
  change lit A l ≠ lit A r at hne
  have htf : clauseTrue A R ∧ clauseTrue A (R.map flip) := by
    cases e : lit A l <;> cases f : lit A r
    · exact (hne (e.trans f.symm)).elim
    · exact ⟨⟨r, P, f⟩, ⟨flip l, List.mem_map.mpr ⟨l, L, rfl⟩, by rw [flip_sound, e]; rfl⟩⟩
    · exact ⟨⟨l, L, e⟩, ⟨flip r, List.mem_map.mpr ⟨r, P, rfl⟩, by rw [flip_sound, f]; rfl⟩⟩
    · exact (hne (e.trans f.symm)).elim
  change C ∈ [R, R.map flip] at hm'
  rcases List.mem_cons.mp hm' with he | he
  · rw [he]
    exact htf.1
  · rw [List.mem_singleton.mp he]
    exact htf.2

def residual (falseLits C : List ℕ) : List ℕ :=
  C.filter (fun l => !falseLits.contains l)

def checkChain (db : Formula) (falseLits : List ℕ) : List ℕ → Bool
  | [] => false
  | i :: is =>
    if i < db.length then
      match residual falseLits (db.getD i []) with
      | [] => true
      | [l] => checkChain db (flip l :: falseLits) is
      | _ => false
    else false

lemma checkChain_sound (A : ℕ → Bool) (db : Formula) (hs : ∀ C ∈ db, clauseTrue A C)
    (F : List ℕ) (hF : ∀ l ∈ F, lit A l = false) (is : List ℕ)
    (hc : checkChain db F is = true) : False := by
  induction is generalizing F with
  | nil => contradiction
  | cons i is ih =>
    by_cases hi : i < db.length
    · have hm : db.getD i [] ∈ db := by
        rw [List.getD_eq_getElem _ _ hi]
        exact List.getElem_mem hi
      obtain ⟨l, hl, ht⟩ := hs _ hm
      have hf : l ∉ F := by
        intro h
        exact Bool.false_ne_true ((hF l h).symm.trans ht)
      have hkeep : l ∈ residual F (db.getD i []) := by
        exact List.mem_filter.mpr ⟨hl, by simp [hf]⟩
      simp only [checkChain, ite_eq_left hi] at hc
      cases e : residual F (db.getD i []) with
      | nil =>
        rw [e] at hkeep
        exact List.not_mem_nil hkeep
      | cons a tail =>
        cases tail with
        | nil =>
          rw [e] at hkeep hc
          have hEq := List.mem_singleton.mp hkeep
          have hfalse : lit A (flip a) = false := by rw [flip_sound, ← hEq, ht]; rfl
          refine ih _ (fun w hw => ?_) hc
          rcases List.mem_cons.mp hw with e' | h'
          · exact e' ▸ hfalse
          · exact hF w h'
        | cons b rest => rw [e] at hc; contradiction
    · simp [checkChain, hi] at hc

abbrev Step := List ℕ × List ℕ

def verify (db : Formula) : List Step → Bool
  | [] => false
  | (C, is) :: rest => checkChain db C is && (C.isEmpty || verify (db ++ [C]) rest)

lemma verify_sound (A : ℕ → Bool) (db : Formula) (hs : ∀ C ∈ db, clauseTrue A C)
    (ps : List Step) (hv : verify db ps = true) : False := by
  induction ps generalizing db with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨C, is⟩ := p
    obtain ⟨hchain, hrest⟩ := Bool.and_eq_true_iff.mp hv
    have hnew : clauseTrue A C := by
      by_contra h
      refine checkChain_sound A db hs C (fun l hl => ?_) is hchain
      cases e : lit A l
      · rfl
      · exact (h ⟨l, hl, e⟩).elim
    rcases Bool.or_eq_true_iff.mp hrest with h | h
    · obtain ⟨l, hl, _⟩ := hnew
      have he : C = [] := by simpa using h
      rw [he] at hl
      exact List.not_mem_nil hl
    · apply ih _ _ h
      intro D hd
      rcases List.mem_append.mp hd with hn | hn
      · exact hs D hn
      · rw [List.mem_singleton.mp hn]
        exact hnew

lemma noExcept {F : Formula} {skip : Option ℕ} {ps : List Step} (h : verify (toCnf F skip) ps = true) :
    ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → some c ≠ skip → good F A c := by
  rintro ⟨A, hA⟩
  exact verify_sound A _ (toCnf_sound A hA) ps h

lemma noAssignment {F : Formula} {ps : List Step} (h : verify (toCnf F none) ps = true) :
    ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → good F A c := by
  rintro ⟨A, hA⟩
  exact noExcept h ⟨A, fun c hc _ => hA c hc⟩

def extendDb (db : Formula) (ps : List Step) : Formula := db ++ ps.map Prod.fst

def checkBlock (db : Formula) : List Step → Bool
  | [] => true
  | (C, ids) :: rest => checkChain db C ids && checkBlock (db ++ [C]) rest

lemma block_sound (A : ℕ → Bool) (db : Formula) (ps : List Step)
    (hc : checkBlock db ps = true) (h : ∀ C ∈ db, clauseTrue A C) :
    ∀ C ∈ extendDb db ps, clauseTrue A C := by
  induction ps generalizing db with
  | nil => simpa [extendDb] using h
  | cons s ps ih =>
    obtain ⟨D, inds⟩ := s
    obtain ⟨hchain, hrest⟩ := Bool.and_eq_true_iff.mp hc
    have hd : clauseTrue A D := by
      by_contra no
      refine checkChain_sound A db h D (fun l hl => ?_) inds hchain
      cases e : lit A l
      · rfl
      · exact (no ⟨l, hl, e⟩).elim
    have hnext : ∀ R ∈ db ++ [D], clauseTrue A R := by
      intro R hr
      rcases List.mem_append.mp hr with hr | hr
      · exact h R hr
      · rw [List.mem_singleton.mp hr]
        exact hd
    simpa only [extendDb, List.map_cons, List.append_assoc, List.singleton_append]
      using ih (db ++ [D]) hrest hnext

lemma empty_false {A : ℕ → Bool} (h : clauseTrue A []) : False := by
  obtain ⟨l, hl, _⟩ := h
  exact List.not_mem_nil hl


structure CoreCut where
  rows : List ℕ
  names : List ℕ
  key : ℕ

abbrev CoreBook := List (Formula × List Step)

def coreIndex (r : CoreCut) (i : ℕ) : ℕ := 3 * r.rows.getD (i / 3) 0 + i % 3

def coreFormula (F : Formula) (orig : List ℕ) (r : CoreCut) : Formula :=
  (List.range r.rows.length).map fun j =>
    (List.range 3).map fun p => 2 * r.names.getD (3 * j + p) 0 + slotLit F orig (coreIndex r (3 * j + p)) % 2

def validateBook (bk : CoreBook) : Bool :=
  bk.all fun p => verify (toCnf p.1 none) p.2

def validateCore (F : Formula) (orig : List ℕ) (bk : CoreBook) (c : CoreCut) : Bool :=
  (decide (c.rows.length < orig.length) && decide (c.names.length = 3 * c.rows.length)) &&
  (c.rows.all (fun j => decide (j < orig.length)) &&
    (decide (c.key < bk.length) && decide (coreFormula F orig c = (bk.getD c.key ([], [])).1)))

def coreApplies (state : List ℕ) (cut : CoreCut) : Bool :=
  (List.range cut.names.length).all fun i =>
    state.getD (coreIndex cut (cut.names.idxOf (cut.names.getD i 0))) 0 ==
      state.getD (coreIndex cut i) 0

lemma coreFormula_len (F : Formula) (orig : List ℕ) (r : CoreCut) :
    (coreFormula F orig r).length = r.rows.length := by simp [coreFormula]

lemma coreFormula_row (F : Formula) (orig : List ℕ) (r : CoreCut) {j : ℕ} (hj : j < r.rows.length) :
    (coreFormula F orig r).getD j [] = (List.range 3).map (fun p =>
      2 * r.names.getD (3 * j + p) 0 + slotLit F orig (coreIndex r (3 * j + p)) % 2) := by
  have h : j < (List.range r.rows.length).length := by simpa using hj
  unfold coreFormula
  rw [mapGetD _ _ h 0 [], List.getD_eq_getElem _ _ h, List.getElem_range]

lemma coreFormula_read (F : Formula) (orig : List ℕ) (r : CoreCut) {j p : ℕ}
    (hj : j < r.rows.length) (hp : p < 3) :
    ((coreFormula F orig r).getD j []).getD p 0 =
      2 * r.names.getD (3 * j + p) 0 + slotLit F orig (coreIndex r (3 * j + p)) % 2 := by
  have hh : p < (List.range 3).length := by simpa using hp
  rw [coreFormula_row F orig r hj, mapGetD _ _ hh 0 0, List.getD_eq_getElem _ _ hh, List.getElem_range]

lemma coreIndexRow (r : CoreCut) (j : ℕ) (p : Fin 3) :
    coreIndex r (3 * j + p.val) = 3 * r.rows.getD j 0 + p.val := by
  have h := p.isLt
  simp only [coreIndex, show (3 * j + p.val) / 3 = j by omega, show (3 * j + p.val) % 3 = p.val by omega]

lemma coreCut_sound {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f)
    (minC : Minimal C) (total : R.order.length = C.length) {bk : CoreBook}
    (book : validateBook bk = true) {r : CoreCut}
    (ok : validateCore F R.orig bk r = true) {s : List ℕ}
    (refineBy : Refines s R.aliases) (ap : coreApplies s r = true) : False := by
  classical
  obtain ⟨⟨small, count⟩, rows, entry, agrees⟩ := (show
      (decide (r.rows.length < R.orig.length) = true ∧ decide (r.names.length = 3 * r.rows.length) = true) ∧
      r.rows.all (fun j => decide (j < R.orig.length)) = true ∧
      decide (r.key < bk.length) = true ∧
      decide (coreFormula F R.orig r = (bk.getD r.key ([], [])).1) = true from by
    simpa only [validateCore, Bool.and_eq_true] using ok)
  have fewer := of_decide_eq_true small
  have nn := of_decide_eq_true count
  have rkey := of_decide_eq_true entry
  have coreEq := of_decide_eq_true agrees
  have inBook : bk.getD r.key ([], []) ∈ bk := by
    rw [List.getD_eq_getElem _ _ rkey]
    exact List.getElem_mem rkey
  have no : Unsat (coreFormula F R.orig r) := by
    rw [coreEq]
    exact noAssignment (List.all_eq_true.mp book _ inBook)
  let hit (i : ℕ) := R.order.getD i R.backup
  let used := (r.rows.map hit).toFinset
  have less : used.card < C.length := by
    have a : used.card ≤ r.rows.length := by simpa [used] using List.toFinset_card_le (r.rows.map hit)
    have b : r.rows.length < C.length := (R.orig_len.trans total) ▸ fewer
    exact a.trans_lt b
  have missing : ∃ c : Fin C.length, c ∉ used := by
    by_contra! hh
    rw [Finset.eq_univ_of_forall hh, Finset.card_univ, Fintype.card_fin] at less
    exact (Nat.lt_irrefl _ less)
  obtain ⟨omitted, hm⟩ := missing
  obtain ⟨A, hA⟩ := minC omitted.val omitted.isLt
  let actual (v : ℕ) := R.aliases.getD (coreIndex r (r.names.idxOf v)) 0
  let B (v : ℕ) := A (actual v) != (f (actual v) % 2 == 1)
  have srcBound (i : ℕ) (hi : i < r.names.length) : coreIndex r i < 3 * R.order.length := by
    have hj : i / 3 < r.rows.length := by omega
    have mem := List.mem_toFinset.mp (getD_occurs hj)
    have h := of_decide_eq_true (List.all_eq_true.mp rows _ mem)
    rw [R.orig_len] at h
    unfold coreIndex
    omega
  have value (i : ℕ) (hi : i < r.names.length) : actual (r.names.getD i 0) = R.aliases.getD (coreIndex r i) 0 := by
    have hval : r.names.getD i 0 ∈ r.names := List.mem_toFinset.mp (getD_occurs hi)
    have hix := List.idxOf_lt_length_of_mem hval
    have len : s.length = 3 * R.order.length := refineBy.1.trans R.aliases_len
    have eq := beq_iff_eq.mp (List.all_eq_true.mp ap i (List.mem_range.mpr hi))
    exact refineBy.2 _ _ (len.symm ▸ srcBound _ hix) (len.symm ▸ srcBound _ hi) eq
  apply no
  refine ⟨B, fun j hj => ?_⟩
  have inRange : j < r.rows.length := (coreFormula_len F R.orig r) ▸ hj
  let i := r.rows.getD j 0
  let c := hit i
  have hitMem : c ∈ used := List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨i, List.mem_toFinset.mp (getD_occurs inRange), rfl⟩)
  have cn : c.val ≠ omitted.val := fun eq => hm (Fin.ext eq ▸ hitMem)
  obtain ⟨p, hp, q, hq, he⟩ := hA c.val c.isLt cn
  have rwlen : (C.getD c.val []).length = 3 := liftedWidth R.lift R.shape c
  have newLen : ((coreFormula F R.orig r).getD j []).length = 3 := by
    rw [coreFormula_row F R.orig r inRange]
    simp
  have point (p : Fin 3) :
      lit B (clauseLit (coreFormula F R.orig r) j p.val) = lit A (clauseLit C c.val p.val) := by
    let k := 3 * j + p.val
    have hk : k < r.names.length := by have := p.isLt; dsimp [k]; omega
    let t := coreIndex r k
    have ht : t < 3 * R.order.length := srcBound k hk
    have spot : R.atSlot t = (c, p) := by
      change R.atSlot (coreIndex r (3 * j + p.val)) = (c, p)
      rw [coreIndexRow, R.packed]
    have var : actual (r.names.getD k 0) = clauseVar C c.val p.val := by
      rw [value k hk, R.read ht, spot]
      rfl
    have src : image f (clauseLit C c.val p.val) = slotLit F R.orig t := by
      simpa only [spot] using R.mappedLiteral ht
    have v : clauseLit (coreFormula F R.orig r) j p.val =
        2 * r.names.getD k 0 + slotLit F R.orig t % 2 :=
      coreFormula_read F R.orig r inRange p.isLt
    let u := clauseVar C c.val p.val
    let D (_ : ℕ) := A u != (f u % 2 == 1)
    have hVar : (2 * r.names.getD k 0 + slotLit F R.orig t % 2) / 2 = r.names.getD k 0 := by omega
    have hSign : (2 * r.names.getD k 0 + slotLit F R.orig t % 2) % 2 = slotLit F R.orig t % 2 := by omega
    calc
      lit B (clauseLit (coreFormula F R.orig r) j p.val) = lit D (slotLit F R.orig t) := by
        rw [v]
        simp only [lit, hVar, hSign, B, var, D, u]
      _ = lit (pull D f) (clauseLit C c.val p.val) := by
        rw [← src]
        exact (image_lit D f _).symm
      _ = lit A (clauseLit C c.val p.val) := by
        have eq : (D (f u / 2) != (f u % 2 == 1)) = A u := by
          unfold D
          cases A u <;> cases (f u % 2 == 1) <;> decide
        change ((D (f u / 2) != (f u % 2 == 1)) != (clauseLit C c.val p.val % 2 == 1)) =
          (A u != (clauseLit C c.val p.val % 2 == 1))
        rw [eq]
  let p' : Fin 3 := ⟨p, rwlen ▸ hp⟩
  let q' : Fin 3 := ⟨q, rwlen ▸ hq⟩
  refine ⟨p, newLen.symm ▸ p'.isLt, q, newLen.symm ▸ q'.isLt, ?_⟩
  change lit B (clauseLit (coreFormula F R.orig r) j p'.val) ≠
    lit B (clauseLit (coreFormula F R.orig r) j q'.val)
  rw [point p', point q']
  exact he

def coreChoices (r : CoreCut) : ChoiceList :=
  ((List.range r.names.length).filter (fun i => decide (r.names.idxOf (r.names.getD i 0) ≠ i))).map
    (fun i => (coreIndex r (r.names.idxOf (r.names.getD i 0)), coreIndex r i))

lemma coreChoices_fail {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f)
    (mn : Minimal C) (len : R.order.length = C.length) {bk : CoreBook}
    (book : validateBook bk = true) {r : CoreCut} (ok : validateCore F R.orig bk r = true) :
    ¬ ∀ p ∈ coreChoices r, R.aliases.getD p.1 0 = R.aliases.getD p.2 0 := by
  intro assume
  have app : coreApplies R.aliases r = true := by
    apply List.all_eq_true.mpr
    intro i hi
    apply beq_iff_eq.mpr
    by_cases h : r.names.idxOf (r.names.getD i 0) = i
    · rw [h]
    · exact assume (coreIndex r (r.names.idxOf (r.names.getD i 0)), coreIndex r i)
        (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hi, decide_eq_true h⟩, rfl⟩)
  exact coreCut_sound R mn len book ok ⟨rfl, fun _ _ _ _ e => e⟩ app


def unpackN (w bits : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => (bits % (2 ^ w)) :: unpackN w (bits >>> w) n

def decodeRun (book : Array (List ℕ)) : List ℕ → List ℕ
  | [] => []
  | x :: tail =>
    if x < 128 then x :: decodeRun book tail else
      match tail with
      | [] => []
      | y :: rest =>
        if x = 128 then
          match rest with
          | [] => []
          | z :: remain => (y + 256 * z) :: decodeRun book remain
        else (book[((x - 129) * 256 + y)]?.getD []) ++ decodeRun book rest

def loadSteps (xs : List ℕ) : ℕ → List ((List ℕ) × (List ℕ))
  | 0 => []
  | n + 1 =>
    let k := xs.getD 0 0
    let row := xs.tail.take k
    let rest := xs.tail.drop k
    let h := rest.getD 0 0
    (row, rest.tail.take h) :: loadSteps (rest.tail.drop h) n

def loadTriples (xs : List ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | n + 1 => xs.take 3 :: loadTriples (xs.drop 3) n


def quickJoinLoop (src : List ℕ) (b : ℕ) (s : List ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (quickScore s ≤ b)
  | e :: tail =>
    if quickScore s ≤ b then true else
      let opts := meetings src e
      if opts.any (fun ij => s.getD ij.1 0 == s.getD ij.2 0) then quickJoinLoop src b s tail else
        opts.all (fun ij => quickJoinLoop src b (mergeSlots s ij.1 ij.2) tail)

lemma quickJoinLoop_eq (src : List ℕ) (b : ℕ) (s : List ℕ) (e : List (ℕ × ℕ)) :
    quickJoinLoop src b s e = joinLoop src b s e := by
  induction e generalizing s with
  | nil => simp only [quickJoinLoop, quickScore_eq, joinLoop]
  | cons p tl ih => simp only [quickJoinLoop, quickScore_eq, joinLoop, ih]

def quickJoinChecks (src : List ℕ) (edges : List (ℕ × ℕ)) (b : ℕ) : Bool :=
  quickJoinLoop src b (List.range src.length) edges

lemma quickJoinChecks_eq (src : List ℕ) (edges : List (ℕ × ℕ)) (b : ℕ) :
    quickJoinChecks src edges b = joinChecks src edges b :=
  quickJoinLoop_eq src b (List.range src.length) edges


abbrev Partition := List (List ℕ)

def groupEq (p : Partition) (i j : ℕ) : Bool :=
  p.any fun g => g.contains i && g.contains j

def partsOn : ℕ → List ℕ → List Partition
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel+1, i :: tail =>
    tail.sublists.flatMap fun take =>
      if take.isEmpty then [] else
        (partsOn fuel (tail.filter fun j => !take.contains j)).map fun p => (i :: take) :: p

lemma partsOn_complete (a : ℕ → ℕ) (fuel : ℕ) (s : List ℕ)
    (nodup : s.Nodup) (bound : s.length ≤ fuel)
    (pair : ∀ i ∈ s, ∃ j ∈ s, j ≠ i ∧ a j = a i) :
    ∃ p ∈ partsOn fuel s, p.length = (s.map a).toFinset.card ∧
      (∀ g ∈ p, ∀ i ∈ g, i ∈ s) ∧
      ∀ i ∈ s, ∀ j ∈ s, groupEq p i j = (a i == a j) := by
  induction fuel generalizing s with
  | zero =>
    have : s = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp bound)
    subst s
    exact ⟨[], by simp [partsOn], by simp, by simp, by simp⟩
  | succ fuel ih =>
    cases s with
    | nil => exact ⟨[], by simp [partsOn], by simp, by simp, by simp⟩
    | cons x tail =>
      let g := tail.filter (fun i => a i == a x)
      let d := tail.filter (fun i => !(g.contains i))
      have gSpec {i : ℕ} : i ∈ g ↔ i ∈ tail ∧ a i = a x := by simp [g]
      have dSpec {i : ℕ} : i ∈ d ↔ i ∈ tail ∧ a i ≠ a x := by
        simp only [d, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
          gSpec, ne_eq]
        tauto
      have gCover {i : ℕ} (hi : i ∈ x :: tail) : i ∈ x :: g ↔ a i = a x := by
        simp only [List.mem_cons, gSpec] at hi ⊢
        rcases hi with hi | hi
        · simp [hi]
        · constructor
          · rintro (rfl | h)
            · rfl
            · exact h.2
          · exact fun h => Or.inr ⟨hi, h⟩
      have dCover {i : ℕ} (hi : i ∈ x :: tail) : i ∈ d ↔ a i ≠ a x := by
        rw [dSpec]
        constructor
        · exact And.right
        · intro h
          exact ⟨(List.mem_cons.mp hi).resolve_left (fun ex => h (congrArg a ex)), h⟩
      have ne : g.isEmpty = false := by
        obtain ⟨i, hi, nei, oi⟩ := pair x List.mem_cons_self
        have hm : i ∈ g := gSpec.mpr ⟨(List.mem_cons.mp hi).resolve_left nei, oi⟩
        cases he : g with
        | nil => simp [he] at hm
        | cons j js => rfl
      have preserved (i : ℕ) (hi : i ∈ d) : ∃ j ∈ d, j ≠ i ∧ a j = a i := by
        have t := dSpec.mp hi
        obtain ⟨j, hj, nt, eq⟩ := pair i (List.mem_cons_of_mem _ t.1)
        exact ⟨j, (dCover hj).mpr (eq ▸ t.2), nt, eq⟩
      obtain ⟨p, hp, card, src, relate⟩ := ih d ((List.nodup_cons.mp nodup).2.filter _)
        (by have h : d.length ≤ tail.length := List.length_filter_le _ _; simp at bound; omega) preserved
      refine ⟨(x :: g) :: p, ?_, ?_, ?_, ?_⟩
      · unfold partsOn
        apply List.mem_flatMap.mpr
        refine ⟨g, List.mem_sublists.mpr List.filter_sublist, ?_⟩
        simp only [ne, Bool.false_eq_true, ite_false]
        exact List.mem_map.mpr ⟨p, hp, rfl⟩
      · have h : ((x :: tail).map a).toFinset = insert (a x) (d.map a).toFinset := by
          ext z
          simp only [List.mem_toFinset, List.mem_map, Finset.mem_insert]
          constructor
          · rintro ⟨i, hi, rfl⟩
            by_cases eq : a i = a x
            · exact Or.inl eq
            · exact Or.inr ⟨i, (dCover hi).mpr eq, rfl⟩
          · rintro (rfl | ⟨i, hi, rfl⟩)
            · exact ⟨x, List.mem_cons_self, rfl⟩
            · exact ⟨i, List.mem_cons_of_mem _ (dSpec.mp hi).1, rfl⟩
        have miss : a x ∉ (d.map a).toFinset := by
          intro inD
          obtain ⟨i, hi, he⟩ := List.mem_map.mp (List.mem_toFinset.mp inD)
          exact (dSpec.mp hi).2 he
        rw [h, Finset.card_insert_of_notMem miss]
        simp [card]
      · intro t ht i hi
        rcases List.mem_cons.mp ht with rfl | ht
        · rcases List.mem_cons.mp hi with rfl | hi
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (gSpec.mp hi).1
        · exact List.mem_cons_of_mem _ (dSpec.mp (src _ ht _ hi)).1
      · intro i hi j hj
        apply Bool.eq_iff_iff.mpr
        simp only [groupEq, List.any_cons, Bool.or_eq_true, Bool.and_eq_true,
          List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq]
        constructor
        · rintro (⟨ig, jg⟩ | hq)
          · exact ((gCover hi).mp ig).trans ((gCover hj).mp jg).symm
          · obtain ⟨t, ht, ht'⟩ := List.any_eq_true.mp hq
            obtain ⟨it, jt⟩ := Bool.and_eq_true_iff.mp ht'
            have di := src t ht i (by simpa using it)
            have dj := src t ht j (by simpa using jt)
            have yes : groupEq p i j = true := List.any_eq_true.mpr ⟨t, ht, ht'⟩
            rw [relate i di j dj] at yes
            exact beq_iff_eq.mp yes
        · intro e
          by_cases h : a i = a x
          · exact Or.inl ⟨(gCover hi).mpr h, (gCover hj).mpr (e.symm.trans h)⟩
          · apply Or.inr
            exact (relate i ((dCover hi).mpr h) j ((dCover hj).mpr (e ▸ h))).trans (beq_iff_eq.mpr e)

def bitList : List Bool → ℕ
  | [] => 0
  | b :: t => b.toNat ||| (bitList t <<< 1)

lemma bitList_read (l : List Bool) (i : ℕ) : (bitList l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [bitList]
  | cons b tl ih =>
    cases i with
    | zero => cases b <;> simp [bitList, Nat.testBit_or, Nat.testBit_shiftLeft]
    | succ i =>
      have e : (1 : ℕ).testBit (i+1) = false := by
        rw [show (1 : ℕ) = 2^0 from rfl, Nat.testBit_two_pow]
        simp
      cases b <;> simp [bitList, Nat.testBit_or, Nat.testBit_shiftLeft, ih, e]

lemma bitList_zero (l : List Bool) (h : ∀ b ∈ l, b = false) : bitList l = 0 := by
  induction l with
  | nil => rfl
  | cons b tl ih =>
    have first := h b List.mem_cons_self
    have rest := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp [bitList, first, rest]

def fits (a b : ℕ) : Bool := (a &&& b) == b

lemma fits_spec {a b : ℕ} :
    fits a b = true ↔ ∀ j, b.testBit j = true → a.testBit j = true := by
  constructor
  · intro h j hj
    have f := congrArg (fun q : ℕ => q.testBit j) (beq_iff_eq.mp h : a &&& b = b)
    simpa only [Nat.testBit_and, hj, Bool.and_true] using f
  · intro h
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases e : b.testBit j with
    | false => simp
    | true => simp [h j e]

def eraseBits (a b : ℕ) : ℕ := a ^^^ (a &&& b)

lemma eraseBits_spec (a b j : ℕ) :
    (eraseBits a b).testBit j = (a.testBit j && !b.testBit j) := by
  rw [eraseBits, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit j <;> cases b.testBit j <;> decide

abbrev Reply := ℕ × ℕ

def envelope (s : List Reply) : Reply :=
  s.foldr (fun r t => (max r.1 t.1, r.2 ||| t.2)) (0,0)

def annotated : List (List Reply) → List (Reply × List Reply)
  | [] => []
  | s :: t =>
    let rem := annotated t
    let b := (rem.getD 0 ((0,0),[])).1
    let r := envelope s
    ((r.1+b.1, r.2 ||| b.2), s) :: rem

def impossiblePick (n mask : ℕ) : List (Reply × List Reply) → Bool
  | [] => decide (0 < n || mask ≠ 0)
  | p :: tail =>
    decide (p.1.1 < n) || !(fits p.1.2 mask) ||
      p.2.all (fun r => impossiblePick (n-r.1) (eraseBits mask r.2) tail)

inductive Picks : List (List Reply) → Reply → Prop where
  | nil : Picks [] (0,0)
  | cons {r t : Reply} {s : List Reply} {ss : List (List Reply)} :
      r ∈ s → Picks ss t → Picks (s :: ss) (r.1+t.1, r.2 ||| t.2)

lemma envelope_le {s : List Reply} {r : Reply} (h : r ∈ s) :
    r.1 ≤ (envelope s).1 ∧ fits (envelope s).2 r.2 = true := by
  induction s with
  | nil => simp at h
  | cons x tl ih =>
    change r.1 ≤ max x.1 (envelope tl).1 ∧ fits (x.2 ||| (envelope tl).2) r.2 = true
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨le_max_left .., fits_spec.mpr fun j hj => by simp [Nat.testBit_or, hj]⟩
    · obtain ⟨le, hit⟩ := ih h
      exact ⟨le.trans (le_max_right ..), fits_spec.mpr fun j hj => by
        simp [Nat.testBit_or, fits_spec.mp hit j hj]⟩

lemma Picks.bound {s : List (List Reply)} {r : Reply} (h : Picks s r) :
    r.1 ≤ ((annotated s).getD 0 ((0,0),[])).1.1 ∧
      fits ((annotated s).getD 0 ((0,0),[])).1.2 r.2 = true := by
  induction h with
  | nil => simp [annotated, fits]
  | @cons r t s ss hm hs ih =>
    obtain ⟨n, m⟩ := envelope_le hm
    obtain ⟨k, seen⟩ := ih
    let u := ((annotated ss).getD 0 ((0,0),[])).1
    change r.1+t.1 ≤ (envelope s).1+u.1 ∧ fits ((envelope s).2 ||| u.2) (r.2 ||| t.2) = true
    refine ⟨Nat.add_le_add n k, fits_spec.mpr fun j hj => ?_⟩
    rw [Nat.testBit_or, Bool.or_eq_true] at hj ⊢
    exact hj.imp (fits_spec.mp m j) (fits_spec.mp seen j)

lemma impossiblePick_sound {s : List (List Reply)} {r : Reply} (pick : Picks s r)
    {n mask : ℕ} (enough : n ≤ r.1) (covered : fits r.2 mask = true)
    (test : impossiblePick n mask (annotated s) = true) : False := by
  induction pick generalizing n mask with
  | nil =>
    have hn : n = 0 := Nat.le_zero.mp enough
    have eq : 0 &&& mask = mask := beq_iff_eq.mp covered
    have hm : mask = 0 := by simpa using eq.symm
    simp [annotated, impossiblePick, hn, hm] at test
  | @cons q t s ss hm tail ih =>
    have cap := (Picks.cons hm tail).bound
    let u := ((annotated ss).getD 0 ((0,0),[])).1
    have notShort : ¬ ((envelope s).1 + u.1 < n) := (enough.trans cap.1).not_gt
    have maskUpper : fits ((envelope s).2 ||| u.2) mask = true :=
      fits_spec.mpr fun j hj => fits_spec.mp cap.2 j (fits_spec.mp covered j hj)
    change (decide ((envelope s).1 + u.1 < n) || !(fits ((envelope s).2 ||| u.2) mask) ||
      s.all fun r => impossiblePick (n-r.1) (eraseBits mask r.2) (annotated ss)) = true at test
    simp only [notShort, decide_false, maskUpper, Bool.not_true, Bool.or_self, Bool.false_or] at test
    apply ih (Nat.sub_le_iff_le_add.mpr (by simpa [Nat.add_comm] using enough)) ?_
      (List.all_eq_true.mp test q hm)
    apply fits_spec.mpr
    intro j hj
    rw [eraseBits_spec, Bool.and_eq_true] at hj
    have e := fits_spec.mp covered j hj.1
    have f : q.2.testBit j = false := by simpa using hj.2
    simpa [Nat.testBit_or, f] using e


def owned (ax : List ℕ) (v i : ℕ) : Bool :=
  decide (i < ax.length) && (ax.getD i 0 == v)

lemma owned_iff {ax : List ℕ} {v i : ℕ} : owned ax v i = true ↔ i ∈ axisSlots ax v := by
  simp [owned, mem_axisSlots]

def validEdgeSlots (ax : List ℕ) (order : List ℕ) (e : Edge) : Bool :=
  (edgeChoices order e).all fun p => owned ax e.axis p.1 && owned ax e.axis p.2

def validCoreSlots (ax : List ℕ) (c : ChoiceList) : Bool :=
  c.all fun p => decide (p.1 < ax.length ∧ p.2 < ax.length) &&
    (ax.getD p.1 0 == ax.getD p.2 0)

def paintHit (p : Partition) (color : ℕ) : Bool :=
  p.any fun g => match g with
    | [] => false
    | i :: tail => tail.any fun j => color.testBit i != color.testBit j

lemma paintHit_intro {p : Partition} {color i j : ℕ} (h : groupEq p i j = true)
    (ne : color.testBit i ≠ color.testBit j) : paintHit p color = true := by
  obtain ⟨g, hg, test⟩ := List.any_eq_true.mp h
  obtain ⟨hi, hj⟩ := Bool.and_eq_true_iff.mp test
  have mi : i ∈ g := by simpa using hi
  have mj : j ∈ g := by simpa using hj
  cases g with
  | nil => simp at mi
  | cons x tl =>
    refine List.any_eq_true.mpr ⟨x :: tl, hg, ?_⟩
    by_cases e : color.testBit x = color.testBit i
    · have n : color.testBit x ≠ color.testBit j := e.trans_ne ne
      have m : j ∈ tl := (List.mem_cons.mp mj).resolve_left (fun r => n (congrArg color.testBit r.symm))
      exact List.any_eq_true.mpr ⟨j, m, bne_iff_ne.mpr n⟩
    · have m : i ∈ tl := (List.mem_cons.mp mi).resolve_left (fun r => e (congrArg color.testBit r.symm))
      exact List.any_eq_true.mpr ⟨i, m, bne_iff_ne.mpr e⟩

def coreHit (slots : List ℕ) (p : Partition) (c : ChoiceList) : Bool :=
  c.any fun i => slots.contains i.1 && !(groupEq p i.1 i.2)

def makeReply (ax : List ℕ) (v : ℕ) (p : Partition) (colors : List ℕ)
    (cores : List ChoiceList) : Reply :=
  (p.length, bitList ((colors.map (paintHit p)) ++ cores.map (coreHit (axisSlots ax v) p)))

def edgeHits (E : List Edge) (order : List ℕ) (v : ℕ) (p : Partition) : Bool :=
  let needed := (E.filter (fun e => e.axis == v)).map (edgeChoices order)
  needed.all fun choices => choices.any (fun i => groupEq p i.1 i.2)

def trueMenus (ax : List ℕ) (E : List Edge) (order colors : List ℕ)
    (cores : List ChoiceList) (v : ℕ) : List Reply :=
  let s := axisSlots ax v
  ((partsOn s.length s).filter (edgeHits E order v)).map fun p => makeReply ax v p colors cores

def targetBits (colors : List ℕ) (cores : List ChoiceList) : ℕ :=
  bitList (List.replicate (colors.length + cores.length) true)

def dominates (p q : Reply) : Bool := decide (p.1 ≤ q.1) && fits q.2 p.2

abbrev MenuPlan := List (ℕ × List Reply)

def untouched (slots : List ℕ) (colors : List ℕ) (cores : List ChoiceList) : Bool :=
  colors.all (fun c => slots.all (fun i => c.testBit i == c.testBit (slots.headD 0))) &&
    cores.all (fun row => !(row.any (fun q => slots.contains q.1)))

lemma untouched_mask {ax : List ℕ} {v : ℕ} {colors : List ℕ} {cores : List ChoiceList}
    {p : Partition} (inside : ∀ g ∈ p, ∀ i ∈ g, i ∈ axisSlots ax v)
    (checked : untouched (axisSlots ax v) colors cores = true) :
    (makeReply ax v p colors cores).2 = 0 := by
  obtain ⟨p0, c0⟩ := Bool.and_eq_true_iff.mp checked
  apply bitList_zero
  intro x hx
  rcases List.mem_append.mp hx with hit | hit
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨g, hg, found⟩ := List.any_eq_true.mp yes
    cases g with
    | nil => contradiction
    | cons i tl =>
      obtain ⟨j, hj, ne⟩ := List.any_eq_true.mp found
      have all := List.all_eq_true.mp p0 q hq
      have ei := beq_iff_eq.mp (List.all_eq_true.mp all i (inside _ hg i List.mem_cons_self))
      have ej := beq_iff_eq.mp (List.all_eq_true.mp all j (inside _ hg j (List.mem_cons_of_mem _ hj)))
      exact (bne_iff_ne.mp ne) (ei.trans ej.symm)
  · obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hit
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨pair, hp, found⟩ := List.any_eq_true.mp yes
    have has : (row.any fun q => (axisSlots ax v).contains q.1) = true :=
      List.any_eq_true.mpr ⟨pair, hp, (Bool.and_eq_true_iff.mp found).1⟩
    have nope := List.all_eq_true.mp c0 row hr
    rw [has] at nope
    contradiction

def menuChecks (ax : List ℕ) (E : List Edge) (upper : ℕ → ℕ) (order colors : List ℕ)
    (cores : List ChoiceList) (plan : MenuPlan) : Bool :=
  plan.all fun p =>
    (decide (p.2 = [(upper p.1, 0)]) && untouched (axisSlots ax p.1) colors cores) ||
      ((trueMenus ax E order colors cores p.1).all fun opt => p.2.any (dominates opt))

def occMask : List ℕ → ℕ
  | [] => 0
  | i :: g => 2 ^ i ||| occMask g

lemma occMask_bit (g : List ℕ) (i : ℕ) :
    (occMask g).testBit i = g.contains i := by
  induction g with
  | nil => simp [occMask]
  | cons j g ih =>
    by_cases e : j = i
    · subst j
      simp [occMask, Nat.testBit_or, ih]
    · simp [occMask, Nat.testBit_or, ih, e, Ne.symm e]

def packedGroupEq (p : List ℕ) (i j : ℕ) : Bool :=
  p.any fun g => g.testBit i && g.testBit j

lemma packedGroupEq_eq (p : Partition) (i j : ℕ) :
    packedGroupEq (p.map occMask) i j = groupEq p i j := by
  simp [packedGroupEq, groupEq, Function.comp_def, occMask_bit]

def unionBits : List ℕ → ℕ
  | [] => 0
  | m :: more => m ||| unionBits more

lemma unionBits_read (ms : List ℕ) (i : ℕ) :
    (unionBits ms).testBit i = ms.any (fun m => m.testBit i) := by
  induction ms with
  | nil => simp [unionBits]
  | cons x xs ih => simp [unionBits, Nat.testBit_or, ih]

def transposeBits (colors : List ℕ) (slot : ℕ) : ℕ :=
  bitList (colors.map (fun c => c.testBit slot))

def transposeTable (colors : List ℕ) (n : ℕ) : ℕ → ℕ :=
  let table := ((List.range n).map (transposeBits colors)).toArray
  fun i => table[i]?.getD (transposeBits colors i)

lemma transposeTable_eq (colors : List ℕ) (n : ℕ) :
    transposeTable colors n = transposeBits colors := by
  funext i
  by_cases h : i < n
  · simp [transposeTable, List.getElem?_range h]
  · have e : (List.range n)[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by simpa using Nat.not_lt.mp h)
    simp [transposeTable, e]

def paintBits (colorsAt : ℕ → ℕ) (p : Partition) : ℕ :=
  unionBits (p.map (fun g => match g with
    | [] => 0
    | x :: more => unionBits (more.map (fun y => colorsAt x ^^^ colorsAt y))))

lemma paintBits_read (colorsAt : ℕ → ℕ) (p : Partition) (i : ℕ) :
    (paintBits colorsAt p).testBit i = p.any (fun g => match g with
      | [] => false
      | x :: more => more.any (fun y => (colorsAt x).testBit i != (colorsAt y).testBit i)) := by
  simp only [paintBits, unionBits_read, List.any_map, Function.comp_def]
  congr 1
  funext g
  cases g with
  | nil => simp
  | cons x more =>
    simp only [unionBits_read, List.any_map, Function.comp_def, Nat.testBit_xor]

lemma paintBits_eq (colors : List ℕ) (p : Partition) :
    paintBits (transposeBits colors) p = bitList (colors.map (paintHit p)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [paintBits_read, bitList_read]
  by_cases hi : i < colors.length
  · have ht (f : ℕ → Bool) : (colors.map f).getD i false = f colors[i] := by
      simp [hi, List.length_map]
    simp only [transposeBits, bitList_read, ht, paintHit]
  · have ht (f : ℕ → Bool) : (colors.map f).getD i false = false := by
      have e : (colors.map f)[i]? = none :=
        List.getElem?_eq_none_iff.mpr (by simpa using Nat.not_lt.mp hi)
      simp [List.getD_eq_getElem?_getD, e]
    simp only [transposeBits, bitList_read, ht]
    induction p with
    | nil => rfl
    | cons g more ih =>
      cases g with
      | nil => simpa using ih
      | cons a rest => simpa using ih

lemma bitList_append' (a b : List Bool) :
    bitList (a ++ b) = bitList a ||| (bitList b <<< a.length) := by
  induction a with
  | nil => simp [bitList]
  | cons x xs ih =>
    simp only [List.cons_append, bitList, List.length_cons, ih, Nat.shiftLeft_or_distrib,
      Nat.shiftLeft_add, Nat.or_assoc]

def packedChoiceHit (p : List ℕ) (c : ChoiceList) : Bool :=
  c.any fun x => packedGroupEq p x.1 x.2

lemma packedChoiceHit_eq (p : Partition) (c : ChoiceList) :
    packedChoiceHit (p.map occMask) c = c.any (fun x => groupEq p x.1 x.2) := by
  simp [packedChoiceHit, packedGroupEq_eq]

def packedCoreHit (slots : ℕ) (p : List ℕ) (c : ChoiceList) : Bool :=
  c.any fun x => slots.testBit x.1 && !(packedGroupEq p x.1 x.2)

lemma packedCoreHit_eq (slots : List ℕ) (p : Partition) (c : ChoiceList) :
    packedCoreHit (occMask slots) (p.map occMask) c = coreHit slots p c := by
  simp [packedCoreHit, coreHit, occMask_bit, packedGroupEq_eq]

def packedMenu (s : List ℕ) (edges : List ChoiceList) (ncolors : ℕ) (colorsAt : ℕ → ℕ)
    (cores : List ChoiceList) (menu : List Reply) : Bool :=
  let usingSlots := occMask s
  (partsOn s.length s).all fun p =>
    let masks := p.map occMask
    if edges.all (packedChoiceHit masks) then
      let response := (p.length, paintBits colorsAt p |||
        (bitList (cores.map (packedCoreHit usingSlots masks)) <<< ncolors))
      menu.any (dominates response)
    else true

lemma packedMenu_eq (ax : List ℕ) (E : List Edge) (order colors : List ℕ)
    (cores : List ChoiceList) (v : ℕ) (menu : List Reply) :
    packedMenu (axisSlots ax v) ((E.filter (fun e => e.axis == v)).map (edgeChoices order))
      colors.length (transposeTable colors ax.length) cores menu =
    ((trueMenus ax E order colors cores v).all fun opt => menu.any (dominates opt)) := by
  have hcore (p : Partition) :
      packedCoreHit (occMask (axisSlots ax v)) (p.map occMask) = coreHit (axisSlots ax v) p :=
    funext (packedCoreHit_eq (axisSlots ax v) p)
  simp only [packedMenu, trueMenus, List.all_map, List.all_filter, Function.comp_def,
    packedChoiceHit_eq, hcore, edgeHits, makeReply, transposeTable_eq,
    paintBits_eq, bitList_append', List.length_map]
  congr 1
  funext p
  generalize (E.all (fun a => !(a.axis == v) || (edgeChoices order a).any
    (fun i => groupEq p i.1 i.2))) = yes
  cases yes <;> rfl

def packedMenuChecks (ax : List ℕ) (E : List Edge) (upper : ℕ → ℕ) (order colors : List ℕ)
    (cores : List ChoiceList) (plan : MenuPlan) : Bool :=
  let lookup := transposeTable colors ax.length
  plan.all fun p =>
    let s := axisSlots ax p.1
    (decide (p.2 = [(upper p.1, 0)]) && untouched s colors cores) ||
      packedMenu s ((E.filter (fun e => e.axis == p.1)).map (edgeChoices order)) colors.length lookup cores p.2

lemma packedMenuChecks_eq (ax : List ℕ) (E : List Edge) (upper : ℕ → ℕ) (order colors : List ℕ)
    (cores : List ChoiceList) (plan : MenuPlan) :
    packedMenuChecks ax E upper order colors cores plan = menuChecks ax E upper order colors cores plan := by
  simp [packedMenuChecks, menuChecks, packedMenu_eq]


lemma edgeHits_intro {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f)
    {E : List Edge} {rk : Rank} (eh : checkedEdges F rk E = true)
    (bad : Unsat C) (aligned : E.all (validEdgeSlots (axisVector F R.orig) R.orig) = true)
    (v : ℕ) (p : Partition)
    (relate : ∀ i ∈ axisSlots (axisVector F R.orig) v,
      ∀ j ∈ axisSlots (axisVector F R.orig) v, groupEq p i j = (R.aliases.getD i 0 == R.aliases.getD j 0)) :
    edgeHits E R.orig v p = true := by
  apply List.all_eq_true.mpr
  intro choices mem
  obtain ⟨e, hm, rfl⟩ := List.mem_map.mp mem
  obtain ⟨he, hx⟩ := List.mem_filter.mp hm
  have h : e.axis = v := beq_iff_eq.mp hx
  obtain ⟨i, hi⟩ := List.get_of_mem he
  have ee := checkedEdges_sound eh i
  change ValidEdge F rk (E.get i) at ee
  rw [hi] at ee
  obtain ⟨ij, hij, _, _, eq⟩ := R.edgeConflicts bad ee
  have w := List.all_eq_true.mp (List.all_eq_true.mp aligned e he) ij hij
  obtain ⟨hi, hj⟩ := Bool.and_eq_true_iff.mp w
  rw [h] at hi hj
  exact List.any_eq_true.mpr ⟨ij, hij, (relate ij.1 (owned_iff.mp hi) ij.2 (owned_iff.mp hj)).trans
    (beq_iff_eq.mpr eq)⟩

lemma Raster.existsParts {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f)
    (bad : Unsat C) (mc : Minimal C) (v : ℕ) :
    let ax := axisVector F R.orig
    let s := axisSlots ax v
    ∃ p ∈ partsOn s.length s, p.length = (clip ax R.aliases v).toFinset.card ∧
      (∀ g ∈ p, ∀ i ∈ g, i ∈ s) ∧
      ∀ i ∈ s, ∀ j ∈ s, groupEq p i j = (R.aliases.getD i 0 == R.aliases.getD j 0) := by
  let ax := axisVector F R.orig
  let s := axisSlots ax v
  have width : ax.length = 3 * R.order.length := by simp [ax, axisVector, R.orig_len]
  have nd : s.Nodup := List.nodup_range.filter _
  have degree (i : ℕ) (hi : i ∈ s) : ∃ j ∈ s, j ≠ i ∧ R.aliases.getD j 0 = R.aliases.getD i 0 := by
    obtain ⟨hi', hx⟩ := mem_axisSlots.mp hi
    have ha : i < 3 * R.order.length := width ▸ hi'
    obtain ⟨q, ne, e⟩ := degreeTwo R.lift R.shape bad mc (R.atSlot i)
    obtain ⟨j, hj, eq⟩ := R.encode q
    have same : R.aliases.getD j 0 = R.aliases.getD i 0 := by
      rw [R.read hj, R.read ha, eq]
      exact e
    have sameAx : ax.getD j 0 = ax.getD i 0 := by
      rw [R.axisRead hj, R.axisRead ha, R.slotAxis hj, R.slotAxis ha, same]
    exact ⟨j, mem_axisSlots.mpr ⟨width.symm ▸ hj, sameAx.trans hx⟩,
      fun h => ne (congrArg Prod.fst (eq.symm.trans (congrArg R.atSlot h))), same⟩
  exact partsOn_complete (fun i => R.aliases.getD i 0) s.length s nd le_rfl degree

lemma Raster.paintGroup {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f)
    (bad : Unsat C) {V : ℕ}
    (ab : ∀ i < (axisVector F R.orig).length, (axisVector F R.orig).getD i 0 < V)
    {q : ℕ} (good : goodPaint F R.orig q = true) (get : ℕ → Partition)
    (eq : ∀ v < V, ∀ i ∈ axisSlots (axisVector F R.orig) v,
      ∀ j ∈ axisSlots (axisVector F R.orig) v,
      groupEq (get v) i j = (R.aliases.getD i 0 == R.aliases.getD j 0)) :
    ∃ v < V, paintHit (get v) q = true := by
  let ax := axisVector F R.orig
  have width : ax.length = R.aliases.length := by simp [ax, axisVector, R.orig_len, R.aliases_len]
  obtain ⟨p, pm, hi, hj, same⟩ := R.paintConflicts bad good
  have hia : p.1 < ax.length := width.symm ▸ hi
  have hja : p.2 < ax.length := width.symm ▸ hj
  have hx : p.1 < 3 * R.order.length := R.aliases_len ▸ hi
  have hy : p.2 < 3 * R.order.length := R.aliases_len ▸ hj
  have he : ax.getD p.1 0 = ax.getD p.2 0 := by
    rw [R.axisRead hx, R.axisRead hy, R.slotAxis hx, R.slotAxis hy, same]
  have ne : q.testBit p.1 ≠ q.testBit p.2 := by
    obtain ⟨i, _, b⟩ := List.mem_flatMap.mp pm
    obtain ⟨j, h, rfl⟩ := List.mem_map.mp b
    exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2).2
  let v := ax.getD p.1 0
  have hv := ab p.1 hia
  have occ₁ : p.1 ∈ axisSlots ax v := mem_axisSlots.mpr ⟨hia, rfl⟩
  have occ₂ : p.2 ∈ axisSlots ax v := mem_axisSlots.mpr ⟨hja, he.symm⟩
  exact ⟨v, hv, paintHit_intro ((eq v hv _ occ₁ _ occ₂).trans (beq_iff_eq.mpr same)) ne⟩

lemma coreGroup {ax a : List ℕ} {V : ℕ} {c : ChoiceList}
    (ab : ∀ i < ax.length, ax.getD i 0 < V) (aligned : validCoreSlots ax c = true)
    (hb : ¬ ∀ p ∈ c, a.getD p.1 0 = a.getD p.2 0) (get : ℕ → Partition)
    (eq : ∀ v < V, ∀ i ∈ axisSlots ax v, ∀ j ∈ axisSlots ax v,
      groupEq (get v) i j = (a.getD i 0 == a.getD j 0)) :
    ∃ v < V, coreHit (axisSlots ax v) (get v) c = true := by
  classical
  push Not at hb
  obtain ⟨p, hm, ne⟩ := hb
  obtain ⟨h, he⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp aligned p hm)
  obtain ⟨hi, hj⟩ := of_decide_eq_true h
  let v := ax.getD p.1 0
  have hv := ab p.1 hi
  have o₁ : p.1 ∈ axisSlots ax v := mem_axisSlots.mpr ⟨hi, rfl⟩
  have o₂ : p.2 ∈ axisSlots ax v := mem_axisSlots.mpr ⟨hj, (beq_iff_eq.mp he).symm⟩
  refine ⟨v, hv, List.any_eq_true.mpr ⟨p, hm, Bool.and_eq_true_iff.mpr ⟨by simpa using o₁, ?_⟩⟩⟩
  rw [eq v hv _ o₁ _ o₂, beq_eq_false_iff_ne.mpr ne]
  rfl

lemma targetBits_range {colors : List ℕ} {cs : List ChoiceList} {i : ℕ}
    (hi : (targetBits colors cs).testBit i = true) : i < colors.length + cs.length := by
  rw [targetBits, bitList_read] at hi
  by_contra! h
  have outside : (List.replicate (colors.length + cs.length) true)[i]? = none :=
    List.getElem?_eq_none (by simpa using h)
  simp [outside] at hi

lemma reply_paint {ax : List ℕ} {v : ℕ} {p : Partition} {colors : List ℕ}
    {cs : List ChoiceList} {i : ℕ} (hi : i < colors.length) (sat : paintHit p colors[i] = true) :
    (makeReply ax v p colors cs).2.testBit i = true := by
  have h : i < (colors.map (paintHit p)).length := by simpa
  unfold makeReply
  rw [bitList_read, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left h, List.getElem_map]
  exact sat

lemma reply_core {ax : List ℕ} {v : ℕ} {p : Partition} {colors : List ℕ}
    {cs : List ChoiceList} {i : ℕ} (hi : i < cs.length)
    (sat : coreHit (axisSlots ax v) p cs[i] = true) :
    (makeReply ax v p colors cs).2.testBit (colors.length+i) = true := by
  have h : (colors.map (paintHit p)).length ≤ colors.length+i := by simp
  unfold makeReply
  rw [bitList_read, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right h, List.getElem_map]
  simpa only [List.length_map, Nat.add_sub_cancel_left] using sat

lemma picks_of_plan (plan : MenuPlan) (selected : (ℕ × List Reply) → Reply)
    (h : ∀ p ∈ plan, selected p ∈ p.2) :
    Picks (plan.map Prod.snd) ((plan.map (fun p => (selected p).1)).sum,
      (plan.map (fun p => (selected p).2)).foldr (· ||| ·) 0) := by
  induction plan with
  | nil => exact Picks.nil
  | cons p ps ih =>
    exact Picks.cons (h p List.mem_cons_self) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

lemma foldBits_read {l : List ℕ} {b i : ℕ} (hm : b ∈ l) (hi : b.testBit i = true) :
    (l.foldr (· ||| ·) 0).testBit i = true := by
  induction l with
  | nil => simp at hm
  | cons x xs ih =>
    rcases List.mem_cons.mp hm with h | h
    · simp [← h, Nat.testBit_or, hi]
    · simp [Nat.testBit_or, ih h]

lemma sum_mono_list {δ : Type} {L : List δ} {f g : δ → ℕ} (h : ∀ p ∈ L, f p ≤ g p) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    exact Nat.add_le_add (h p List.mem_cons_self) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

def menuCert (F : Formula) (E : List Edge) (V : ℕ) (upper : ℕ → ℕ) (order colors : List ℕ) (bk : CoreBook)
    (cs : List CoreCut) (plan : MenuPlan) : Bool :=
  let ax := axisVector F order
  let cores := cs.map coreChoices
  colors.all (goodPaint F order) && cs.all (validateCore F order bk) &&
  E.all (validEdgeSlots ax order) && cores.all (validCoreSlots ax) &&
  decide ((plan.map Prod.fst).Perm (List.range V)) && packedMenuChecks ax E upper order colors cores plan &&
  impossiblePick order.length (targetBits colors cores) (annotated (plan.map Prod.snd))

lemma menuCert_sound {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f)
    {V : ℕ} (axes : ∀ (d : Fin F.length) (p : Fin 3), clauseVar F d.val p.val < V)
    {rk : Rank} {E : List Edge} (eh : checkedEdges F rk E = true)
    (bad : Unsat C) (minC : Minimal C) (sq : square C) (len : R.order.length = C.length)
    {upper : ℕ → ℕ} (caps : ∀ v < V, (aliasTable R.lift R.order v).toFinset.card ≤ upper v)
    {bk : CoreBook} (book : validateBook bk = true)
    {ps : List ℕ} {cs : List CoreCut} {plan : MenuPlan}
    (cert : menuCert F E V upper R.orig ps bk cs plan = true) : False := by
  classical
  let ax := axisVector F R.orig
  let co := cs.map coreChoices
  let n := R.orig.length
  unfold menuCert at cert
  simp only [packedMenuChecks_eq] at cert
  change (ps.all (goodPaint F R.orig) && cs.all (validateCore F R.orig bk) &&
    E.all (validEdgeSlots ax R.orig) && co.all (validCoreSlots ax) &&
    decide ((plan.map Prod.fst).Perm (List.range V)) && menuChecks ax E upper R.orig ps co plan &&
    impossiblePick n (targetBits ps co) (annotated (plan.map Prod.snd))) = true at cert
  simp only [Bool.and_eq_true] at cert
  obtain ⟨⟨⟨⟨⟨⟨paintOK, coreOK⟩, edgeAlign⟩, coreAlign⟩, perm⟩, checked⟩, solved⟩ := cert
  have pplan := of_decide_eq_true perm
  let count (v : ℕ) := (clip ax R.aliases v).toFinset.card
  have atAxis (i : ℕ) (hi : i < ax.length) : ax.getD i 0 < V := by
    have width : ax.length = 3 * R.order.length := by simp [ax, axisVector, R.orig_len]
    have h : i < 3 * R.order.length := width ▸ hi
    rw [R.axisRead h]
    simpa only [slotLit, R.dest h, Raster.atSlot, clauseVar] using
      axes (R.lift.origin (R.atSlot i).1) (R.atSlot i).2
  have countAll : n ≤ (Finset.range V).sum count := by
    obtain ⟨lower, upper⟩ := R.capacity axes bad minC sq (fun _ v => count v) (fun _ _ _ _ => le_rfl)
    rw [show n = C.length from R.orig_len.trans len]
    exact lower.trans (upper _ distinctInitial)
  have witnesses (v : ℕ) := R.existsParts bad minC v
  choose p hParts hCount hInside hEqual using witnesses
  let actual (v : ℕ) := makeReply ax v (p v) ps co
  have actualIn (v : ℕ) : actual v ∈ trueMenus ax E R.orig ps co v := by
    refine List.mem_map.mpr ⟨p v, List.mem_filter.mpr ⟨hParts v, ?_⟩, rfl⟩
    exact edgeHits_intro R eh bad edgeAlign v (p v) (hEqual v)
  have better (x : ℕ × List Reply) (hx : x ∈ plan) :
      ∃ r ∈ x.2, dominates (actual x.1) r = true := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp checked x hx) with pruned | searched
    · obtain ⟨only, quiet⟩ := Bool.and_eq_true_iff.mp pruned
      have hv : x.1 < V := List.mem_range.mp (pplan.mem_iff.mp (List.mem_map.mpr ⟨x,hx,rfl⟩))
      have maximum : count x.1 ≤ upper x.1 :=
        (Finset.card_le_card (R.aliasBelow x.1)).trans (caps x.1 hv)
      have zero := untouched_mask (ax := ax) (v := x.1) (hInside x.1) quiet
      have g : (actual x.1).1 ≤ upper x.1 := by
        change (p x.1).length ≤ upper x.1
        rw [hCount x.1]
        exact maximum
      refine ⟨(upper x.1, 0), ?_, ?_⟩
      · rw [of_decide_eq_true only]
        exact List.mem_cons_self
      · change decide ((actual x.1).1 ≤ upper x.1) && fits 0 (actual x.1).2 = true
        rw [show (actual x.1).2 = 0 from zero, decide_eq_true g]
        rfl
    · exact List.any_eq_true.mp (List.all_eq_true.mp searched _ (actualIn x.1))
  let chosen (x : ℕ × List Reply) : Reply := if h : x ∈ plan then (better x h).choose else (0,0)
  have choiceOK (x : ℕ × List Reply) {hx : x ∈ plan} :
      chosen x ∈ x.2 ∧ dominates (actual x.1) (chosen x) = true := by
    simpa only [chosen, dite_eq_left hx] using (better x hx).choose_spec
  have options := picks_of_plan plan chosen (fun x hx => (choiceOK x (hx := hx)).1)
  apply impossiblePick_sound options (test := solved)
  · have reg : ((List.range V).map count).sum = (Finset.range V).sum count := by
      rw [← List.sum_toFinset count List.nodup_range, List.toFinset_range]
    have countPlan : (plan.map (count ∘ Prod.fst)).sum = ((List.range V).map count).sum := by
      simpa only [List.map_map] using (pplan.map count).sum_eq
    have start : n ≤ (plan.map (count ∘ Prod.fst)).sum := by rw [countPlan, reg]; exact countAll
    exact start.trans (sum_mono_list fun x hx => by
      have b := of_decide_eq_true (Bool.and_eq_true_iff.mp (choiceOK x (hx := hx)).2).1
      change (p x.1).length ≤ (chosen x).1 at b
      change count x.1 ≤ (chosen x).1
      have e : (p x.1).length = count x.1 := hCount x.1
      exact e ▸ b)
  · apply fits_spec.mpr
    intro j hj
    have total := targetBits_range hj
    suffices seen : ∃ v < V, (actual v).2.testBit j = true by
      obtain ⟨v, hv, hm⟩ := seen
      have mem : v ∈ plan.map Prod.fst := pplan.mem_iff.mpr (List.mem_range.mpr hv)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
      have h := (Bool.and_eq_true_iff.mp (choiceOK x (hx := hx)).2).2
      exact foldBits_read (List.mem_map.mpr ⟨x, hx, rfl⟩) (fits_spec.mp h j hm)
    by_cases low : j < ps.length
    · have good := List.all_eq_true.mp paintOK ps[j] (List.getElem_mem low)
      obtain ⟨v, hv, hh⟩ := R.paintGroup bad atAxis good p (fun v _ => hEqual v)
      exact ⟨v, hv, reply_paint low hh⟩
    · let k := j - ps.length
      have hk : k < cs.length := by dsimp [k]; simp [co] at total; omega
      have hc : k < co.length := by simpa [co] using hk
      have valid := List.all_eq_true.mp coreOK cs[k] (List.getElem_mem hk)
      have sound := coreChoices_fail R minC len book valid
      have align := List.all_eq_true.mp coreAlign co[k] (List.getElem_mem hc)
      have used : co[k] = coreChoices cs[k] := List.getElem_map ..
      rw [← used] at sound
      obtain ⟨v, hv, hh⟩ := coreGroup atAxis align sound p (fun v _ => hEqual v)
      have e : ps.length + k = j := by dsimp [k]; omega
      rw [← e]
      exact ⟨v, hv, reply_core hc hh⟩

lemma menuFoldImpossible {C F : Formula} {f : ℕ → ℕ} {rk : Rank} {E : List Edge} {V cap : ℕ}
    (sh : Shape F) (axes : ∀ (d : Fin F.length) (p : Fin 3), clauseVar F d.val p.val < V)
    (eh : checkedEdges F rk E = true) (minF : Minimal F) (sq : square C)
    (bad : Unsat C) (minC : Minimal C) (maps : mapsInto C F f)
    (size : C.length ≤ cap) (capOK : cap ≤ F.length + 2)
    (upper : ℕ → ℕ → ℕ → ℕ) (palettes : ℕ → ℕ → List ℕ)
    (bk : CoreBook) (book : validateBook bk = true) (cuts : ℕ → ℕ → List CoreCut)
    (plan : ℕ → ℕ → MenuPlan)
    (localBound : ∀ (v : Fin V) (a b : Fin (F.length + 1)),
      joinChecks (withExtras F v.val a.val b.val) (axisEdges E v.val) (upper v.val a.val b.val) = true)
    (allChecks : ∀ a b : Fin (F.length + 1), a.val ≤ b.val → F.length + (extrasRows F a.val b.val).length ≤ cap →
      ((Finset.range V).sum fun v => upper v a.val b.val) < F.length + (extrasRows F a.val b.val).length ∨
      menuCert F E V (fun v => upper v a.val b.val)
        (List.range F.length ++ extrasRows F a.val b.val) (palettes a.val b.val) bk
        (cuts a.val b.val) (plan a.val b.val) = true) : False := by
  apply boundedFoldWith sh axes eh minF sq bad minC maps (size.trans capOK) upper localBound
  intro L ord backup covered a b sorted len orig caps lower
  have sizeEq : C.length = F.length + (extrasRows F a.val b.val).length := by
    simpa only [List.length_map, len, List.length_append, List.length_range] using congrArg List.length orig
  rcases allChecks a b sorted (sizeEq ▸ size) with fewer | cert
  · exact fewer.not_ge (sizeEq ▸ lower)
  · let R : Raster C F f := ⟨L, sh, ord, covered, backup⟩
    apply menuCert_sound R axes eh bad minC sq len caps book (ps := palettes a.val b.val)
      (cs := cuts a.val b.val) (plan := plan a.val b.val)
    change menuCert F E V (fun v => upper v a.val b.val)
      (ord.map (fun c => (L.origin c).val)) (palettes a.val b.val) bk
        (cuts a.val b.val) (plan a.val b.val) = true
    rw [orig]
    exact cert


def instanceRows : Formula := [
  [1, 3, 5], [6, 8, 11], [12, 11, 15], [16, 2, 18], [4, 12, 21], [3, 1, 22], [1, 17, 8], [1, 9, 19], 
  [24, 12, 23], [23, 21, 13], [3, 27, 29], [21, 14, 7], [6, 29, 5], [1, 30, 33], [26, 25, 34], [25, 3, 14], 
  [1, 36, 9], [34, 13, 32], [28, 18, 33], [27, 31, 38], [3, 26, 18], [39, 37, 25], [4, 31, 1], [37, 32, 2]
]

def masks : List ℕ := [
  1033080, 652700, 652732, 652429, 379261, 653628, 653613, 652684, 911677, 909629, 362356, 378748, 378740, 
  346729, 122509, 640653, 701749, 514365, 894261, 391485, 653869, 915773, 537908, 828725
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem shapeOK : Shape instanceRows := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem axesOK : ∀ d : Fin 24, ∀ p : Fin 3, clauseVar instanceRows d.val p.val < 20 := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem deletionOK : checkDeletes instanceRows masks = true := by
  decide +kernel


def rank : Rank := Prod.fst

def edges0 : List Edge := [
  ⟨0, 0, 0, 13, 0, 877936, true⟩,
  ⟨0, 0, 0, 22, 2, 378224, true⟩,
  ⟨0, 5, 1, 16, 0, 653628, true⟩,
  ⟨0, 6, 0, 7, 0, 395890, true⟩,
  ⟨0, 13, 0, 16, 0, 570772, true⟩,
  ⟨0, 16, 0, 22, 2, 514762, true⟩,
  ⟨1, 0, 1, 3, 1, 1034096, true⟩,
  ⟨1, 0, 1, 10, 0, 910704, true⟩,
  ⟨1, 0, 1, 20, 0, 902512, true⟩,
  ⟨1, 0, 1, 23, 2, 639592, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges0OK : checkedEdges instanceRows rank edges0 = true := by
  decide +kernel


def edges1 : List Edge := [
  ⟨1, 3, 1, 10, 0, 686281, true⟩,
  ⟨1, 3, 1, 15, 1, 669697, true⟩,
  ⟨1, 3, 1, 20, 0, 153737, true⟩,
  ⟨1, 10, 0, 15, 1, 137729, true⟩,
  ⟨1, 10, 0, 23, 2, 624132, true⟩,
  ⟨1, 15, 1, 20, 0, 902652, true⟩,
  ⟨1, 15, 1, 23, 2, 640748, true⟩,
  ⟨1, 20, 0, 23, 2, 632324, true⟩,
  ⟨2, 0, 2, 4, 0, 1033080, true⟩,
  ⟨2, 0, 2, 12, 2, 1034096, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges1OK : checkedEdges instanceRows rank edges1 = true := by
  decide +kernel


def edges2 : List Edge := [
  ⟨2, 4, 0, 22, 0, 671122, true⟩,
  ⟨2, 12, 2, 22, 0, 137866, true⟩,
  ⟨3, 1, 0, 12, 0, 395875, true⟩,
  ⟨3, 11, 2, 12, 0, 395971, true⟩,
  ⟨4, 1, 1, 7, 1, 395875, true⟩,
  ⟨4, 6, 2, 16, 2, 533765, true⟩,
  ⟨5, 1, 2, 2, 1, 652700, true⟩,
  ⟨6, 2, 0, 8, 1, 652732, true⟩,
  ⟨6, 4, 1, 8, 1, 406930, true⟩,
  ⟨6, 4, 1, 9, 2, 408978, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges2OK : checkedEdges instanceRows rank edges2 = true := by
  decide +kernel


def edges3 : List Edge := [
  ⟨6, 4, 1, 17, 1, 271762, true⟩,
  ⟨6, 8, 1, 17, 1, 272690, true⟩,
  ⟨6, 9, 2, 17, 1, 270642, true⟩,
  ⟨7, 2, 2, 11, 1, 395843, true⟩,
  ⟨7, 11, 1, 15, 2, 378477, true⟩,
  ⟨8, 3, 0, 6, 1, 652429, true⟩,
  ⟨9, 3, 2, 18, 1, 153801, true⟩,
  ⟨9, 3, 2, 20, 2, 145409, true⟩,
  ⟨9, 7, 2, 20, 2, 652684, true⟩,
  ⟨9, 18, 1, 20, 2, 636308, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges3OK : checkedEdges instanceRows rank edges3 = true := by
  decide +kernel


def edges4 : List Edge := [
  ⟨10, 4, 2, 9, 1, 776941, true⟩,
  ⟨10, 4, 2, 11, 0, 770669, true⟩,
  ⟨10, 9, 1, 11, 0, 639533, true⟩,
  ⟨11, 5, 2, 9, 0, 394947, true⟩,
  ⟨11, 8, 2, 9, 0, 406994, true⟩,
  ⟨12, 8, 0, 14, 1, 641581, true⟩,
  ⟨12, 8, 0, 15, 0, 535043, true⟩,
  ⟨12, 8, 0, 21, 2, 911677, true⟩,
  ⟨12, 14, 1, 15, 0, 665970, true⟩,
  ⟨13, 10, 1, 20, 1, 886644, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges4OK : checkedEdges instanceRows rank edges4 = true := by
  decide +kernel


def edges5 : List Edge := [
  ⟨13, 14, 0, 19, 0, 383293, true⟩,
  ⟨13, 14, 0, 20, 1, 645004, true⟩,
  ⟨14, 10, 2, 12, 1, 1017716, true⟩,
  ⟨14, 10, 2, 18, 0, 693901, true⟩,
  ⟨14, 12, 1, 18, 0, 137867, true⟩,
  ⟨15, 13, 1, 19, 1, 358717, true⟩,
  ⟨15, 13, 1, 22, 1, 346731, true⟩,
  ⟨16, 13, 2, 18, 2, 566548, true⟩,
  ⟨16, 13, 2, 23, 1, 566790, true⟩,
  ⟨16, 17, 2, 18, 2, 796018, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges5OK : checkedEdges instanceRows rank edges5 = true := by
  decide +kernel


def edges6 : List Edge := [
  ⟨16, 17, 2, 23, 1, 534210, true⟩,
  ⟨16, 18, 2, 23, 1, 154314, true⟩,
  ⟨17, 14, 2, 17, 0, 646797, true⟩,
  ⟨18, 16, 1, 21, 1, 653629, true⟩,
  ⟨18, 16, 1, 23, 0, 31037, true⟩,
  ⟨19, 19, 2, 21, 0, 391485, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges6OK : checkedEdges instanceRows rank edges6 = true := by
  decide +kernel


def edges : List Edge := edges0 ++ edges1 ++ edges2 ++ edges3 ++ edges4 ++ edges5 ++ edges6

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
lemma edgesOK : checkedEdges instanceRows rank edges = true :=
  checkedEdges_append (a := edges0) (b := edges1 ++ edges2 ++ edges3 ++ edges4 ++ edges5 ++ edges6) edges0OK (checkedEdges_append (a := edges1) (b := edges2 ++ edges3 ++ edges4 ++ edges5 ++ edges6) edges1OK (checkedEdges_append (a := edges2) (b := edges3 ++ edges4 ++ edges5 ++ edges6) edges2OK (checkedEdges_append (a := edges3) (b := edges4 ++ edges5 ++ edges6) edges3OK (checkedEdges_append (a := edges4) (b := edges5 ++ edges6) edges4OK (checkedEdges_append (a := edges5) (b := edges6) edges5OK (edges6OK))))))

def incidence : List (List ℕ) := [
  [0, 5, 6, 7, 13, 16, 22], [0, 3, 5, 10, 15, 20, 23], [0, 4, 12, 22], [1, 11, 12], [1, 6, 7, 16], [1, 2], 
  [2, 4, 8, 9, 17], [2, 11, 15], [3, 6], [3, 7, 18, 20], [4, 9, 11], [5, 8, 9], [8, 14, 15, 21], 
  [10, 14, 19, 20], [10, 12, 18], [13, 19, 22], [13, 17, 18, 23], [14, 17], [16, 21, 23], [19, 21]
]

def pairs : List (List (ℕ × ℕ)) := [
  [(0, 13), (0, 22), (5, 16), (6, 7), (13, 16), (16, 22)],
  [(0, 3), (0, 10), (0, 20), (0, 23), (3, 10), (3, 15), (3, 20), (10, 15), (10, 23), (15, 20), (15, 23), (20, 23)],
  [(0, 4), (0, 12), (4, 22), (12, 22)],
  [(1, 12), (11, 12)],
  [(1, 7), (6, 16)],
  [(1, 2)],
  [(2, 8), (4, 8), (4, 9), (4, 17), (8, 17), (9, 17)],
  [(2, 11), (11, 15)],
  [(3, 6)],
  [(3, 18), (3, 20), (7, 20), (18, 20)],
  [(4, 9), (4, 11), (9, 11)],
  [(5, 9), (8, 9)],
  [(8, 14), (8, 15), (8, 21), (14, 15)],
  [(10, 20), (14, 19), (14, 20)],
  [(10, 12), (10, 18), (12, 18)],
  [(13, 19), (13, 22)],
  [(13, 18), (13, 23), (17, 18), (17, 23), (18, 23)],
  [(14, 17)],
  [(16, 21), (16, 23)],
  [(19, 21)]
]

def codes : List ℕ := [
  15467214784790946650195925093556709787197370411916999160848686241316244501299, 
  8201939654309897175836278104782060139606623913816206619461578867227180016162, 
  84510045052334150831310971426, 1301859297015239202, 169020085067549444264424518451, 4581368098, 
  1487056634474074178576170255011160169521698, 1234287710687072802, 4581368098, 
  89461880767339397845230887458, 1229784110791266850, 1301859297015239202, 84511253978153765460485743138, 
  89481223598899976058750181922, 1229784110791266850, 1230065585767981602, 84510045052334150831310971426, 
  4581368098, 1230065585767981602, 4581368098
]


def part (v : ℕ) : List ℕ := incidence.getD v []
def arcs (v : ℕ) : List (ℕ × ℕ) := pairs.getD v []

def codeAt (v i j : ℕ) : ℕ :=
  (codes.getD v 0 >>> (4 * (i * ((part v).length + 1) + j))) % 16


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem incidenceOK : ∀ v : Fin 20, axisRows instanceRows v.val = part v.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem pairsOK : ∀ v : Fin 20, axisEdges edges v.val = arcs v.val := by
  decide +kernel



def slotCodes : List ℕ := [0x7fbfffdfe7fff68fff8, 0x7dfdfff9ffefffd73f8, 0x48e4924922924921920, 0x36db6db6da2db6db6c3, 0x4924923924924464904, 0x2492492492492492442, 0x5b6db65b6db5ab69a2d, 0x36db6db4db2db6db61b, 0x2492492492492452092, 0x49238a4924924324124, 0x36db6db6db4cb6d86db, 0x36db6db6db6d16c36db, 0x491c924464920924924, 0x4923524864824924924, 0x36db69b6d961b6db6db, 0x369b2db6c36db6db6db, 0x472488c904924924924, 0x249248a412492492492, 0x34cb6d86db6db6db6db, 0x248a092492492492492]

def slotIndexAt (v a : ℕ) : ℕ := (slotCodes.getD v 0 >>> (3 * a)) % 8

def upper (v a b : ℕ) : ℕ := codeAt v (slotIndexAt v a) (slotIndexAt v b)


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem slotIndex0 : ∀ a : Fin 25, slotIndexAt 0 a.val = (part 0).idxOf a.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem slotIndex1 : ∀ a : Fin 25, slotIndexAt 1 a.val = (part 1).idxOf a.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem slotIndex2 : ∀ a : Fin 25, slotIndexAt 2 a.val = (part 2).idxOf a.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem slotIndex3 : ∀ a : Fin 25, slotIndexAt 3 a.val = (part 3).idxOf a.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem slotIndex4 : ∀ a : Fin 25, slotIndexAt 4 a.val = (part 4).idxOf a.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem slotIndex5 : ∀ a : Fin 25, slotIndexAt 5 a.val = (part 5).idxOf a.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem slotIndex6 : ∀ a : Fin 25, slotIndexAt 6 a.val = (part 6).idxOf a.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem slotIndex7 : ∀ a : Fin 25, slotIndexAt 7 a.val = (part 7).idxOf a.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem slotIndex8 : ∀ a : Fin 25, slotIndexAt 8 a.val = (part 8).idxOf a.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem slotIndex9 : ∀ a : Fin 25, slotIndexAt 9 a.val = (part 9).idxOf a.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem slotIndex10 : ∀ a : Fin 25, slotIndexAt 10 a.val = (part 10).idxOf a.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem slotIndex11 : ∀ a : Fin 25, slotIndexAt 11 a.val = (part 11).idxOf a.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem slotIndex12 : ∀ a : Fin 25, slotIndexAt 12 a.val = (part 12).idxOf a.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem slotIndex13 : ∀ a : Fin 25, slotIndexAt 13 a.val = (part 13).idxOf a.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem slotIndex14 : ∀ a : Fin 25, slotIndexAt 14 a.val = (part 14).idxOf a.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem slotIndex15 : ∀ a : Fin 25, slotIndexAt 15 a.val = (part 15).idxOf a.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem slotIndex16 : ∀ a : Fin 25, slotIndexAt 16 a.val = (part 16).idxOf a.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem slotIndex17 : ∀ a : Fin 25, slotIndexAt 17 a.val = (part 17).idxOf a.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem slotIndex18 : ∀ a : Fin 25, slotIndexAt 18 a.val = (part 18).idxOf a.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem slotIndex19 : ∀ a : Fin 25, slotIndexAt 19 a.val = (part 19).idxOf a.val := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma slotIndices (v : Fin 20) (a : Fin 25) :
    slotIndexAt v.val a.val = (part v.val).idxOf a.val := by
  have within := v.isLt
  have indices : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨ v.val = 5 ∨ v.val = 6 ∨ v.val = 7 ∨ v.val = 8 ∨ v.val = 9 ∨ v.val = 10 ∨ v.val = 11 ∨ v.val = 12 ∨ v.val = 13 ∨ v.val = 14 ∨ v.val = 15 ∨ v.val = 16 ∨ v.val = 17 ∨ v.val = 18 ∨ v.val = 19 := by omega
  rcases indices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact slotIndex0 a
  · rw [h]; exact slotIndex1 a
  · rw [h]; exact slotIndex2 a
  · rw [h]; exact slotIndex3 a
  · rw [h]; exact slotIndex4 a
  · rw [h]; exact slotIndex5 a
  · rw [h]; exact slotIndex6 a
  · rw [h]; exact slotIndex7 a
  · rw [h]; exact slotIndex8 a
  · rw [h]; exact slotIndex9 a
  · rw [h]; exact slotIndex10 a
  · rw [h]; exact slotIndex11 a
  · rw [h]; exact slotIndex12 a
  · rw [h]; exact slotIndex13 a
  · rw [h]; exact slotIndex14 a
  · rw [h]; exact slotIndex15 a
  · rw [h]; exact slotIndex16 a
  · rw [h]; exact slotIndex17 a
  · rw [h]; exact slotIndex18 a
  · rw [h]; exact slotIndex19 a

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart0_0 : ∀ j : Fin 8, quickJoinChecks (slots (part 0) 24 0 j.val) (arcs 0) (codeAt 0 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart0_1 : ∀ j : Fin 8, quickJoinChecks (slots (part 0) 24 1 j.val) (arcs 0) (codeAt 0 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart0_2 : ∀ j : Fin 8, quickJoinChecks (slots (part 0) 24 2 j.val) (arcs 0) (codeAt 0 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart0_3 : ∀ j : Fin 8, quickJoinChecks (slots (part 0) 24 3 j.val) (arcs 0) (codeAt 0 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart0_4 : ∀ j : Fin 8, quickJoinChecks (slots (part 0) 24 4 j.val) (arcs 0) (codeAt 0 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart0_5 : ∀ j : Fin 8, quickJoinChecks (slots (part 0) 24 5 j.val) (arcs 0) (codeAt 0 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart0_6 : ∀ j : Fin 8, quickJoinChecks (slots (part 0) 24 6 j.val) (arcs 0) (codeAt 0 6 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart0_7 : ∀ j : Fin 8, quickJoinChecks (slots (part 0) 24 7 j.val) (arcs 0) (codeAt 0 7 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart0 (i j : Fin 8) : quickJoinChecks (slots (part 0) 24 i.val j.val) (arcs 0) (codeAt 0 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
  rcases indices with h | h | h | h | h | h | h | h
  · rw [h]; exact checkPart0_0 j
  · rw [h]; exact checkPart0_1 j
  · rw [h]; exact checkPart0_2 j
  · rw [h]; exact checkPart0_3 j
  · rw [h]; exact checkPart0_4 j
  · rw [h]; exact checkPart0_5 j
  · rw [h]; exact checkPart0_6 j
  · rw [h]; exact checkPart0_7 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart1_0 : ∀ j : Fin 8, quickJoinChecks (slots (part 1) 24 0 j.val) (arcs 1) (codeAt 1 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart1_1 : ∀ j : Fin 8, quickJoinChecks (slots (part 1) 24 1 j.val) (arcs 1) (codeAt 1 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart1_2 : ∀ j : Fin 8, quickJoinChecks (slots (part 1) 24 2 j.val) (arcs 1) (codeAt 1 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart1_3 : ∀ j : Fin 8, quickJoinChecks (slots (part 1) 24 3 j.val) (arcs 1) (codeAt 1 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart1_4 : ∀ j : Fin 8, quickJoinChecks (slots (part 1) 24 4 j.val) (arcs 1) (codeAt 1 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart1_5 : ∀ j : Fin 8, quickJoinChecks (slots (part 1) 24 5 j.val) (arcs 1) (codeAt 1 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart1_6 : ∀ j : Fin 8, quickJoinChecks (slots (part 1) 24 6 j.val) (arcs 1) (codeAt 1 6 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart1_7 : ∀ j : Fin 8, quickJoinChecks (slots (part 1) 24 7 j.val) (arcs 1) (codeAt 1 7 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart1 (i j : Fin 8) : quickJoinChecks (slots (part 1) 24 i.val j.val) (arcs 1) (codeAt 1 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
  rcases indices with h | h | h | h | h | h | h | h
  · rw [h]; exact checkPart1_0 j
  · rw [h]; exact checkPart1_1 j
  · rw [h]; exact checkPart1_2 j
  · rw [h]; exact checkPart1_3 j
  · rw [h]; exact checkPart1_4 j
  · rw [h]; exact checkPart1_5 j
  · rw [h]; exact checkPart1_6 j
  · rw [h]; exact checkPart1_7 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart2 : ∀ i j : Fin 5, quickJoinChecks (slots (part 2) 24 i.val j.val) (arcs 2) (codeAt 2 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart3 : ∀ i j : Fin 4, quickJoinChecks (slots (part 3) 24 i.val j.val) (arcs 3) (codeAt 3 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart4 : ∀ i j : Fin 5, quickJoinChecks (slots (part 4) 24 i.val j.val) (arcs 4) (codeAt 4 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart5 : ∀ i j : Fin 3, quickJoinChecks (slots (part 5) 24 i.val j.val) (arcs 5) (codeAt 5 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart6_0 : ∀ j : Fin 6, quickJoinChecks (slots (part 6) 24 0 j.val) (arcs 6) (codeAt 6 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart6_1 : ∀ j : Fin 6, quickJoinChecks (slots (part 6) 24 1 j.val) (arcs 6) (codeAt 6 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart6_2 : ∀ j : Fin 6, quickJoinChecks (slots (part 6) 24 2 j.val) (arcs 6) (codeAt 6 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart6_3 : ∀ j : Fin 6, quickJoinChecks (slots (part 6) 24 3 j.val) (arcs 6) (codeAt 6 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart6_4 : ∀ j : Fin 6, quickJoinChecks (slots (part 6) 24 4 j.val) (arcs 6) (codeAt 6 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart6_5 : ∀ j : Fin 6, quickJoinChecks (slots (part 6) 24 5 j.val) (arcs 6) (codeAt 6 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart6 (i j : Fin 6) : quickJoinChecks (slots (part 6) 24 i.val j.val) (arcs 6) (codeAt 6 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases indices with h | h | h | h | h | h
  · rw [h]; exact checkPart6_0 j
  · rw [h]; exact checkPart6_1 j
  · rw [h]; exact checkPart6_2 j
  · rw [h]; exact checkPart6_3 j
  · rw [h]; exact checkPart6_4 j
  · rw [h]; exact checkPart6_5 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart7 : ∀ i j : Fin 4, quickJoinChecks (slots (part 7) 24 i.val j.val) (arcs 7) (codeAt 7 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart8 : ∀ i j : Fin 3, quickJoinChecks (slots (part 8) 24 i.val j.val) (arcs 8) (codeAt 8 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart9 : ∀ i j : Fin 5, quickJoinChecks (slots (part 9) 24 i.val j.val) (arcs 9) (codeAt 9 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart10 : ∀ i j : Fin 4, quickJoinChecks (slots (part 10) 24 i.val j.val) (arcs 10) (codeAt 10 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart11 : ∀ i j : Fin 4, quickJoinChecks (slots (part 11) 24 i.val j.val) (arcs 11) (codeAt 11 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart12 : ∀ i j : Fin 5, quickJoinChecks (slots (part 12) 24 i.val j.val) (arcs 12) (codeAt 12 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart13 : ∀ i j : Fin 5, quickJoinChecks (slots (part 13) 24 i.val j.val) (arcs 13) (codeAt 13 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14 : ∀ i j : Fin 4, quickJoinChecks (slots (part 14) 24 i.val j.val) (arcs 14) (codeAt 14 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart15 : ∀ i j : Fin 4, quickJoinChecks (slots (part 15) 24 i.val j.val) (arcs 15) (codeAt 15 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart16 : ∀ i j : Fin 5, quickJoinChecks (slots (part 16) 24 i.val j.val) (arcs 16) (codeAt 16 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart17 : ∀ i j : Fin 3, quickJoinChecks (slots (part 17) 24 i.val j.val) (arcs 17) (codeAt 17 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart18 : ∀ i j : Fin 4, quickJoinChecks (slots (part 18) 24 i.val j.val) (arcs 18) (codeAt 18 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart19 : ∀ i j : Fin 3, quickJoinChecks (slots (part 19) 24 i.val j.val) (arcs 19) (codeAt 19 i.val j.val) = true := by
  decide +kernel



set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
lemma localBounds (v : Fin 20) (a b : Fin 25) :
    joinChecks (withExtras instanceRows v.val a.val b.val) (axisEdges edges v.val) (upper v.val a.val b.val) = true := by
  rw [← quickJoinChecks_eq]
  unfold upper
  rw [slotIndices v a, slotIndices v b]
  rw [← slots_eq, incidenceOK v, pairsOK v]
  have within := v.isLt
  have indices : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨ v.val = 5 ∨ v.val = 6 ∨ v.val = 7 ∨ v.val = 8 ∨ v.val = 9 ∨ v.val = 10 ∨ v.val = 11 ∨ v.val = 12 ∨ v.val = 13 ∨ v.val = 14 ∨ v.val = 15 ∨ v.val = 16 ∨ v.val = 17 ∨ v.val = 18 ∨ v.val = 19 := by omega
  rcases indices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact checkPart0 ⟨(part 0).idxOf a.val, slotIndex _ _⟩ ⟨(part 0).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart1 ⟨(part 1).idxOf a.val, slotIndex _ _⟩ ⟨(part 1).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart2 ⟨(part 2).idxOf a.val, slotIndex _ _⟩ ⟨(part 2).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart3 ⟨(part 3).idxOf a.val, slotIndex _ _⟩ ⟨(part 3).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart4 ⟨(part 4).idxOf a.val, slotIndex _ _⟩ ⟨(part 4).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart5 ⟨(part 5).idxOf a.val, slotIndex _ _⟩ ⟨(part 5).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart6 ⟨(part 6).idxOf a.val, slotIndex _ _⟩ ⟨(part 6).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart7 ⟨(part 7).idxOf a.val, slotIndex _ _⟩ ⟨(part 7).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart8 ⟨(part 8).idxOf a.val, slotIndex _ _⟩ ⟨(part 8).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart9 ⟨(part 9).idxOf a.val, slotIndex _ _⟩ ⟨(part 9).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart10 ⟨(part 10).idxOf a.val, slotIndex _ _⟩ ⟨(part 10).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart11 ⟨(part 11).idxOf a.val, slotIndex _ _⟩ ⟨(part 11).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart12 ⟨(part 12).idxOf a.val, slotIndex _ _⟩ ⟨(part 12).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart13 ⟨(part 13).idxOf a.val, slotIndex _ _⟩ ⟨(part 13).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart14 ⟨(part 14).idxOf a.val, slotIndex _ _⟩ ⟨(part 14).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart15 ⟨(part 15).idxOf a.val, slotIndex _ _⟩ ⟨(part 15).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart16 ⟨(part 16).idxOf a.val, slotIndex _ _⟩ ⟨(part 16).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart17 ⟨(part 17).idxOf a.val, slotIndex _ _⟩ ⟨(part 17).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart18 ⟨(part 18).idxOf a.val, slotIndex _ _⟩ ⟨(part 18).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart19 ⟨(part 19).idxOf a.val, slotIndex _ _⟩ ⟨(part 19).idxOf b.val, slotIndex _ _⟩



def library : CoreBook := []

set_option maxRecDepth 16384 in
lemma checkedLibrary : validateBook library = true := by
  simp only [validateBook, library, List.all_cons, List.all_nil, Bool.true_and]

def cutBook : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  
]

def cutAt (a b : ℕ) : List CoreCut :=
  let picks := ((cutBook.find? fun q => q.1 == a && q.2.1 == b).map fun q => q.2.2).getD []
  picks.map fun p =>
    let clauses := (library.getD p.2 ([], [])).1
    ⟨unpackN 5 p.1 clauses.length, clauses.flatMap (fun row => row.map (· / 2)), p.2⟩


def menu1 : List ℕ := [34,18,49]

def D5_8P : List ℕ := [0x27daf67afff913d530d,0xa7daf67afff903d530d]

def D5_8M : List (ℕ × List ℕ) := [
  (12, menu1), (4, [2,49])
]

def D8_16P : List ℕ := (unpackN 78 0xe5f6bd9ebffe40f54c3787daf67afff913d530df44c8824f20234fc0807681509850006ec2acf20a0542794009cb03b3cb6e8ddb853006ec2acf2 6)

def D8_16M : List (ℕ × List ℕ) := [
  (4, [930,850,242,1009]), (12, [514,258,769]), (18, [194,50,241])
]

def D8_20P : List ℕ := [0x107daf67afff913d530d,0x117daf67afff903d530d,0x2ab1409bd08672a56d43,0x22b1509bd08672a56d43]

def D8_20M : List (ℕ × List ℕ) := [
  (1, [130,66,193]), (12, menu1), (4, [2,49])
]

def D9_20P : List ℕ := [0x114ebf642f798d5a92bc,0x26b1509bd08672a56d43]

def D9_20M : List (ℕ × List ℕ) := [
  (1, menu1)
]

def D11_20P : List ℕ := [0x2bb1409bd08672a56d43,0x1c4eaf642f798d5a92bc]

def D11_20M : List (ℕ × List ℕ) := [
  (1, menu1)
]

def D12_20P : List ℕ := [0x174ebf642f798d5a92bc,0x1f4eaf642f798d5a92bc]

def D12_20M : List (ℕ × List ℕ) := [
  (1, menu1)
]

def D13_20P : List ℕ := [0x1ce1537646216edaa6f2,0x175ecfe1afff1125590d,0x275eafe12ff90d2718ad,0x1112408938808d270801]

def D13_20M : List (ℕ × List ℕ) := [
  (9, [162,82,241]), (13, [194,50,241])
]

def D14_20P : List ℕ := [0x2cb1409bd08672a56d43,0x1b4eaf642f798d5a92bc]

def D14_20M : List (ℕ × List ℕ) := [
  (1, menu1)
]

def D16_20P : List ℕ := (unpackN 78 0x8ec5426f4219ca95b50d66d45a6034290585ab4857abf84bfe4349c603515ecfe12ff90d2718ad99b496980d0a41616ad144ebf642f798d5a92bc 6)

def D16_20M : List (ℕ × List ℕ) := [
  (1, [514,18,529]), (9, [322,162,481]), (13, [386,98,481])
]

def D20_24P : List ℕ := [0x24ebf642f798d5a92bc,0x34eaf642f798d5a92bc]

def D20_24M : List (ℕ × List ℕ) := [
  (1, menu1)
]


def table : List (ℕ × ℕ × List ℕ × List (ℕ × List ℕ)) := [
  (5, 8, D5_8P, D5_8M),
  (8, 16, D8_16P, D8_16M),
  (8, 20, D8_20P, D8_20M),
  (9, 20, D9_20P, D9_20M),
  (11, 20, D11_20P, D11_20M),
  (12, 20, D12_20P, D12_20M),
  (13, 20, D13_20P, D13_20M),
  (14, 20, D14_20P, D14_20M),
  (16, 20, D16_20P, D16_20M),
  (20, 24, D20_24P, D20_24M)
]

def getCell (a b : ℕ) : List ℕ × List (ℕ × List ℕ) :=
  ((table.find? fun q => q.1 == a && q.2.1 == b).map fun q => q.2.2).getD ([], [])

def palettes (a b : ℕ) : List ℕ := (getCell a b).1
def plans (a b : ℕ) : MenuPlan :=
  let encoded := (getCell a b).2
  let missing := (List.range 20).filter (fun j => !(encoded.map Prod.fst).contains j)
  (missing.map (fun j => (j, [(upper j a b, 0)]))) ++
    (encoded.map (fun r => (r.1, r.2.map (fun d => (d % 16, d >>> 4)))))

def branchOK (a b : ℕ) : Bool :=
  menuCert instanceRows edges 20 (fun j => upper j a b) (List.range 24 ++ extrasRows instanceRows a b)
    (palettes a b) library (cutAt a b) (plans a b)


def g0 : List (ℕ × ℕ) := [(9, 20), (11, 20), (12, 20), (14, 20), (20, 24)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem g0OK : (g0.all fun p => branchOK p.1 p.2) = true := by
  decide +kernel


def g5 : List (ℕ × ℕ) := [(5, 8), (8, 20), (13, 20), (16, 20), (8, 16)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem g5OK : (g5.all fun p => branchOK p.1 p.2) = true := by
  decide +kernel



def hardPairs : List (ℕ × ℕ) := g0 ++ g5

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
lemma hardOK : (hardPairs.all fun p => branchOK p.1 p.2) = true := by
  simp only [hardPairs, List.all_append, g0OK, g5OK, Bool.true_and]

def easy (a b : ℕ) : Prop :=
  a ≤ b → (a, b) ∉ hardPairs → 24 + (extrasRows instanceRows a b).length ≤ 26 →
  ((Finset.range 20).sum fun i => upper i a b) < 24 + (extrasRows instanceRows a b).length

instance (a b : ℕ) : Decidable (easy a b) := by unfold easy; infer_instance


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy0 : ∀ b : Fin 25, easy 0 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy1 : ∀ b : Fin 25, easy 1 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy2 : ∀ b : Fin 25, easy 2 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy3 : ∀ b : Fin 25, easy 3 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy4 : ∀ b : Fin 25, easy 4 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy5 : ∀ b : Fin 25, easy 5 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy6 : ∀ b : Fin 25, easy 6 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy7 : ∀ b : Fin 25, easy 7 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy8 : ∀ b : Fin 25, easy 8 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy9 : ∀ b : Fin 25, easy 9 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy10 : ∀ b : Fin 25, easy 10 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy11 : ∀ b : Fin 25, easy 11 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy12 : ∀ b : Fin 25, easy 12 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy13 : ∀ b : Fin 25, easy 13 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy14 : ∀ b : Fin 25, easy 14 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy15 : ∀ b : Fin 25, easy 15 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy16 : ∀ b : Fin 25, easy 16 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy17 : ∀ b : Fin 25, easy 17 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy18 : ∀ b : Fin 25, easy 18 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy19 : ∀ b : Fin 25, easy 19 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy20 : ∀ b : Fin 25, easy 20 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy21 : ∀ b : Fin 25, easy 21 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy22 : ∀ b : Fin 25, easy 22 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy23 : ∀ b : Fin 25, easy 23 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem easy24 : ∀ b : Fin 25, easy 24 b.val := by
  decide +kernel



set_option maxRecDepth 16384 in
lemma allEasy (a b : Fin 25) : easy a.val b.val := by
  have within := a.isLt
  have indices : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 7 ∨ a.val = 8 ∨ a.val = 9 ∨ a.val = 10 ∨ a.val = 11 ∨ a.val = 12 ∨ a.val = 13 ∨ a.val = 14 ∨ a.val = 15 ∨ a.val = 16 ∨ a.val = 17 ∨ a.val = 18 ∨ a.val = 19 ∨ a.val = 20 ∨ a.val = 21 ∨ a.val = 22 ∨ a.val = 23 ∨ a.val = 24 := by omega
  rcases indices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact easy0 b
  · rw [h]; exact easy1 b
  · rw [h]; exact easy2 b
  · rw [h]; exact easy3 b
  · rw [h]; exact easy4 b
  · rw [h]; exact easy5 b
  · rw [h]; exact easy6 b
  · rw [h]; exact easy7 b
  · rw [h]; exact easy8 b
  · rw [h]; exact easy9 b
  · rw [h]; exact easy10 b
  · rw [h]; exact easy11 b
  · rw [h]; exact easy12 b
  · rw [h]; exact easy13 b
  · rw [h]; exact easy14 b
  · rw [h]; exact easy15 b
  · rw [h]; exact easy16 b
  · rw [h]; exact easy17 b
  · rw [h]; exact easy18 b
  · rw [h]; exact easy19 b
  · rw [h]; exact easy20 b
  · rw [h]; exact easy21 b
  · rw [h]; exact easy22 b
  · rw [h]; exact easy23 b
  · rw [h]; exact easy24 b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
lemma allPairs (a b : Fin 25) (introOrder : a.val ≤ b.val)
    (sz : 24 + (extrasRows instanceRows a.val b.val).length ≤ 26) :
    ((Finset.range 20).sum fun i => upper i a.val b.val) < 24 + (extrasRows instanceRows a.val b.val).length ∨
    branchOK a.val b.val = true := by
  by_cases h : (a.val, b.val) ∈ hardPairs
  · exact Or.inr (List.all_eq_true.mp hardOK (a.val,b.val) h)
  · exact Or.inl (allEasy a b introOrder h sz)


end PEqualNP.Outside.L_lib_27721_aux

theorem PEqualNP.Outside.L_lib_27721 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 5], [6, 8, 11], [12, 11, 15], [16, 2, 18], [4, 12, 21], [3, 1, 22], [1, 17, 8], [1, 9, 19], [24, 12, 23], [23, 21, 13], [3, 27, 29], [21, 14, 7], [6, 29, 5], [1, 30, 33], [26, 25, 34], [25, 3, 14], [1, 36, 9], [34, 13, 32], [28, 18, 33], [27, 31, 38], [3, 26, 18], [39, 37, 25], [4, 31, 1], [37, 32, 2]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 26) := by
  intro obstruction
  obtain ⟨C, f, ⟨sq, bad, minC, mapping⟩, size⟩ := obstruction PEqualNP.Outside.L_lib_27721_aux.instanceRows rfl
  exact PEqualNP.Outside.L_lib_27721_aux.menuFoldImpossible PEqualNP.Outside.L_lib_27721_aux.shapeOK PEqualNP.Outside.L_lib_27721_aux.axesOK PEqualNP.Outside.L_lib_27721_aux.edgesOK
    (PEqualNP.Outside.L_lib_27721_aux.deletions_sound PEqualNP.Outside.L_lib_27721_aux.deletionOK) sq bad minC mapping size (by decide)
    PEqualNP.Outside.L_lib_27721_aux.upper PEqualNP.Outside.L_lib_27721_aux.palettes PEqualNP.Outside.L_lib_27721_aux.library PEqualNP.Outside.L_lib_27721_aux.checkedLibrary PEqualNP.Outside.L_lib_27721_aux.cutAt PEqualNP.Outside.L_lib_27721_aux.plans
    PEqualNP.Outside.L_lib_27721_aux.localBounds PEqualNP.Outside.L_lib_27721_aux.allPairs
