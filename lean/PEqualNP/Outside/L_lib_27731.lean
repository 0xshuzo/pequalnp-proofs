import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27731_aux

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

lemma edgeOccurrence {C F : Formula} {f : ℕ → ℕ} (L : Lift C F f) (sh : Shape F)
    (unsat : ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < C.length → good C A c)
    (R : Rank) (e : Edge) (he : ValidEdge F R e) :
    ∃ a b : Occ C, origPos L a = e.parent ∧ origPos L b = e.child ∧ localVar a = localVar b := by
  obtain ⟨i, j, hi, hj, h⟩ := sharing L sh unsat e he
  have ei : origPos L (i, e.lp) = e.left := by simp [origPos, Edge.left, hi]
  have ej : origPos L (j, e.hp) = e.right := by simp [origPos, Edge.right, hj]
  cases p : e.hiChild
  · exact ⟨(j, e.hp), (i, e.lp), by simpa [Edge.parent, p] using ej,
      by simpa [Edge.child, p] using ei, h.symm⟩
  · exact ⟨(i, e.lp), (j, e.hp), by simpa [Edge.parent, p] using ei,
      by simpa [Edge.child, p] using ej, h⟩

lemma charge_bound {C F : Formula} {f : ℕ → ℕ} (R : Rank) (E : List Edge)
    (nodes : (E.map Edge.child).Nodup)
    (edges : ∀ i : Fin E.length, ValidEdge F R E[i.val])
    (sh : Shape F) (sq : square C)
    (bad : ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < C.length → good C A c)
    (hm : mapsInto C F f) : E.length ≤ 2 * C.length := by
  classical
  let L := availableLift hm
  let rank (z : Occ C) := R (origPos L z)
  have used (u : Fin C.length) : ∃ z : Occ C, localVar z = u.val := by
    obtain ⟨c, hc, p, hp, h⟩ := sq.2 u.val u.isLt
    exact ⟨(⟨c, hc⟩, ⟨p, (liftedWidth L sh ⟨c, hc⟩) ▸ hp⟩), h⟩
  have low (u : Fin C.length) :
      ∃ z : Occ C, localVar z = u.val ∧ ∀ w : Occ C, localVar w = u.val → rank z ≤ rank w := by
    have existsRank : ∃ k : ℕ, ∃ z : Occ C, localVar z = u.val ∧ rank z = k := by
      obtain ⟨z, hz⟩ := used u
      exact ⟨rank z, z, hz, rfl⟩
    obtain ⟨z, hz, hrank⟩ := Nat.find_spec existsRank
    refine ⟨z, hz, fun w hw => ?_⟩
    rw [hrank]
    exact Nat.find_min' existsRank ⟨w, hw, rfl⟩
  choose root hr hmin using low
  have pick (i : Fin E.length) :
      ∃ a b : Occ C, origPos L a = (E[i.val]).parent ∧ origPos L b = (E[i.val]).child ∧
        localVar a = localVar b := edgeOccurrence L sh bad R E[i.val] (edges i)
  choose pa ch hp hc hv using pick
  let enc : Sum (Fin C.length) (Fin E.length) → Occ C := Sum.elim root ch
  have inject : Function.Injective enc := by
    intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        have hh : root i = root j := h
        exact congrArg Sum.inl (Fin.ext ((hr i).symm.trans ((congrArg localVar hh).trans (hr j))))
      | inr j =>
        have hh : root i = ch j := h
        have hs : localVar (pa j) = i.val := (hv j).trans (by rw [← hh]; exact hr i)
        have hl : rank (pa j) < rank (ch j) := by
          simpa only [rank, hp j, hc j] using (edges j).2.2.2.1
        have hg := hmin i _ hs
        rw [hh] at hg
        exact (hl.not_ge hg).elim
    | inr i =>
      cases b with
      | inl j =>
        have hh : root j = ch i := h.symm
        have hs : localVar (pa i) = j.val := (hv i).trans (by rw [← hh]; exact hr j)
        have hl : rank (pa i) < rank (ch i) := by
          simpa only [rank, hp i, hc i] using (edges i).2.2.2.1
        have hg := hmin j _ hs
        rw [hh] at hg
        exact (hl.not_ge hg).elim
      | inr j =>
        have hh : ch i = ch j := h
        have keys : (E[i.val]).child = (E[j.val]).child :=
          (hc i).symm.trans ((congrArg (origPos L) hh).trans (hc j))
        have i' : i.val < (E.map Edge.child).length := by simpa using i.isLt
        have j' : j.val < (E.map Edge.child).length := by simpa using j.isLt
        have heq : (E.map Edge.child)[i.val]'i' = (E.map Edge.child)[j.val]'j' := by
          simpa only [List.getElem_map] using keys
        have he := List.nodup_iff_injective_getElem.mp nodes
          (a₁ := ⟨i.val, i'⟩) (a₂ := ⟨j.val, j'⟩) heq
        have he' : i.val = j.val :=
          congrArg (fun q : Fin (E.map Edge.child).length => q.val) he
        exact congrArg Sum.inr (Fin.ext he')
  have hc := Fintype.card_le_of_injective enc inject
  simp [Occ] at hc
  omega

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
    (finish : ∀ (L : Lift C F f) (ord : List (Fin C.length)) (fallback : Fin C.length)
      (_ : ∀ c : Fin C.length, c ∈ ord) (a b : Fin (F.length + 1)),
      ord.length = C.length →
      ord.map (fun c => (L.origin c).val) = List.range F.length ++ extrasRows F a.val b.val →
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
  let ord := List.ofFn rep ++ rest.toList
  have allC (c : Fin C.length) : c ∈ ord := by
    by_cases h : ∃ a, rep a = c
    · exact List.mem_append_left _ (List.mem_ofFn.mpr h)
    · exact List.mem_append_right _ (Finset.mem_toList.mpr (by simp [rest, h]))
  let origin (c : Fin C.length) := (L.origin c).val
  obtain ⟨a, b, pad⟩ := twoExtras (xs := rest.toList.map origin) (n := F.length)
    (by simp only [List.length_map, count]; omega)
    (fun j hj => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hj; exact (L.origin c).isLt)
  have cLen : C.length = F.length + (extrasRows F a.val b.val).length := by
    change _ = _ + ([a.val, b.val].filter _).length
    rw [← pad, List.length_map, count]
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
  have orderLen : ord.length = C.length := by simp [ord, count]; omega
  have orderSrc : ord.map origin = List.range F.length ++ extrasRows F a.val b.val := by
    rw [List.map_append, first, pad]
    rfl
  exact finish L ord fallback allC a b orderLen orderSrc (ha.trans (hb.trans hc))

lemma boundedFoldImpossible {C F : Formula} {f : ℕ → ℕ} {V : ℕ} {R : Rank} {E : List Edge}
    (sh : Shape F) (axes : ∀ (d : Fin F.length) (p : Fin 3), clauseVar F d.val p.val < V)
    (eh : checkedEdges F R E = true) (minF : Minimal F) (sq : square C)
    (bad : Unsat C) (minC : Minimal C) (maps : mapsInto C F f) (size : C.length ≤ F.length + 2)
    (upper : ℕ → ℕ → ℕ → ℕ)
    (localBound : ∀ (v : Fin V) (a b : Fin (F.length + 1)),
      joinChecks (withExtras F v.val a.val b.val) (axisEdges E v.val) (upper v.val a.val b.val) = true)
    (sumBound : ∀ a b : Fin (F.length + 1),
      ((Finset.range V).sum fun v => upper v a.val b.val) <
        F.length + (extrasRows F a.val b.val).length) : False := by
  apply boundedFoldWith sh axes eh minF sq bad minC maps size upper localBound
  intro L ord _ _ a b len eq lower
  have sizeEq : C.length = F.length + (extrasRows F a.val b.val).length := by
    simpa only [List.length_map, len, List.length_append, List.length_range] using congrArg List.length eq
  exact (sumBound a b).not_ge (sizeEq ▸ lower)

def instanceRows : Formula := [
  [1, 2, 5], [6, 9, 2], [10, 13, 14], [16, 18, 21], [6, 12, 23], [18, 15, 24], [11, 19, 6], [24, 27, 12], 
  [29, 6, 20], [31, 11, 4], [11, 3, 32], [35, 36, 0], [38, 40, 6], [43, 21, 19], [31, 44, 34], 
  [36, 15, 38], [29, 35, 42], [25, 27, 39], [36, 20, 39], [44, 37, 16], [23, 20, 24], [45, 19, 29], 
  [46, 36, 24], [43, 21, 11], [28, 39, 10], [7, 28, 46], [41, 35, 38], [8, 44, 32]
]

def masks : List ℕ := [
  14921773, 14921775, 8482395, 2390936, 3177747, 1081115, 1080603, 9465627, 3174675, 14856249, 14856255, 
  14856252, 14921767, 12693548, 14889001, 12663529, 14760041, 12649001, 13968736, 13706592, 13707880, 
  10696809, 15186668, 5618374, 1146214, 6730380, 7778948, 14921791
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem shapeOK : Shape instanceRows := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem axesOK : ∀ d : Fin 28, ∀ p : Fin 3, clauseVar instanceRows d.val p.val < 24 := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem deletionOK : checkDeletes instanceRows masks = true := by
  decide +kernel


def rank : Rank := Prod.fst

def edges0 : List Edge := [
  ⟨0, 0, 0, 11, 2, 1927122, true⟩,
  ⟨1, 0, 1, 1, 2, 14923821, true⟩,
  ⟨1, 0, 1, 10, 1, 14858301, true⟩,
  ⟨2, 0, 2, 9, 2, 1918866, true⟩,
  ⟨3, 1, 0, 12, 2, 1855440, true⟩,
  ⟨3, 4, 0, 6, 2, 1146131, true⟩,
  ⟨3, 4, 0, 12, 2, 1662611, true⟩,
  ⟨3, 6, 2, 8, 1, 9113331, true⟩,
  ⟨3, 6, 2, 12, 2, 1921014, true⟩,
  ⟨3, 6, 2, 25, 0, 5618404, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges0OK : checkedEdges instanceRows rank edges0 = true := by
  decide +kernel


def edges1 : List Edge := [
  ⟨3, 12, 2, 25, 0, 6797412, true⟩,
  ⟨4, 1, 1, 27, 0, 14921775, true⟩,
  ⟨5, 2, 0, 6, 0, 13741639, true⟩,
  ⟨5, 2, 0, 24, 2, 8482395, true⟩,
  ⟨5, 6, 0, 9, 1, 14858249, true⟩,
  ⟨5, 6, 0, 10, 0, 14858271, true⟩,
  ⟨5, 6, 0, 23, 2, 11164953, true⟩,
  ⟨5, 6, 0, 24, 2, 8412441, true⟩,
  ⟨6, 2, 1, 4, 1, 15696556, true⟩,
  ⟨6, 2, 1, 7, 2, 7329964, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges1OK : checkedEdges instanceRows rank edges1 = true := by
  decide +kernel


def edges2 : List Edge := [
  ⟨6, 4, 1, 7, 2, 7331206, true⟩,
  ⟨7, 2, 2, 15, 1, 9514579, true⟩,
  ⟨7, 5, 1, 15, 1, 10697243, true⟩,
  ⟨8, 3, 0, 19, 2, 13347943, true⟩,
  ⟨9, 3, 1, 6, 1, 13739111, true⟩,
  ⟨9, 5, 0, 6, 1, 8364262, true⟩,
  ⟨9, 5, 0, 13, 2, 4187590, true⟩,
  ⟨9, 5, 0, 21, 1, 6153670, true⟩,
  ⟨9, 6, 1, 13, 2, 3136926, true⟩,
  ⟨9, 6, 1, 21, 1, 7264396, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges2OK : checkedEdges instanceRows rank edges2 = true := by
  decide +kernel


def edges3 : List Edge := [
  ⟨10, 3, 2, 13, 1, 11518879, true⟩,
  ⟨10, 8, 2, 18, 1, 7731654, true⟩,
  ⟨10, 8, 2, 20, 1, 8245638, true⟩,
  ⟨10, 13, 1, 18, 1, 5618022, true⟩,
  ⟨10, 18, 1, 23, 1, 11256127, true⟩,
  ⟨11, 4, 2, 20, 0, 15180140, true⟩,
  ⟨12, 5, 2, 7, 0, 1920502, true⟩,
  ⟨12, 5, 2, 17, 0, 1928694, true⟩,
  ⟨12, 5, 2, 20, 2, 4081043, true⟩,
  ⟨12, 7, 0, 22, 2, 15114911, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges3OK : checkedEdges instanceRows rank edges3 = true := by
  decide +kernel


def edges4 : List Edge := [
  ⟨12, 17, 0, 22, 2, 15106719, true⟩,
  ⟨12, 20, 2, 22, 2, 15117023, true⟩,
  ⟨13, 7, 1, 17, 1, 2874839, true⟩,
  ⟨14, 8, 0, 16, 0, 9416703, true⟩,
  ⟨14, 8, 0, 24, 0, 9514879, true⟩,
  ⟨14, 16, 0, 24, 0, 15800364, true⟩,
  ⟨14, 21, 2, 24, 0, 10721343, true⟩,
  ⟨14, 21, 2, 25, 1, 10036595, true⟩,
  ⟨14, 24, 0, 25, 1, 10028819, true⟩,
  ⟨15, 9, 0, 14, 0, 1918870, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges4OK : checkedEdges instanceRows rank edges4 = true := by
  decide +kernel


def edges5 : List Edge := [
  ⟨16, 10, 2, 27, 2, 14856255, true⟩,
  ⟨17, 11, 0, 16, 1, 1918867, true⟩,
  ⟨17, 14, 2, 16, 1, 1959894, true⟩,
  ⟨17, 16, 1, 26, 1, 15839335, true⟩,
  ⟨18, 11, 1, 22, 1, 14915628, true⟩,
  ⟨18, 15, 0, 18, 0, 1081304, true⟩,
  ⟨18, 15, 0, 19, 1, 3177176, true⟩,
  ⟨18, 15, 0, 22, 1, 13646584, true⟩,
  ⟨18, 18, 0, 19, 1, 2775705, true⟩,
  ⟨19, 12, 0, 15, 2, 15180135, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges5OK : checkedEdges instanceRows rank edges5 = true := by
  decide +kernel


def edges6 : List Edge := [
  ⟨19, 12, 0, 17, 2, 6797543, true⟩,
  ⟨19, 12, 0, 18, 2, 6524967, true⟩,
  ⟨19, 12, 0, 24, 1, 15180487, true⟩,
  ⟨19, 15, 2, 17, 2, 1146563, true⟩,
  ⟨19, 15, 2, 18, 2, 2316955, true⟩,
  ⟨19, 15, 2, 24, 1, 9514707, true⟩,
  ⟨19, 15, 2, 26, 2, 8482523, true⟩,
  ⟨19, 17, 2, 18, 2, 10699291, true⟩,
  ⟨19, 17, 2, 24, 1, 15106697, true⟩,
  ⟨19, 17, 2, 26, 2, 8406552, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges6OK : checkedEdges instanceRows rank edges6 = true := by
  decide +kernel


def edges7 : List Edge := [
  ⟨19, 18, 2, 24, 1, 13903808, true⟩,
  ⟨19, 18, 2, 26, 2, 8679384, true⟩,
  ⟨19, 24, 1, 26, 2, 23864, true⟩,
  ⟨20, 12, 1, 26, 0, 15180487, true⟩,
  ⟨21, 13, 0, 16, 2, 14000486, true⟩,
  ⟨21, 16, 2, 23, 0, 9170303, true⟩,
  ⟨22, 14, 1, 21, 0, 1959878, true⟩,
  ⟨22, 19, 0, 21, 0, 2382488, true⟩,
  ⟨22, 21, 0, 27, 1, 10719295, true⟩,
  ⟨23, 22, 0, 25, 2, 3917079, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges7OK : checkedEdges instanceRows rank edges7 = true := by
  decide +kernel


def edges : List Edge := edges0 ++ edges1 ++ edges2 ++ edges3 ++ edges4 ++ edges5 ++ edges6 ++ edges7

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
lemma edgesOK : checkedEdges instanceRows rank edges = true :=
  checkedEdges_append (a := edges0) (b := edges1 ++ edges2 ++ edges3 ++ edges4 ++ edges5 ++ edges6 ++ edges7) edges0OK (checkedEdges_append (a := edges1) (b := edges2 ++ edges3 ++ edges4 ++ edges5 ++ edges6 ++ edges7) edges1OK (checkedEdges_append (a := edges2) (b := edges3 ++ edges4 ++ edges5 ++ edges6 ++ edges7) edges2OK (checkedEdges_append (a := edges3) (b := edges4 ++ edges5 ++ edges6 ++ edges7) edges3OK (checkedEdges_append (a := edges4) (b := edges5 ++ edges6 ++ edges7) edges4OK (checkedEdges_append (a := edges5) (b := edges6 ++ edges7) edges5OK (checkedEdges_append (a := edges6) (b := edges7) edges6OK (edges7OK)))))))

def incidence : List (List ℕ) := [
  [0, 11], [0, 1, 10], [0, 9], [1, 4, 6, 8, 12, 25], [1, 27], [2, 6, 9, 10, 23, 24], [2, 4, 7], [2, 5, 15], 
  [3, 19], [3, 5, 6, 13, 21], [3, 8, 13, 18, 20, 23], [4, 20], [5, 7, 17, 20, 22], [7, 17], 
  [8, 16, 21, 24, 25], [9, 14], [10, 27], [11, 14, 16, 26], [11, 15, 18, 19, 22], [12, 15, 17, 18, 24, 26], 
  [12, 26], [13, 16, 23], [14, 19, 21, 27], [22, 25]
]

def pairs : List (List (ℕ × ℕ)) := [
  [(0, 11)],
  [(0, 1), (0, 10)],
  [(0, 9)],
  [(1, 12), (4, 6), (4, 12), (6, 8), (6, 12), (6, 25), (12, 25)],
  [(1, 27)],
  [(2, 6), (2, 24), (6, 9), (6, 10), (6, 23), (6, 24)],
  [(2, 4), (2, 7), (4, 7)],
  [(2, 15), (5, 15)],
  [(3, 19)],
  [(3, 6), (5, 6), (5, 13), (5, 21), (6, 13), (6, 21)],
  [(3, 13), (8, 18), (8, 20), (13, 18), (18, 23)],
  [(4, 20)],
  [(5, 7), (5, 17), (5, 20), (7, 22), (17, 22), (20, 22)],
  [(7, 17)],
  [(8, 16), (8, 24), (16, 24), (21, 24), (21, 25), (24, 25)],
  [(9, 14)],
  [(10, 27)],
  [(11, 16), (14, 16), (16, 26)],
  [(11, 22), (15, 18), (15, 19), (15, 22), (18, 19)],
  [(12, 15), (12, 17), (12, 18), (12, 24), (15, 17), (15, 18), (15, 24), (15, 26), (17, 18), (17, 24), (17, 26), (18, 24), (18, 26), (24, 26)],
  [(12, 26)],
  [(13, 16), (16, 23)],
  [(14, 21), (19, 21), (21, 27)],
  [(22, 25)]
]

def codes : List ℕ := [
  4581368098, 1230065585767981602, 4581368098, 6720190895596552901033181683439607768836962695385633137186, 
  4581368098, 6695581172282100981510538536853047957325350305447414997538, 1229784110791266850, 
  1301859297015239202, 4581368098, 1487056634474074178576170255011160169521698, 
  6697209448794270988422544605172439436163019645159691395618, 4581368098, 
  1486716352107153240112411732498549048484386, 4581368098, 1492160869977893207287982867738556936364578, 
  4581368098, 4581368098, 84819530062227834969050391074, 1573849988764863432570472378822175864529442, 
  6695575185971394474132185574559973151430097291143796630050, 4581368098, 1234287710687072802, 
  84819530062227834969050391074, 4581368098
]


def part (v : ℕ) : List ℕ := incidence.getD v []
def arcs (v : ℕ) : List (ℕ × ℕ) := pairs.getD v []

def codeAt (v i j : ℕ) : ℕ :=
  (codes.getD v 0 >>> (4 * (i * ((part v).length + 1) + j))) % 16

def upper (v a b : ℕ) : ℕ := codeAt v ((part v).idxOf a) ((part v).idxOf b)


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem incidenceOK : ∀ v : Fin 24, axisRows instanceRows v.val = part v.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem pairsOK : ∀ v : Fin 24, axisEdges edges v.val = arcs v.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart0 : ∀ i j : Fin 3, joinChecks (slots (part 0) 28 i.val j.val) (arcs 0) (codeAt 0 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart1 : ∀ i j : Fin 4, joinChecks (slots (part 1) 28 i.val j.val) (arcs 1) (codeAt 1 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart2 : ∀ i j : Fin 3, joinChecks (slots (part 2) 28 i.val j.val) (arcs 2) (codeAt 2 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart3_0 : ∀ j : Fin 7, joinChecks (slots (part 3) 28 0 j.val) (arcs 3) (codeAt 3 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart3_1 : ∀ j : Fin 7, joinChecks (slots (part 3) 28 1 j.val) (arcs 3) (codeAt 3 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart3_2 : ∀ j : Fin 7, joinChecks (slots (part 3) 28 2 j.val) (arcs 3) (codeAt 3 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart3_3 : ∀ j : Fin 7, joinChecks (slots (part 3) 28 3 j.val) (arcs 3) (codeAt 3 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart3_4 : ∀ j : Fin 7, joinChecks (slots (part 3) 28 4 j.val) (arcs 3) (codeAt 3 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart3_5 : ∀ j : Fin 7, joinChecks (slots (part 3) 28 5 j.val) (arcs 3) (codeAt 3 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart3_6 : ∀ j : Fin 7, joinChecks (slots (part 3) 28 6 j.val) (arcs 3) (codeAt 3 6 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart3 (i j : Fin 7) : joinChecks (slots (part 3) 28 i.val j.val) (arcs 3) (codeAt 3 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
  rcases indices with h | h | h | h | h | h | h
  · rw [h]; exact checkPart3_0 j
  · rw [h]; exact checkPart3_1 j
  · rw [h]; exact checkPart3_2 j
  · rw [h]; exact checkPart3_3 j
  · rw [h]; exact checkPart3_4 j
  · rw [h]; exact checkPart3_5 j
  · rw [h]; exact checkPart3_6 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart4 : ∀ i j : Fin 3, joinChecks (slots (part 4) 28 i.val j.val) (arcs 4) (codeAt 4 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart5_0 : ∀ j : Fin 7, joinChecks (slots (part 5) 28 0 j.val) (arcs 5) (codeAt 5 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart5_1 : ∀ j : Fin 7, joinChecks (slots (part 5) 28 1 j.val) (arcs 5) (codeAt 5 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart5_2 : ∀ j : Fin 7, joinChecks (slots (part 5) 28 2 j.val) (arcs 5) (codeAt 5 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart5_3 : ∀ j : Fin 7, joinChecks (slots (part 5) 28 3 j.val) (arcs 5) (codeAt 5 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart5_4 : ∀ j : Fin 7, joinChecks (slots (part 5) 28 4 j.val) (arcs 5) (codeAt 5 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart5_5 : ∀ j : Fin 7, joinChecks (slots (part 5) 28 5 j.val) (arcs 5) (codeAt 5 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart5_6 : ∀ j : Fin 7, joinChecks (slots (part 5) 28 6 j.val) (arcs 5) (codeAt 5 6 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart5 (i j : Fin 7) : joinChecks (slots (part 5) 28 i.val j.val) (arcs 5) (codeAt 5 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
  rcases indices with h | h | h | h | h | h | h
  · rw [h]; exact checkPart5_0 j
  · rw [h]; exact checkPart5_1 j
  · rw [h]; exact checkPart5_2 j
  · rw [h]; exact checkPart5_3 j
  · rw [h]; exact checkPart5_4 j
  · rw [h]; exact checkPart5_5 j
  · rw [h]; exact checkPart5_6 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart6 : ∀ i j : Fin 4, joinChecks (slots (part 6) 28 i.val j.val) (arcs 6) (codeAt 6 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart7 : ∀ i j : Fin 4, joinChecks (slots (part 7) 28 i.val j.val) (arcs 7) (codeAt 7 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart8 : ∀ i j : Fin 3, joinChecks (slots (part 8) 28 i.val j.val) (arcs 8) (codeAt 8 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart9_0 : ∀ j : Fin 6, joinChecks (slots (part 9) 28 0 j.val) (arcs 9) (codeAt 9 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart9_1 : ∀ j : Fin 6, joinChecks (slots (part 9) 28 1 j.val) (arcs 9) (codeAt 9 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart9_2 : ∀ j : Fin 6, joinChecks (slots (part 9) 28 2 j.val) (arcs 9) (codeAt 9 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart9_3 : ∀ j : Fin 6, joinChecks (slots (part 9) 28 3 j.val) (arcs 9) (codeAt 9 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart9_4 : ∀ j : Fin 6, joinChecks (slots (part 9) 28 4 j.val) (arcs 9) (codeAt 9 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart9_5 : ∀ j : Fin 6, joinChecks (slots (part 9) 28 5 j.val) (arcs 9) (codeAt 9 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart9 (i j : Fin 6) : joinChecks (slots (part 9) 28 i.val j.val) (arcs 9) (codeAt 9 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases indices with h | h | h | h | h | h
  · rw [h]; exact checkPart9_0 j
  · rw [h]; exact checkPart9_1 j
  · rw [h]; exact checkPart9_2 j
  · rw [h]; exact checkPart9_3 j
  · rw [h]; exact checkPart9_4 j
  · rw [h]; exact checkPart9_5 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart10_0 : ∀ j : Fin 7, joinChecks (slots (part 10) 28 0 j.val) (arcs 10) (codeAt 10 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart10_1 : ∀ j : Fin 7, joinChecks (slots (part 10) 28 1 j.val) (arcs 10) (codeAt 10 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart10_2 : ∀ j : Fin 7, joinChecks (slots (part 10) 28 2 j.val) (arcs 10) (codeAt 10 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart10_3 : ∀ j : Fin 7, joinChecks (slots (part 10) 28 3 j.val) (arcs 10) (codeAt 10 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart10_4 : ∀ j : Fin 7, joinChecks (slots (part 10) 28 4 j.val) (arcs 10) (codeAt 10 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart10_5 : ∀ j : Fin 7, joinChecks (slots (part 10) 28 5 j.val) (arcs 10) (codeAt 10 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart10_6 : ∀ j : Fin 7, joinChecks (slots (part 10) 28 6 j.val) (arcs 10) (codeAt 10 6 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart10 (i j : Fin 7) : joinChecks (slots (part 10) 28 i.val j.val) (arcs 10) (codeAt 10 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
  rcases indices with h | h | h | h | h | h | h
  · rw [h]; exact checkPart10_0 j
  · rw [h]; exact checkPart10_1 j
  · rw [h]; exact checkPart10_2 j
  · rw [h]; exact checkPart10_3 j
  · rw [h]; exact checkPart10_4 j
  · rw [h]; exact checkPart10_5 j
  · rw [h]; exact checkPart10_6 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart11 : ∀ i j : Fin 3, joinChecks (slots (part 11) 28 i.val j.val) (arcs 11) (codeAt 11 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart12_0 : ∀ j : Fin 6, joinChecks (slots (part 12) 28 0 j.val) (arcs 12) (codeAt 12 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart12_1 : ∀ j : Fin 6, joinChecks (slots (part 12) 28 1 j.val) (arcs 12) (codeAt 12 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart12_2 : ∀ j : Fin 6, joinChecks (slots (part 12) 28 2 j.val) (arcs 12) (codeAt 12 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart12_3 : ∀ j : Fin 6, joinChecks (slots (part 12) 28 3 j.val) (arcs 12) (codeAt 12 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart12_4 : ∀ j : Fin 6, joinChecks (slots (part 12) 28 4 j.val) (arcs 12) (codeAt 12 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart12_5 : ∀ j : Fin 6, joinChecks (slots (part 12) 28 5 j.val) (arcs 12) (codeAt 12 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart12 (i j : Fin 6) : joinChecks (slots (part 12) 28 i.val j.val) (arcs 12) (codeAt 12 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases indices with h | h | h | h | h | h
  · rw [h]; exact checkPart12_0 j
  · rw [h]; exact checkPart12_1 j
  · rw [h]; exact checkPart12_2 j
  · rw [h]; exact checkPart12_3 j
  · rw [h]; exact checkPart12_4 j
  · rw [h]; exact checkPart12_5 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart13 : ∀ i j : Fin 3, joinChecks (slots (part 13) 28 i.val j.val) (arcs 13) (codeAt 13 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_0 : ∀ j : Fin 6, joinChecks (slots (part 14) 28 0 j.val) (arcs 14) (codeAt 14 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_1 : ∀ j : Fin 6, joinChecks (slots (part 14) 28 1 j.val) (arcs 14) (codeAt 14 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_2 : ∀ j : Fin 6, joinChecks (slots (part 14) 28 2 j.val) (arcs 14) (codeAt 14 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_3 : ∀ j : Fin 6, joinChecks (slots (part 14) 28 3 j.val) (arcs 14) (codeAt 14 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_4 : ∀ j : Fin 6, joinChecks (slots (part 14) 28 4 j.val) (arcs 14) (codeAt 14 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_5 : ∀ j : Fin 6, joinChecks (slots (part 14) 28 5 j.val) (arcs 14) (codeAt 14 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart14 (i j : Fin 6) : joinChecks (slots (part 14) 28 i.val j.val) (arcs 14) (codeAt 14 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases indices with h | h | h | h | h | h
  · rw [h]; exact checkPart14_0 j
  · rw [h]; exact checkPart14_1 j
  · rw [h]; exact checkPart14_2 j
  · rw [h]; exact checkPart14_3 j
  · rw [h]; exact checkPart14_4 j
  · rw [h]; exact checkPart14_5 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart15 : ∀ i j : Fin 3, joinChecks (slots (part 15) 28 i.val j.val) (arcs 15) (codeAt 15 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart16 : ∀ i j : Fin 3, joinChecks (slots (part 16) 28 i.val j.val) (arcs 16) (codeAt 16 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart17 : ∀ i j : Fin 5, joinChecks (slots (part 17) 28 i.val j.val) (arcs 17) (codeAt 17 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart18_0 : ∀ j : Fin 6, joinChecks (slots (part 18) 28 0 j.val) (arcs 18) (codeAt 18 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart18_1 : ∀ j : Fin 6, joinChecks (slots (part 18) 28 1 j.val) (arcs 18) (codeAt 18 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart18_2 : ∀ j : Fin 6, joinChecks (slots (part 18) 28 2 j.val) (arcs 18) (codeAt 18 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart18_3 : ∀ j : Fin 6, joinChecks (slots (part 18) 28 3 j.val) (arcs 18) (codeAt 18 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart18_4 : ∀ j : Fin 6, joinChecks (slots (part 18) 28 4 j.val) (arcs 18) (codeAt 18 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart18_5 : ∀ j : Fin 6, joinChecks (slots (part 18) 28 5 j.val) (arcs 18) (codeAt 18 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart18 (i j : Fin 6) : joinChecks (slots (part 18) 28 i.val j.val) (arcs 18) (codeAt 18 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases indices with h | h | h | h | h | h
  · rw [h]; exact checkPart18_0 j
  · rw [h]; exact checkPart18_1 j
  · rw [h]; exact checkPart18_2 j
  · rw [h]; exact checkPart18_3 j
  · rw [h]; exact checkPart18_4 j
  · rw [h]; exact checkPart18_5 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart19_0 : ∀ j : Fin 7, joinChecks (slots (part 19) 28 0 j.val) (arcs 19) (codeAt 19 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart19_1 : ∀ j : Fin 7, joinChecks (slots (part 19) 28 1 j.val) (arcs 19) (codeAt 19 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart19_2 : ∀ j : Fin 7, joinChecks (slots (part 19) 28 2 j.val) (arcs 19) (codeAt 19 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart19_3 : ∀ j : Fin 7, joinChecks (slots (part 19) 28 3 j.val) (arcs 19) (codeAt 19 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart19_4 : ∀ j : Fin 7, joinChecks (slots (part 19) 28 4 j.val) (arcs 19) (codeAt 19 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart19_5 : ∀ j : Fin 7, joinChecks (slots (part 19) 28 5 j.val) (arcs 19) (codeAt 19 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart19_6 : ∀ j : Fin 7, joinChecks (slots (part 19) 28 6 j.val) (arcs 19) (codeAt 19 6 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart19 (i j : Fin 7) : joinChecks (slots (part 19) 28 i.val j.val) (arcs 19) (codeAt 19 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
  rcases indices with h | h | h | h | h | h | h
  · rw [h]; exact checkPart19_0 j
  · rw [h]; exact checkPart19_1 j
  · rw [h]; exact checkPart19_2 j
  · rw [h]; exact checkPart19_3 j
  · rw [h]; exact checkPart19_4 j
  · rw [h]; exact checkPart19_5 j
  · rw [h]; exact checkPart19_6 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart20 : ∀ i j : Fin 3, joinChecks (slots (part 20) 28 i.val j.val) (arcs 20) (codeAt 20 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart21 : ∀ i j : Fin 4, joinChecks (slots (part 21) 28 i.val j.val) (arcs 21) (codeAt 21 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart22 : ∀ i j : Fin 5, joinChecks (slots (part 22) 28 i.val j.val) (arcs 22) (codeAt 22 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart23 : ∀ i j : Fin 3, joinChecks (slots (part 23) 28 i.val j.val) (arcs 23) (codeAt 23 i.val j.val) = true := by
  decide +kernel



set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
lemma localBounds (v : Fin 24) (a b : Fin 29) :
    joinChecks (withExtras instanceRows v.val a.val b.val) (axisEdges edges v.val) (upper v.val a.val b.val) = true := by
  unfold upper
  rw [← slots_eq, incidenceOK v, pairsOK v]
  have within := v.isLt
  have indices : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨ v.val = 5 ∨ v.val = 6 ∨ v.val = 7 ∨ v.val = 8 ∨ v.val = 9 ∨ v.val = 10 ∨ v.val = 11 ∨ v.val = 12 ∨ v.val = 13 ∨ v.val = 14 ∨ v.val = 15 ∨ v.val = 16 ∨ v.val = 17 ∨ v.val = 18 ∨ v.val = 19 ∨ v.val = 20 ∨ v.val = 21 ∨ v.val = 22 ∨ v.val = 23 := by omega
  rcases indices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
  · rw [h]
    exact checkPart20 ⟨(part 20).idxOf a.val, slotIndex _ _⟩ ⟨(part 20).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart21 ⟨(part 21).idxOf a.val, slotIndex _ _⟩ ⟨(part 21).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart22 ⟨(part 22).idxOf a.val, slotIndex _ _⟩ ⟨(part 22).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart23 ⟨(part 23).idxOf a.val, slotIndex _ _⟩ ⟨(part 23).idxOf b.val, slotIndex _ _⟩


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA0 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 0 b.val) < 28 + (extrasRows instanceRows 0 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA1 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 1 b.val) < 28 + (extrasRows instanceRows 1 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA2 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 2 b.val) < 28 + (extrasRows instanceRows 2 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA3 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 3 b.val) < 28 + (extrasRows instanceRows 3 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA4 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 4 b.val) < 28 + (extrasRows instanceRows 4 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA5 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 5 b.val) < 28 + (extrasRows instanceRows 5 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA6 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 6 b.val) < 28 + (extrasRows instanceRows 6 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA7 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 7 b.val) < 28 + (extrasRows instanceRows 7 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA8 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 8 b.val) < 28 + (extrasRows instanceRows 8 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA9 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 9 b.val) < 28 + (extrasRows instanceRows 9 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA10 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 10 b.val) < 28 + (extrasRows instanceRows 10 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA11 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 11 b.val) < 28 + (extrasRows instanceRows 11 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA12 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 12 b.val) < 28 + (extrasRows instanceRows 12 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA13 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 13 b.val) < 28 + (extrasRows instanceRows 13 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA14 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 14 b.val) < 28 + (extrasRows instanceRows 14 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA15 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 15 b.val) < 28 + (extrasRows instanceRows 15 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA16 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 16 b.val) < 28 + (extrasRows instanceRows 16 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA17 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 17 b.val) < 28 + (extrasRows instanceRows 17 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA18 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 18 b.val) < 28 + (extrasRows instanceRows 18 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA19 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 19 b.val) < 28 + (extrasRows instanceRows 19 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA20 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 20 b.val) < 28 + (extrasRows instanceRows 20 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA21 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 21 b.val) < 28 + (extrasRows instanceRows 21 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA22 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 22 b.val) < 28 + (extrasRows instanceRows 22 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA23 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 23 b.val) < 28 + (extrasRows instanceRows 23 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA24 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 24 b.val) < 28 + (extrasRows instanceRows 24 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA25 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 25 b.val) < 28 + (extrasRows instanceRows 25 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA26 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 26 b.val) < 28 + (extrasRows instanceRows 26 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA27 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 27 b.val) < 28 + (extrasRows instanceRows 27 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA28 : ∀ b : Fin 29, ((Finset.range 24).sum fun v => upper v 28 b.val) < 28 + (extrasRows instanceRows 28 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma aggregate (a b : Fin 29) : ((Finset.range 24).sum fun v => upper v a.val b.val) < 28 + (extrasRows instanceRows a.val b.val).length := by
  have within := a.isLt
  have indices : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 7 ∨ a.val = 8 ∨ a.val = 9 ∨ a.val = 10 ∨ a.val = 11 ∨ a.val = 12 ∨ a.val = 13 ∨ a.val = 14 ∨ a.val = 15 ∨ a.val = 16 ∨ a.val = 17 ∨ a.val = 18 ∨ a.val = 19 ∨ a.val = 20 ∨ a.val = 21 ∨ a.val = 22 ∨ a.val = 23 ∨ a.val = 24 ∨ a.val = 25 ∨ a.val = 26 ∨ a.val = 27 ∨ a.val = 28 := by omega
  rcases indices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact sumA0 b
  · rw [h]; exact sumA1 b
  · rw [h]; exact sumA2 b
  · rw [h]; exact sumA3 b
  · rw [h]; exact sumA4 b
  · rw [h]; exact sumA5 b
  · rw [h]; exact sumA6 b
  · rw [h]; exact sumA7 b
  · rw [h]; exact sumA8 b
  · rw [h]; exact sumA9 b
  · rw [h]; exact sumA10 b
  · rw [h]; exact sumA11 b
  · rw [h]; exact sumA12 b
  · rw [h]; exact sumA13 b
  · rw [h]; exact sumA14 b
  · rw [h]; exact sumA15 b
  · rw [h]; exact sumA16 b
  · rw [h]; exact sumA17 b
  · rw [h]; exact sumA18 b
  · rw [h]; exact sumA19 b
  · rw [h]; exact sumA20 b
  · rw [h]; exact sumA21 b
  · rw [h]; exact sumA22 b
  · rw [h]; exact sumA23 b
  · rw [h]; exact sumA24 b
  · rw [h]; exact sumA25 b
  · rw [h]; exact sumA26 b
  · rw [h]; exact sumA27 b
  · rw [h]; exact sumA28 b

end PEqualNP.Outside.L_lib_27731_aux

theorem PEqualNP.Outside.L_lib_27731 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[1, 2, 5], [6, 9, 2], [10, 13, 14], [16, 18, 21], [6, 12, 23], [18, 15, 24], [11, 19, 6], [24, 27, 12], [29, 6, 20], [31, 11, 4], [11, 3, 32], [35, 36, 0], [38, 40, 6], [43, 21, 19], [31, 44, 34], [36, 15, 38], [29, 35, 42], [25, 27, 39], [36, 20, 39], [44, 37, 16], [23, 20, 24], [45, 19, 29], [46, 36, 24], [43, 21, 11], [28, 39, 10], [7, 28, 46], [41, 35, 38], [8, 44, 32]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 30) := by
  intro obstruction
  obtain ⟨C, f, ⟨sq, bad, minC, mapping⟩, size⟩ := obstruction PEqualNP.Outside.L_lib_27731_aux.instanceRows rfl
  exact PEqualNP.Outside.L_lib_27731_aux.boundedFoldImpossible PEqualNP.Outside.L_lib_27731_aux.shapeOK PEqualNP.Outside.L_lib_27731_aux.axesOK PEqualNP.Outside.L_lib_27731_aux.edgesOK
    (PEqualNP.Outside.L_lib_27731_aux.deletions_sound PEqualNP.Outside.L_lib_27731_aux.deletionOK) sq bad minC mapping
    (size.trans (by decide)) PEqualNP.Outside.L_lib_27731_aux.upper PEqualNP.Outside.L_lib_27731_aux.localBounds PEqualNP.Outside.L_lib_27731_aux.aggregate
