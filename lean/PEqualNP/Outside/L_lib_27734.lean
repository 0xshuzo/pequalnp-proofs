import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27734_aux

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
  [0, 3, 4], [6, 9, 11], [9, 12, 15], [17, 19, 2], [9, 1, 20], [14, 22, 24], [26, 25, 28], [1, 20, 31], 
  [32, 35, 37], [39, 16, 41], [42, 10, 9], [28, 32, 44], [46, 48, 7], [51, 53, 54], [30, 1, 47], 
  [31, 51, 44], [34, 17, 41], [56, 3, 58], [3, 39, 17], [33, 42, 12], [19, 21, 3], [25, 18, 49], 
  [3, 57, 29], [21, 35, 61], [28, 23, 5], [36, 24, 29], [58, 32, 29], [37, 16, 19], [21, 32, 28], 
  [47, 39, 7], [6, 14, 18], [63, 5, 61], [52, 36, 59], [26, 56, 50], [29, 63, 54], [24, 37, 52], 
  [52, 0, 50], [38, 32, 1], [26, 28, 61]
]

def masks : List ℕ := [
  4260407866, 1858926068, 1861023124, 1869367326, 1861012868, 1827470721, 1827466625, 1867271672, 
  2601061625, 2602241273, 2932657360, 2935475668, 2587319641, 2562186585, 2595708249, 2595741017, 
  1354095961, 3166166361, 3971349593, 4008496336, 1856784772, 1798069529, 280485151, 1622670623, 
  1353569665, 2427960601, 3166143966, 2629010910, 2931245534, 2670920662, 2670920670, 4016579206, 
  1667768966, 1399333510, 1869095558, 1692971654, 4016579203, 2605845291, 1397228198
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem shapeOK : Shape instanceRows := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem axesOK : ∀ d : Fin 39, ∀ p : Fin 3, clauseVar instanceRows d.val p.val < 32 := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem deletionOK : checkDeletes instanceRows masks = true := by
  decide +kernel


def rank : Rank := Prod.fst

def edges0 : List Edge := [
  ⟨0, 0, 0, 4, 1, 3711117946, true⟩,
  ⟨0, 0, 0, 36, 1, 4014484010, true⟩,
  ⟨0, 0, 0, 37, 2, 2605845290, true⟩,
  ⟨0, 4, 1, 36, 1, 2932657312, true⟩,
  ⟨0, 7, 0, 14, 1, 2864141782, true⟩,
  ⟨0, 7, 0, 36, 1, 2939635166, true⟩,
  ⟨0, 14, 1, 36, 1, 2943143192, true⟩,
  ⟨1, 0, 1, 3, 2, 2867647621, true⟩,
  ⟨1, 0, 1, 18, 0, 1827468677, true⟩,
  ⟨1, 0, 1, 22, 0, 280483205, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges0OK : checkedEdges instanceRows rank edges0 = true := by
  decide +kernel


def edges1 : List Edge := [
  ⟨1, 3, 2, 18, 0, 1613527809, true⟩,
  ⟨1, 3, 2, 20, 2, 2872532761, true⟩,
  ⟨1, 17, 1, 22, 0, 3166166297, true⟩,
  ⟨1, 18, 0, 20, 2, 2427698713, true⟩,
  ⟨2, 0, 2, 24, 2, 3220343610, true⟩,
  ⟨2, 0, 2, 31, 1, 4014482082, true⟩,
  ⟨3, 1, 0, 29, 2, 1686959348, true⟩,
  ⟨3, 12, 2, 29, 2, 1441311248, true⟩,
  ⟨3, 12, 2, 30, 0, 1438687910, true⟩,
  ⟨3, 29, 2, 30, 0, 2672951974, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges1OK : checkedEdges instanceRows rank edges1 = true := by
  decide +kernel


def edges2 : List Edge := [
  ⟨4, 1, 1, 4, 0, 1429416715, true⟩,
  ⟨4, 2, 0, 4, 0, 286470767, true⟩,
  ⟨4, 4, 0, 10, 2, 1686959556, true⟩,
  ⟨5, 1, 2, 10, 1, 3509795595, true⟩,
  ⟨6, 2, 1, 19, 2, 4008496272, true⟩,
  ⟨7, 2, 2, 30, 1, 2635271019, true⟩,
  ⟨7, 5, 0, 30, 1, 2635268990, true⟩,
  ⟨8, 3, 0, 9, 1, 3970301051, true⟩,
  ⟨8, 3, 0, 16, 1, 3971349627, true⟩,
  ⟨8, 3, 0, 18, 2, 2867647623, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges2OK : checkedEdges instanceRows rank edges2 = true := by
  decide +kernel


def edges3 : List Edge := [
  ⟨8, 3, 0, 27, 1, 2599583878, true⟩,
  ⟨8, 9, 1, 18, 2, 2501575399, true⟩,
  ⟨8, 9, 1, 27, 1, 2501575905, true⟩,
  ⟨8, 16, 1, 18, 2, 2500526819, true⟩,
  ⟨8, 16, 1, 27, 1, 2500527329, true⟩,
  ⟨8, 18, 2, 27, 1, 2492695777, true⟩,
  ⟨9, 3, 1, 20, 0, 2649984123, true⟩,
  ⟨9, 3, 1, 21, 1, 2633203926, true⟩,
  ⟨9, 3, 1, 27, 2, 1613525127, true⟩,
  ⟨9, 3, 1, 30, 2, 330498302, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges3OK : checkedEdges instanceRows rank edges3 = true := by
  decide +kernel


def edges4 : List Edge := [
  ⟨9, 20, 0, 21, 1, 1424531588, true⟩,
  ⟨9, 20, 0, 27, 2, 1869365380, true⟩,
  ⟨9, 21, 1, 27, 2, 1361968153, true⟩,
  ⟨9, 27, 2, 30, 2, 324141566, true⟩,
  ⟨10, 4, 2, 20, 1, 2603813499, true⟩,
  ⟨10, 7, 1, 20, 1, 278115303, true⟩,
  ⟨10, 7, 1, 28, 0, 1430823649, true⟩,
  ⟨10, 23, 0, 28, 0, 2473067137, true⟩,
  ⟨11, 5, 1, 24, 1, 3220341566, true⟩,
  ⟨12, 5, 2, 6, 1, 2616427390, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges4OK : checkedEdges instanceRows rank edges4 = true := by
  decide +kernel


def edges5 : List Edge := [
  ⟨12, 5, 2, 35, 0, 1709220414, true⟩,
  ⟨12, 6, 1, 21, 0, 1701637177, true⟩,
  ⟨12, 21, 0, 35, 0, 1692967558, true⟩,
  ⟨12, 25, 1, 35, 0, 1877002782, true⟩,
  ⟨13, 6, 0, 33, 0, 2616431486, true⟩,
  ⟨13, 33, 0, 38, 0, 2897728982, true⟩,
  ⟨14, 11, 0, 26, 2, 1344813569, true⟩,
  ⟨14, 22, 2, 26, 2, 1122546180, true⟩,
  ⟨14, 24, 0, 25, 2, 2951908126, true⟩,
  ⟨14, 26, 2, 28, 2, 2931229062, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges5OK : checkedEdges instanceRows rank edges5 = true := by
  decide +kernel


def edges6 : List Edge := [
  ⟨15, 7, 2, 14, 0, 4016852024, true⟩,
  ⟨15, 7, 2, 15, 0, 2931252510, true⟩,
  ⟨15, 14, 0, 15, 0, 2864143647, true⟩,
  ⟨16, 8, 0, 11, 1, 2952187198, true⟩,
  ⟨16, 8, 0, 26, 1, 3210084846, true⟩,
  ⟨16, 8, 0, 28, 1, 2937471470, true⟩,
  ⟨16, 19, 0, 37, 1, 1823274452, true⟩,
  ⟨17, 8, 1, 16, 0, 3710462465, true⟩,
  ⟨17, 16, 0, 23, 1, 1689646550, true⟩,
  ⟨18, 8, 2, 25, 0, 3504977105, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges6OK : checkedEdges instanceRows rank edges6 = true := by
  decide +kernel


def edges7 : List Edge := [
  ⟨18, 8, 2, 27, 0, 1353317969, true⟩,
  ⟨18, 8, 2, 32, 1, 1420405969, true⟩,
  ⟨18, 8, 2, 35, 1, 1353297105, true⟩,
  ⟨18, 25, 0, 27, 0, 1864911376, true⟩,
  ⟨18, 27, 0, 32, 1, 2635278827, true⟩,
  ⟨18, 27, 0, 35, 1, 2433952235, true⟩,
  ⟨19, 9, 0, 18, 1, 1868843806, true⟩,
  ⟨19, 9, 0, 29, 1, 1877265692, true⟩,
  ⟨19, 9, 0, 37, 0, 1822815700, true⟩,
  ⟨19, 18, 1, 29, 1, 1822817369, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges7OK : checkedEdges instanceRows rank edges7 = true := by
  decide +kernel


def edges8 : List Edge := [
  ⟨19, 18, 1, 37, 0, 1822815444, true⟩,
  ⟨20, 9, 2, 16, 2, 3970301307, true⟩,
  ⟨21, 10, 0, 19, 1, 4006399440, true⟩,
  ⟨22, 11, 2, 15, 2, 4247267971, true⟩,
  ⟨23, 12, 0, 14, 2, 2853656047, true⟩,
  ⟨23, 12, 0, 29, 0, 3964468345, true⟩,
  ⟨23, 14, 2, 29, 0, 4014787704, true⟩,
  ⟨24, 12, 1, 21, 2, 3966565433, true⟩,
  ⟨25, 13, 0, 15, 1, 2562186617, true⟩,
  ⟨25, 15, 1, 33, 2, 3513266817, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges8OK : checkedEdges instanceRows rank edges8 = true := by
  decide +kernel


def edges9 : List Edge := [
  ⟨25, 15, 1, 36, 2, 3983026691, true⟩,
  ⟨25, 33, 2, 36, 2, 2903985531, true⟩,
  ⟨26, 13, 1, 32, 0, 2562186617, true⟩,
  ⟨26, 32, 0, 35, 2, 1793120798, true⟩,
  ⟨26, 32, 0, 36, 0, 3947375147, true⟩,
  ⟨26, 35, 2, 36, 0, 3947645993, true⟩,
  ⟨27, 13, 2, 34, 2, 1734877830, true⟩,
  ⟨28, 17, 0, 33, 1, 1130898054, true⟩,
  ⟨28, 22, 1, 33, 1, 1130898052, true⟩,
  ⟨29, 17, 2, 32, 2, 2331161374, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges9OK : checkedEdges instanceRows rank edges9 = true := by
  decide +kernel


def edges10 : List Edge := [
  ⟨29, 26, 0, 32, 2, 1265136156, true⟩,
  ⟨30, 23, 2, 31, 2, 2942837382, true⟩,
  ⟨30, 23, 2, 38, 2, 2674395672, true⟩,
  ⟨31, 31, 0, 34, 1, 280485241, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges10OK : checkedEdges instanceRows rank edges10 = true := by
  decide +kernel


def edges : List Edge := edges0 ++ edges1 ++ edges2 ++ edges3 ++ edges4 ++ edges5 ++ edges6 ++ edges7 ++ edges8 ++ edges9 ++ edges10

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
lemma edgesOK : checkedEdges instanceRows rank edges = true :=
  checkedEdges_append (a := edges0) (b := edges1 ++ edges2 ++ edges3 ++ edges4 ++ edges5 ++ edges6 ++ edges7 ++ edges8 ++ edges9 ++ edges10) edges0OK (checkedEdges_append (a := edges1) (b := edges2 ++ edges3 ++ edges4 ++ edges5 ++ edges6 ++ edges7 ++ edges8 ++ edges9 ++ edges10) edges1OK (checkedEdges_append (a := edges2) (b := edges3 ++ edges4 ++ edges5 ++ edges6 ++ edges7 ++ edges8 ++ edges9 ++ edges10) edges2OK (checkedEdges_append (a := edges3) (b := edges4 ++ edges5 ++ edges6 ++ edges7 ++ edges8 ++ edges9 ++ edges10) edges3OK (checkedEdges_append (a := edges4) (b := edges5 ++ edges6 ++ edges7 ++ edges8 ++ edges9 ++ edges10) edges4OK (checkedEdges_append (a := edges5) (b := edges6 ++ edges7 ++ edges8 ++ edges9 ++ edges10) edges5OK (checkedEdges_append (a := edges6) (b := edges7 ++ edges8 ++ edges9 ++ edges10) edges6OK (checkedEdges_append (a := edges7) (b := edges8 ++ edges9 ++ edges10) edges7OK (checkedEdges_append (a := edges8) (b := edges9 ++ edges10) edges8OK (checkedEdges_append (a := edges9) (b := edges10) edges9OK (edges10OK))))))))))

def incidence : List (List ℕ) := [
  [0, 4, 7, 14, 36, 37], [0, 3, 17, 18, 20, 22], [0, 24, 31], [1, 12, 29, 30], [1, 2, 4, 10], [1, 10], 
  [2, 19], [2, 5, 30], [3, 9, 16, 18, 27], [3, 20, 21, 27, 30], [4, 7, 20, 23, 28], [5, 24], 
  [5, 6, 21, 25, 35], [6, 33, 38], [6, 11, 22, 24, 25, 26, 28, 34, 38], [7, 14, 15], 
  [8, 11, 19, 26, 28, 37], [8, 16, 23], [8, 25, 27, 32, 35], [9, 18, 29, 37], [9, 16], [10, 19], [11, 15], 
  [12, 14, 29], [12, 21], [13, 15, 33, 36], [13, 32, 35, 36], [13, 34], [17, 22, 33], [17, 26, 32], 
  [23, 31, 38], [31, 34]
]

def pairs : List (List (ℕ × ℕ)) := [
  [(0, 4), (0, 36), (0, 37), (4, 36), (7, 14), (7, 36), (14, 36)],
  [(0, 3), (0, 18), (0, 22), (3, 18), (3, 20), (17, 22), (18, 20)],
  [(0, 24), (0, 31)],
  [(1, 29), (12, 29), (12, 30), (29, 30)],
  [(1, 4), (2, 4), (4, 10)],
  [(1, 10)],
  [(2, 19)],
  [(2, 30), (5, 30)],
  [(3, 9), (3, 16), (3, 18), (3, 27), (9, 18), (9, 27), (16, 18), (16, 27), (18, 27)],
  [(3, 20), (3, 21), (3, 27), (3, 30), (20, 21), (20, 27), (21, 27), (27, 30)],
  [(4, 20), (7, 20), (7, 28), (23, 28)],
  [(5, 24)],
  [(5, 6), (5, 35), (6, 21), (21, 35), (25, 35)],
  [(6, 33), (33, 38)],
  [(11, 26), (22, 26), (24, 25), (26, 28)],
  [(7, 14), (7, 15), (14, 15)],
  [(8, 11), (8, 26), (8, 28), (19, 37)],
  [(8, 16), (16, 23)],
  [(8, 25), (8, 27), (8, 32), (8, 35), (25, 27), (27, 32), (27, 35)],
  [(9, 18), (9, 29), (9, 37), (18, 29), (18, 37)],
  [(9, 16)],
  [(10, 19)],
  [(11, 15)],
  [(12, 14), (12, 29), (14, 29)],
  [(12, 21)],
  [(13, 15), (15, 33), (15, 36), (33, 36)],
  [(13, 32), (32, 35), (32, 36), (35, 36)],
  [(13, 34)],
  [(17, 33), (22, 33)],
  [(17, 32), (26, 32)],
  [(23, 31), (23, 38)],
  [(31, 34)]
]

def codes : List ℕ := [
  6720095488769667939689357311194800455187978182046473462306, 
  7087894441961508769674091073076673147247867893359062426146, 1230065585767981602, 
  84819530062227553494073680418, 84819530062227834969050391074, 4581368098, 4581368098, 
  1301859297015239202, 1486716352107153240112411732498549048484386, 
  1486716352107153240112411732498549048484386, 1574190271152066780637901023006411868742178, 4581368098, 
  1573828721115663223316277688489022978138658, 1234287710687072802, 
  527209350109410505961161573130456170876093552030781016601544407298879507143054442122344969737378834247667544684705891396, 
  1229784110791266850, 13391150744528273112268174686124801170641062797157514556212, 1234287710687072802, 
  1486716352107153240112411732498549048484386, 84510045052334150831310971426, 4581368098, 4581368098, 
  4581368098, 1229784110791266850, 4581368098, 84529387865447984966825746978, 
  84529387865447984966825746978, 4581368098, 1301859297015239202, 1301859297015239202, 1230065585767981602, 
  4581368098
]


def part (v : ℕ) : List ℕ := incidence.getD v []
def arcs (v : ℕ) : List (ℕ × ℕ) := pairs.getD v []

def codeAt (v i j : ℕ) : ℕ :=
  (codes.getD v 0 >>> (4 * (i * ((part v).length + 1) + j))) % 16

def upper (v a b : ℕ) : ℕ := codeAt v ((part v).idxOf a) ((part v).idxOf b)


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem incidenceOK : ∀ v : Fin 32, axisRows instanceRows v.val = part v.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem pairsOK : ∀ v : Fin 32, axisEdges edges v.val = arcs v.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart0_0 : ∀ j : Fin 7, joinChecks (slots (part 0) 39 0 j.val) (arcs 0) (codeAt 0 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart0_1 : ∀ j : Fin 7, joinChecks (slots (part 0) 39 1 j.val) (arcs 0) (codeAt 0 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart0_2 : ∀ j : Fin 7, joinChecks (slots (part 0) 39 2 j.val) (arcs 0) (codeAt 0 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart0_3 : ∀ j : Fin 7, joinChecks (slots (part 0) 39 3 j.val) (arcs 0) (codeAt 0 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart0_4 : ∀ j : Fin 7, joinChecks (slots (part 0) 39 4 j.val) (arcs 0) (codeAt 0 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart0_5 : ∀ j : Fin 7, joinChecks (slots (part 0) 39 5 j.val) (arcs 0) (codeAt 0 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart0_6 : ∀ j : Fin 7, joinChecks (slots (part 0) 39 6 j.val) (arcs 0) (codeAt 0 6 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart0 (i j : Fin 7) : joinChecks (slots (part 0) 39 i.val j.val) (arcs 0) (codeAt 0 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
  rcases indices with h | h | h | h | h | h | h
  · rw [h]; exact checkPart0_0 j
  · rw [h]; exact checkPart0_1 j
  · rw [h]; exact checkPart0_2 j
  · rw [h]; exact checkPart0_3 j
  · rw [h]; exact checkPart0_4 j
  · rw [h]; exact checkPart0_5 j
  · rw [h]; exact checkPart0_6 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart1_0 : ∀ j : Fin 7, joinChecks (slots (part 1) 39 0 j.val) (arcs 1) (codeAt 1 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart1_1 : ∀ j : Fin 7, joinChecks (slots (part 1) 39 1 j.val) (arcs 1) (codeAt 1 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart1_2 : ∀ j : Fin 7, joinChecks (slots (part 1) 39 2 j.val) (arcs 1) (codeAt 1 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart1_3 : ∀ j : Fin 7, joinChecks (slots (part 1) 39 3 j.val) (arcs 1) (codeAt 1 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart1_4 : ∀ j : Fin 7, joinChecks (slots (part 1) 39 4 j.val) (arcs 1) (codeAt 1 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart1_5 : ∀ j : Fin 7, joinChecks (slots (part 1) 39 5 j.val) (arcs 1) (codeAt 1 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart1_6 : ∀ j : Fin 7, joinChecks (slots (part 1) 39 6 j.val) (arcs 1) (codeAt 1 6 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart1 (i j : Fin 7) : joinChecks (slots (part 1) 39 i.val j.val) (arcs 1) (codeAt 1 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
  rcases indices with h | h | h | h | h | h | h
  · rw [h]; exact checkPart1_0 j
  · rw [h]; exact checkPart1_1 j
  · rw [h]; exact checkPart1_2 j
  · rw [h]; exact checkPart1_3 j
  · rw [h]; exact checkPart1_4 j
  · rw [h]; exact checkPart1_5 j
  · rw [h]; exact checkPart1_6 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart2 : ∀ i j : Fin 4, joinChecks (slots (part 2) 39 i.val j.val) (arcs 2) (codeAt 2 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart3 : ∀ i j : Fin 5, joinChecks (slots (part 3) 39 i.val j.val) (arcs 3) (codeAt 3 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart4 : ∀ i j : Fin 5, joinChecks (slots (part 4) 39 i.val j.val) (arcs 4) (codeAt 4 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart5 : ∀ i j : Fin 3, joinChecks (slots (part 5) 39 i.val j.val) (arcs 5) (codeAt 5 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart6 : ∀ i j : Fin 3, joinChecks (slots (part 6) 39 i.val j.val) (arcs 6) (codeAt 6 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart7 : ∀ i j : Fin 4, joinChecks (slots (part 7) 39 i.val j.val) (arcs 7) (codeAt 7 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart8_0 : ∀ j : Fin 6, joinChecks (slots (part 8) 39 0 j.val) (arcs 8) (codeAt 8 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart8_1 : ∀ j : Fin 6, joinChecks (slots (part 8) 39 1 j.val) (arcs 8) (codeAt 8 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart8_2 : ∀ j : Fin 6, joinChecks (slots (part 8) 39 2 j.val) (arcs 8) (codeAt 8 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart8_3 : ∀ j : Fin 6, joinChecks (slots (part 8) 39 3 j.val) (arcs 8) (codeAt 8 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart8_4 : ∀ j : Fin 6, joinChecks (slots (part 8) 39 4 j.val) (arcs 8) (codeAt 8 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart8_5 : ∀ j : Fin 6, joinChecks (slots (part 8) 39 5 j.val) (arcs 8) (codeAt 8 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart8 (i j : Fin 6) : joinChecks (slots (part 8) 39 i.val j.val) (arcs 8) (codeAt 8 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases indices with h | h | h | h | h | h
  · rw [h]; exact checkPart8_0 j
  · rw [h]; exact checkPart8_1 j
  · rw [h]; exact checkPart8_2 j
  · rw [h]; exact checkPart8_3 j
  · rw [h]; exact checkPart8_4 j
  · rw [h]; exact checkPart8_5 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart9_0 : ∀ j : Fin 6, joinChecks (slots (part 9) 39 0 j.val) (arcs 9) (codeAt 9 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart9_1 : ∀ j : Fin 6, joinChecks (slots (part 9) 39 1 j.val) (arcs 9) (codeAt 9 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart9_2 : ∀ j : Fin 6, joinChecks (slots (part 9) 39 2 j.val) (arcs 9) (codeAt 9 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart9_3 : ∀ j : Fin 6, joinChecks (slots (part 9) 39 3 j.val) (arcs 9) (codeAt 9 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart9_4 : ∀ j : Fin 6, joinChecks (slots (part 9) 39 4 j.val) (arcs 9) (codeAt 9 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart9_5 : ∀ j : Fin 6, joinChecks (slots (part 9) 39 5 j.val) (arcs 9) (codeAt 9 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart9 (i j : Fin 6) : joinChecks (slots (part 9) 39 i.val j.val) (arcs 9) (codeAt 9 i.val j.val) = true := by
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
theorem checkPart10_0 : ∀ j : Fin 6, joinChecks (slots (part 10) 39 0 j.val) (arcs 10) (codeAt 10 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart10_1 : ∀ j : Fin 6, joinChecks (slots (part 10) 39 1 j.val) (arcs 10) (codeAt 10 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart10_2 : ∀ j : Fin 6, joinChecks (slots (part 10) 39 2 j.val) (arcs 10) (codeAt 10 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart10_3 : ∀ j : Fin 6, joinChecks (slots (part 10) 39 3 j.val) (arcs 10) (codeAt 10 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart10_4 : ∀ j : Fin 6, joinChecks (slots (part 10) 39 4 j.val) (arcs 10) (codeAt 10 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart10_5 : ∀ j : Fin 6, joinChecks (slots (part 10) 39 5 j.val) (arcs 10) (codeAt 10 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart10 (i j : Fin 6) : joinChecks (slots (part 10) 39 i.val j.val) (arcs 10) (codeAt 10 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases indices with h | h | h | h | h | h
  · rw [h]; exact checkPart10_0 j
  · rw [h]; exact checkPart10_1 j
  · rw [h]; exact checkPart10_2 j
  · rw [h]; exact checkPart10_3 j
  · rw [h]; exact checkPart10_4 j
  · rw [h]; exact checkPart10_5 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart11 : ∀ i j : Fin 3, joinChecks (slots (part 11) 39 i.val j.val) (arcs 11) (codeAt 11 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart12_0 : ∀ j : Fin 6, joinChecks (slots (part 12) 39 0 j.val) (arcs 12) (codeAt 12 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart12_1 : ∀ j : Fin 6, joinChecks (slots (part 12) 39 1 j.val) (arcs 12) (codeAt 12 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart12_2 : ∀ j : Fin 6, joinChecks (slots (part 12) 39 2 j.val) (arcs 12) (codeAt 12 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart12_3 : ∀ j : Fin 6, joinChecks (slots (part 12) 39 3 j.val) (arcs 12) (codeAt 12 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart12_4 : ∀ j : Fin 6, joinChecks (slots (part 12) 39 4 j.val) (arcs 12) (codeAt 12 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart12_5 : ∀ j : Fin 6, joinChecks (slots (part 12) 39 5 j.val) (arcs 12) (codeAt 12 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart12 (i j : Fin 6) : joinChecks (slots (part 12) 39 i.val j.val) (arcs 12) (codeAt 12 i.val j.val) = true := by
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
theorem checkPart13 : ∀ i j : Fin 4, joinChecks (slots (part 13) 39 i.val j.val) (arcs 13) (codeAt 13 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_0 : ∀ j : Fin 10, joinChecks (slots (part 14) 39 0 j.val) (arcs 14) (codeAt 14 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_1 : ∀ j : Fin 10, joinChecks (slots (part 14) 39 1 j.val) (arcs 14) (codeAt 14 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_2 : ∀ j : Fin 10, joinChecks (slots (part 14) 39 2 j.val) (arcs 14) (codeAt 14 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_3 : ∀ j : Fin 10, joinChecks (slots (part 14) 39 3 j.val) (arcs 14) (codeAt 14 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_4 : ∀ j : Fin 10, joinChecks (slots (part 14) 39 4 j.val) (arcs 14) (codeAt 14 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_5 : ∀ j : Fin 10, joinChecks (slots (part 14) 39 5 j.val) (arcs 14) (codeAt 14 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_6 : ∀ j : Fin 10, joinChecks (slots (part 14) 39 6 j.val) (arcs 14) (codeAt 14 6 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_7 : ∀ j : Fin 10, joinChecks (slots (part 14) 39 7 j.val) (arcs 14) (codeAt 14 7 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_8 : ∀ j : Fin 10, joinChecks (slots (part 14) 39 8 j.val) (arcs 14) (codeAt 14 8 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_9 : ∀ j : Fin 10, joinChecks (slots (part 14) 39 9 j.val) (arcs 14) (codeAt 14 9 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart14 (i j : Fin 10) : joinChecks (slots (part 14) 39 i.val j.val) (arcs 14) (codeAt 14 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 := by omega
  rcases indices with h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact checkPart14_0 j
  · rw [h]; exact checkPart14_1 j
  · rw [h]; exact checkPart14_2 j
  · rw [h]; exact checkPart14_3 j
  · rw [h]; exact checkPart14_4 j
  · rw [h]; exact checkPart14_5 j
  · rw [h]; exact checkPart14_6 j
  · rw [h]; exact checkPart14_7 j
  · rw [h]; exact checkPart14_8 j
  · rw [h]; exact checkPart14_9 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart15 : ∀ i j : Fin 4, joinChecks (slots (part 15) 39 i.val j.val) (arcs 15) (codeAt 15 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart16_0 : ∀ j : Fin 7, joinChecks (slots (part 16) 39 0 j.val) (arcs 16) (codeAt 16 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart16_1 : ∀ j : Fin 7, joinChecks (slots (part 16) 39 1 j.val) (arcs 16) (codeAt 16 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart16_2 : ∀ j : Fin 7, joinChecks (slots (part 16) 39 2 j.val) (arcs 16) (codeAt 16 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart16_3 : ∀ j : Fin 7, joinChecks (slots (part 16) 39 3 j.val) (arcs 16) (codeAt 16 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart16_4 : ∀ j : Fin 7, joinChecks (slots (part 16) 39 4 j.val) (arcs 16) (codeAt 16 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart16_5 : ∀ j : Fin 7, joinChecks (slots (part 16) 39 5 j.val) (arcs 16) (codeAt 16 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart16_6 : ∀ j : Fin 7, joinChecks (slots (part 16) 39 6 j.val) (arcs 16) (codeAt 16 6 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart16 (i j : Fin 7) : joinChecks (slots (part 16) 39 i.val j.val) (arcs 16) (codeAt 16 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
  rcases indices with h | h | h | h | h | h | h
  · rw [h]; exact checkPart16_0 j
  · rw [h]; exact checkPart16_1 j
  · rw [h]; exact checkPart16_2 j
  · rw [h]; exact checkPart16_3 j
  · rw [h]; exact checkPart16_4 j
  · rw [h]; exact checkPart16_5 j
  · rw [h]; exact checkPart16_6 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart17 : ∀ i j : Fin 4, joinChecks (slots (part 17) 39 i.val j.val) (arcs 17) (codeAt 17 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart18_0 : ∀ j : Fin 6, joinChecks (slots (part 18) 39 0 j.val) (arcs 18) (codeAt 18 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart18_1 : ∀ j : Fin 6, joinChecks (slots (part 18) 39 1 j.val) (arcs 18) (codeAt 18 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart18_2 : ∀ j : Fin 6, joinChecks (slots (part 18) 39 2 j.val) (arcs 18) (codeAt 18 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart18_3 : ∀ j : Fin 6, joinChecks (slots (part 18) 39 3 j.val) (arcs 18) (codeAt 18 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart18_4 : ∀ j : Fin 6, joinChecks (slots (part 18) 39 4 j.val) (arcs 18) (codeAt 18 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart18_5 : ∀ j : Fin 6, joinChecks (slots (part 18) 39 5 j.val) (arcs 18) (codeAt 18 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart18 (i j : Fin 6) : joinChecks (slots (part 18) 39 i.val j.val) (arcs 18) (codeAt 18 i.val j.val) = true := by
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
theorem checkPart19 : ∀ i j : Fin 5, joinChecks (slots (part 19) 39 i.val j.val) (arcs 19) (codeAt 19 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart20 : ∀ i j : Fin 3, joinChecks (slots (part 20) 39 i.val j.val) (arcs 20) (codeAt 20 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart21 : ∀ i j : Fin 3, joinChecks (slots (part 21) 39 i.val j.val) (arcs 21) (codeAt 21 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart22 : ∀ i j : Fin 3, joinChecks (slots (part 22) 39 i.val j.val) (arcs 22) (codeAt 22 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart23 : ∀ i j : Fin 4, joinChecks (slots (part 23) 39 i.val j.val) (arcs 23) (codeAt 23 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart24 : ∀ i j : Fin 3, joinChecks (slots (part 24) 39 i.val j.val) (arcs 24) (codeAt 24 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart25 : ∀ i j : Fin 5, joinChecks (slots (part 25) 39 i.val j.val) (arcs 25) (codeAt 25 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart26 : ∀ i j : Fin 5, joinChecks (slots (part 26) 39 i.val j.val) (arcs 26) (codeAt 26 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart27 : ∀ i j : Fin 3, joinChecks (slots (part 27) 39 i.val j.val) (arcs 27) (codeAt 27 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart28 : ∀ i j : Fin 4, joinChecks (slots (part 28) 39 i.val j.val) (arcs 28) (codeAt 28 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart29 : ∀ i j : Fin 4, joinChecks (slots (part 29) 39 i.val j.val) (arcs 29) (codeAt 29 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart30 : ∀ i j : Fin 4, joinChecks (slots (part 30) 39 i.val j.val) (arcs 30) (codeAt 30 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart31 : ∀ i j : Fin 3, joinChecks (slots (part 31) 39 i.val j.val) (arcs 31) (codeAt 31 i.val j.val) = true := by
  decide +kernel



set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
lemma localBounds (v : Fin 32) (a b : Fin 40) :
    joinChecks (withExtras instanceRows v.val a.val b.val) (axisEdges edges v.val) (upper v.val a.val b.val) = true := by
  unfold upper
  rw [← slots_eq, incidenceOK v, pairsOK v]
  have within := v.isLt
  have indices : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨ v.val = 5 ∨ v.val = 6 ∨ v.val = 7 ∨ v.val = 8 ∨ v.val = 9 ∨ v.val = 10 ∨ v.val = 11 ∨ v.val = 12 ∨ v.val = 13 ∨ v.val = 14 ∨ v.val = 15 ∨ v.val = 16 ∨ v.val = 17 ∨ v.val = 18 ∨ v.val = 19 ∨ v.val = 20 ∨ v.val = 21 ∨ v.val = 22 ∨ v.val = 23 ∨ v.val = 24 ∨ v.val = 25 ∨ v.val = 26 ∨ v.val = 27 ∨ v.val = 28 ∨ v.val = 29 ∨ v.val = 30 ∨ v.val = 31 := by omega
  rcases indices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
  · rw [h]
    exact checkPart24 ⟨(part 24).idxOf a.val, slotIndex _ _⟩ ⟨(part 24).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart25 ⟨(part 25).idxOf a.val, slotIndex _ _⟩ ⟨(part 25).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart26 ⟨(part 26).idxOf a.val, slotIndex _ _⟩ ⟨(part 26).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart27 ⟨(part 27).idxOf a.val, slotIndex _ _⟩ ⟨(part 27).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart28 ⟨(part 28).idxOf a.val, slotIndex _ _⟩ ⟨(part 28).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart29 ⟨(part 29).idxOf a.val, slotIndex _ _⟩ ⟨(part 29).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart30 ⟨(part 30).idxOf a.val, slotIndex _ _⟩ ⟨(part 30).idxOf b.val, slotIndex _ _⟩
  · rw [h]
    exact checkPart31 ⟨(part 31).idxOf a.val, slotIndex _ _⟩ ⟨(part 31).idxOf b.val, slotIndex _ _⟩


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA0 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 0 b.val) < 39 + (extrasRows instanceRows 0 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA1 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 1 b.val) < 39 + (extrasRows instanceRows 1 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA2 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 2 b.val) < 39 + (extrasRows instanceRows 2 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA3 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 3 b.val) < 39 + (extrasRows instanceRows 3 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA4 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 4 b.val) < 39 + (extrasRows instanceRows 4 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA5 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 5 b.val) < 39 + (extrasRows instanceRows 5 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA6 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 6 b.val) < 39 + (extrasRows instanceRows 6 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA7 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 7 b.val) < 39 + (extrasRows instanceRows 7 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA8 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 8 b.val) < 39 + (extrasRows instanceRows 8 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA9 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 9 b.val) < 39 + (extrasRows instanceRows 9 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA10 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 10 b.val) < 39 + (extrasRows instanceRows 10 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA11 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 11 b.val) < 39 + (extrasRows instanceRows 11 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA12 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 12 b.val) < 39 + (extrasRows instanceRows 12 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA13 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 13 b.val) < 39 + (extrasRows instanceRows 13 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA14 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 14 b.val) < 39 + (extrasRows instanceRows 14 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA15 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 15 b.val) < 39 + (extrasRows instanceRows 15 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA16 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 16 b.val) < 39 + (extrasRows instanceRows 16 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA17 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 17 b.val) < 39 + (extrasRows instanceRows 17 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA18 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 18 b.val) < 39 + (extrasRows instanceRows 18 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA19 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 19 b.val) < 39 + (extrasRows instanceRows 19 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA20 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 20 b.val) < 39 + (extrasRows instanceRows 20 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA21 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 21 b.val) < 39 + (extrasRows instanceRows 21 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA22 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 22 b.val) < 39 + (extrasRows instanceRows 22 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA23 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 23 b.val) < 39 + (extrasRows instanceRows 23 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA24 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 24 b.val) < 39 + (extrasRows instanceRows 24 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA25 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 25 b.val) < 39 + (extrasRows instanceRows 25 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA26 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 26 b.val) < 39 + (extrasRows instanceRows 26 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA27 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 27 b.val) < 39 + (extrasRows instanceRows 27 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA28 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 28 b.val) < 39 + (extrasRows instanceRows 28 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA29 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 29 b.val) < 39 + (extrasRows instanceRows 29 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA30 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 30 b.val) < 39 + (extrasRows instanceRows 30 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA31 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 31 b.val) < 39 + (extrasRows instanceRows 31 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA32 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 32 b.val) < 39 + (extrasRows instanceRows 32 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA33 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 33 b.val) < 39 + (extrasRows instanceRows 33 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA34 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 34 b.val) < 39 + (extrasRows instanceRows 34 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA35 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 35 b.val) < 39 + (extrasRows instanceRows 35 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA36 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 36 b.val) < 39 + (extrasRows instanceRows 36 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA37 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 37 b.val) < 39 + (extrasRows instanceRows 37 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA38 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 38 b.val) < 39 + (extrasRows instanceRows 38 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem sumA39 : ∀ b : Fin 40, ((Finset.range 32).sum fun v => upper v 39 b.val) < 39 + (extrasRows instanceRows 39 b.val).length := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma aggregate (a b : Fin 40) : ((Finset.range 32).sum fun v => upper v a.val b.val) < 39 + (extrasRows instanceRows a.val b.val).length := by
  have within := a.isLt
  have indices : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 7 ∨ a.val = 8 ∨ a.val = 9 ∨ a.val = 10 ∨ a.val = 11 ∨ a.val = 12 ∨ a.val = 13 ∨ a.val = 14 ∨ a.val = 15 ∨ a.val = 16 ∨ a.val = 17 ∨ a.val = 18 ∨ a.val = 19 ∨ a.val = 20 ∨ a.val = 21 ∨ a.val = 22 ∨ a.val = 23 ∨ a.val = 24 ∨ a.val = 25 ∨ a.val = 26 ∨ a.val = 27 ∨ a.val = 28 ∨ a.val = 29 ∨ a.val = 30 ∨ a.val = 31 ∨ a.val = 32 ∨ a.val = 33 ∨ a.val = 34 ∨ a.val = 35 ∨ a.val = 36 ∨ a.val = 37 ∨ a.val = 38 ∨ a.val = 39 := by omega
  rcases indices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
  · rw [h]; exact sumA29 b
  · rw [h]; exact sumA30 b
  · rw [h]; exact sumA31 b
  · rw [h]; exact sumA32 b
  · rw [h]; exact sumA33 b
  · rw [h]; exact sumA34 b
  · rw [h]; exact sumA35 b
  · rw [h]; exact sumA36 b
  · rw [h]; exact sumA37 b
  · rw [h]; exact sumA38 b
  · rw [h]; exact sumA39 b

end PEqualNP.Outside.L_lib_27734_aux

theorem PEqualNP.Outside.L_lib_27734 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 3, 4], [6, 9, 11], [9, 12, 15], [17, 19, 2], [9, 1, 20], [14, 22, 24], [26, 25, 28], [1, 20, 31], [32, 35, 37], [39, 16, 41], [42, 10, 9], [28, 32, 44], [46, 48, 7], [51, 53, 54], [30, 1, 47], [31, 51, 44], [34, 17, 41], [56, 3, 58], [3, 39, 17], [33, 42, 12], [19, 21, 3], [25, 18, 49], [3, 57, 29], [21, 35, 61], [28, 23, 5], [36, 24, 29], [58, 32, 29], [37, 16, 19], [21, 32, 28], [47, 39, 7], [6, 14, 18], [63, 5, 61], [52, 36, 59], [26, 56, 50], [29, 63, 54], [24, 37, 52], [52, 0, 50], [38, 32, 1], [26, 28, 61]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 41) := by
  intro obstruction
  obtain ⟨C, f, ⟨sq, bad, minC, mapping⟩, size⟩ := obstruction PEqualNP.Outside.L_lib_27734_aux.instanceRows rfl
  exact PEqualNP.Outside.L_lib_27734_aux.boundedFoldImpossible PEqualNP.Outside.L_lib_27734_aux.shapeOK PEqualNP.Outside.L_lib_27734_aux.axesOK PEqualNP.Outside.L_lib_27734_aux.edgesOK
    (PEqualNP.Outside.L_lib_27734_aux.deletions_sound PEqualNP.Outside.L_lib_27734_aux.deletionOK) sq bad minC mapping
    (size.trans (by decide)) PEqualNP.Outside.L_lib_27734_aux.upper PEqualNP.Outside.L_lib_27734_aux.localBounds PEqualNP.Outside.L_lib_27734_aux.aggregate
