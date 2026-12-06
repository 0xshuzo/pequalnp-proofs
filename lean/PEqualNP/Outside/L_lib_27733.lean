import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27733_aux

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
  exact finish L ord fallback allC a b orderLen orderSrc cap (ha.trans (hb.trans hc))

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
  intro L ord _ _ a b len eq _ lower
  have sizeEq : C.length = F.length + (extrasRows F a.val b.val).length := by
    simpa only [List.length_map, len, List.length_append, List.length_range] using congrArg List.length eq
  exact (sumBound a b).not_ge (sizeEq ▸ lower)

def axisSlots (axes : List ℕ) (v : ℕ) : List ℕ :=
  (List.range axes.length).filter (fun i => axes.getD i 0 == v)

def clip (axes data : List ℕ) (v : ℕ) : List ℕ :=
  (axisSlots axes v).map (fun i => data.getD i 0)

lemma mem_axisSlots {axes : List ℕ} {v i : ℕ} :
    i ∈ axisSlots axes v ↔ i < axes.length ∧ axes.getD i 0 = v := by
  simp [axisSlots]

def globalScore (V : ℕ) (axes labels : List ℕ) : ℕ :=
  (Finset.range V).sum fun v => componentScore (clip axes labels v)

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

def closeChoices (cap : ℕ) (score : List ℕ → ℕ) (state : List ℕ) : List ChoiceList → Bool
  | [] => decide (score state < cap)
  | xs :: tail =>
    if xs.any (fun ij => state.getD ij.1 0 == state.getD ij.2 0) then
      closeChoices cap score state tail
    else if xs.length ≠ 1 ∧ score state < cap then true else
      xs.all (fun ij => closeChoices cap score (mergeSlots state ij.1 ij.2) tail)

lemma closeChoices_sound {cap : ℕ} {a : List ℕ} {score : List ℕ → ℕ}
    (upper : ∀ s, Refines s a → a.toFinset.card ≤ score s)
    (lower : cap ≤ a.toFinset.card) {xs : List ChoiceList}
    (hc : ∀ ps ∈ xs, equalityChoice a ps) {s : List ℕ} (hr : Refines s a)
    (h : closeChoices cap score s xs = true) : False := by
  induction xs generalizing s with
  | nil =>
    have hh : score s < cap := of_decide_eq_true h
    exact (lower.trans (upper s hr)).not_gt hh
  | cons ys zs ih =>
    have tail : ∀ ps ∈ zs, equalityChoice a ps := fun p hp => hc p (List.mem_cons_of_mem _ hp)
    rw [closeChoices] at h
    by_cases yes : ys.any (fun ij => s.getD ij.1 0 == s.getD ij.2 0) = true
    · rw [ite_eq_left yes] at h
      exact ih tail hr h
    · rw [ite_eq_right yes] at h
      by_cases hb : ys.length ≠ 1 ∧ score s < cap
      · exact (lower.trans (upper s hr)).not_gt hb.2
      · rw [ite_eq_right hb] at h
        obtain ⟨p, hp, hi, hj, eq⟩ := hc ys List.mem_cons_self
        exact ih tail (mergeSlots_sound hr (hr.1.symm ▸ hi) (hr.1.symm ▸ hj) eq)
          (List.all_eq_true.mp h p hp)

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

def paintProof (F : Formula) (E : List Edge) (V : ℕ) (order : List ℕ) (paints : List ℕ) : Bool :=
  paints.all (goodPaint F order) &&
    closeChoices order.length (globalScore V (axisVector F order)) (List.range (3 * order.length))
      (orderedChoices F E order paints)

lemma paintProof_sound {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f)
    {V : ℕ} (axes : ∀ (d : Fin F.length) (p : Fin 3), clauseVar F d.val p.val < V)
    {rk : Rank} {E : List Edge} (eh : checkedEdges F rk E = true)
    (bad : Unsat C) (minC : Minimal C) (sq : square C) (len : R.order.length = C.length)
    {paints : List ℕ} (pf : paintProof F E V R.orig paints = true) : False := by
  obtain ⟨ha, hc⟩ := Bool.and_eq_true_iff.mp pf
  have caps := R.capacity axes bad minC sq
    (fun s v => componentScore (clip (axisVector F R.orig) s v)) (fun _ _ _ h => h)
  have lower : R.orig.length ≤ R.aliases.toFinset.card := by
    rw [R.orig_len, len]
    exact caps.1
  refine closeChoices_sound (xs := orderedChoices F E R.orig paints)
    (score := globalScore V (axisVector F R.orig)) caps.2 lower ?_ distinctInitial ?_
  · intro opts ho
    have hm : opts ∈ E.map (edgeChoices R.orig) ++ paints.map (clashChoices F R.orig) := by
      exact mem_orderedChoices ho
    rcases List.mem_append.mp hm with he | hp
    · obtain ⟨e, em, rfl⟩ := List.mem_map.mp he
      obtain ⟨i, hi⟩ := List.get_of_mem em
      have valid := checkedEdges_sound eh i
      change ValidEdge F rk (E.get i) at valid
      rw [hi] at valid
      exact R.edgeConflicts bad valid
    · obtain ⟨m, mem, rfl⟩ := List.mem_map.mp hp
      exact R.paintConflicts bad (List.all_eq_true.mp ha m mem)
  · rw [R.aliases_len, ← R.orig_len]
    exact hc

lemma rasterOrder {C F : Formula} {f : ℕ → ℕ} (sh : Shape F) (bad : Unsat C)
    (minimal : Minimal F) (mapping : mapsInto C F f) (size : C.length ≤ F.length + 2) :
    ∃ (R : Raster C F f) (a b : Fin (F.length + 1)), R.order.length = C.length ∧
      R.orig = List.range F.length ++ extrasRows F a.val b.val := by
  classical
  let L := availableLift mapping
  have neC : 0 < C.length := by
    by_contra! h
    exact bad ⟨fun _ => false, fun c hc => (by omega : False).elim⟩
  choose rep hRep using originOnto L bad minimal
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
  have first : (List.ofFn rep).map origin = List.range F.length := by
    apply List.ext_getElem (by simp)
    intro i h h'
    rw [List.getElem_map, List.getElem_ofFn, List.getElem_range]
    exact congrArg Fin.val (hRep ⟨i, by simpa using h'⟩)
  refine ⟨⟨L, sh, ord, allC, ⟨0, neC⟩⟩, a, b, ?_, ?_⟩
  · simp [ord, count]; omega
  · change ord.map origin = List.range F.length ++ extrasRows F a.val b.val
    rw [List.map_append, first, pad]
    rfl

lemma paintFoldImpossible {C F : Formula} {f : ℕ → ℕ} {rk : Rank} {E : List Edge} {V cap : ℕ}
    (sh : Shape F) (axes : ∀ (d : Fin F.length) (p : Fin 3), clauseVar F d.val p.val < V)
    (eh : checkedEdges F rk E = true) (minF : Minimal F) (sq : square C)
    (bad : Unsat C) (minC : Minimal C) (maps : mapsInto C F f)
    (size : C.length ≤ cap) (capOK : cap ≤ F.length + 2)
    (palettes : ℕ → ℕ → List ℕ)
    (allProofs : ∀ a b : Fin (F.length + 1), F.length + (extrasRows F a.val b.val).length ≤ cap →
      paintProof F E V (List.range F.length ++ extrasRows F a.val b.val) (palettes a.val b.val) = true) :
    False := by
  obtain ⟨R, a, b, len, orig⟩ := rasterOrder sh bad minF maps (size.trans capOK)
  have hlen : C.length = F.length + (extrasRows F a.val b.val).length := by
    simpa only [R.orig_len, len, List.length_append, List.length_range] using congrArg List.length orig
  apply paintProof_sound R axes eh bad minC sq len (paints := palettes a.val b.val)
  rw [orig]
  exact allProofs a b (hlen ▸ size)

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

def focusedProof (F : Formula) (E : List Edge) (V : ℕ) (order : List ℕ)
    (upper : ℕ → ℕ) (focus paints : List ℕ) : Bool :=
  paints.all (goodPaint F order) &&
    closeChoices order.length (fun s => (Finset.range V).sum (focusScore (axisVector F order) upper focus s))
      (List.range (3 * order.length))
      (orderedChoices F (E.filter fun e => decide (e.axis ∈ focus)) order paints)

lemma focusedProof_sound {C F : Formula} {f : ℕ → ℕ} (R : Raster C F f)
    {V : ℕ} (axes : ∀ (d : Fin F.length) (p : Fin 3), clauseVar F d.val p.val < V)
    {rk : Rank} {E : List Edge} (eh : checkedEdges F rk E = true)
    (bad : Unsat C) (minC : Minimal C) (sq : square C) (len : R.order.length = C.length)
    {upper : ℕ → ℕ}
    (caps : ∀ v < V, (aliasTable R.lift R.order v).toFinset.card ≤ upper v)
    {focus paints : List ℕ} (pf : focusedProof F E V R.orig upper focus paints = true) : False := by
  obtain ⟨ha, hc⟩ := Bool.and_eq_true_iff.mp pf
  let scored := focusScore (axisVector F R.orig) upper focus
  have caps' := R.capacity axes bad minC sq scored (by
    intro s v hv h
    have base := (Finset.card_le_card (R.aliasBelow v)).trans (caps v hv)
    by_cases belongs : v ∈ focus
    · simpa only [scored, focusScore, ite_eq_left belongs] using le_min base h
    · simpa only [scored, focusScore, ite_eq_right belongs] using base)
  have lower : R.orig.length ≤ R.aliases.toFinset.card := by
    rw [R.orig_len, len]
    exact caps'.1
  let relevant := E.filter (fun e => decide (e.axis ∈ focus))
  refine closeChoices_sound (xs := orderedChoices F relevant R.orig paints)
    (score := fun s => (Finset.range V).sum (scored s)) caps'.2 lower ?_ distinctInitial ?_
  · intro opts ho
    have hm : opts ∈ relevant.map (edgeChoices R.orig) ++ paints.map (clashChoices F R.orig) :=
      mem_orderedChoices ho
    rcases List.mem_append.mp hm with he | hp
    · obtain ⟨e, em, rfl⟩ := List.mem_map.mp he
      obtain ⟨i, hi⟩ := List.get_of_mem (List.mem_filter.mp em).1
      have valid := checkedEdges_sound eh i
      change ValidEdge F rk (E.get i) at valid
      rw [hi] at valid
      exact R.edgeConflicts bad valid
    · obtain ⟨m, mem, rfl⟩ := List.mem_map.mp hp
      exact R.paintConflicts bad (List.all_eq_true.mp ha m mem)
  · rw [R.aliases_len, ← R.orig_len]
    exact hc

lemma mixedFoldImpossible {C F : Formula} {f : ℕ → ℕ} {rk : Rank} {E : List Edge} {V cap : ℕ}
    (sh : Shape F) (axes : ∀ (d : Fin F.length) (p : Fin 3), clauseVar F d.val p.val < V)
    (eh : checkedEdges F rk E = true) (minF : Minimal F) (sq : square C)
    (bad : Unsat C) (minC : Minimal C) (maps : mapsInto C F f)
    (size : C.length ≤ cap) (capOK : cap ≤ F.length + 2)
    (upper : ℕ → ℕ → ℕ → ℕ) (focus palettes : ℕ → ℕ → List ℕ)
    (localBound : ∀ (v : Fin V) (a b : Fin (F.length + 1)),
      joinChecks (withExtras F v.val a.val b.val) (axisEdges E v.val) (upper v.val a.val b.val) = true)
    (allProofs : ∀ a b : Fin (F.length + 1), F.length + (extrasRows F a.val b.val).length ≤ cap →
      ((Finset.range V).sum fun v => upper v a.val b.val) < F.length + (extrasRows F a.val b.val).length ∨
      focusedProof F E V (List.range F.length ++ extrasRows F a.val b.val) (fun v => upper v a.val b.val)
        (focus a.val b.val) (palettes a.val b.val) = true) :
    False := by
  apply boundedFoldWith sh axes eh minF sq bad minC maps (size.trans capOK) upper localBound
  intro L ord backup covered a b len orig caps lower
  have sizeEq : C.length = F.length + (extrasRows F a.val b.val).length := by
    simpa only [List.length_map, len, List.length_append, List.length_range] using congrArg List.length orig
  rcases allProofs a b (sizeEq ▸ size) with bound | cert
  · exact bound.not_ge (sizeEq ▸ lower)
  · let R : Raster C F f := ⟨L, sh, ord, covered, backup⟩
    apply focusedProof_sound R axes eh bad minC sq len caps (focus := focus a.val b.val)
      (paints := palettes a.val b.val)
    change focusedProof F E V (ord.map (fun c => (L.origin c).val)) (fun v => upper v a.val b.val)
      (focus a.val b.val) (palettes a.val b.val) = true
    rw [orig]
    exact cert


abbrev ScorePlan := ℕ × List (ℕ × ℕ × List ℕ)
abbrev PaintPlan := ScorePlan × List ChoiceList

def scorePlan (V : ℕ) (ax : List ℕ) (upper : ℕ → ℕ) (focus : List ℕ) : ScorePlan :=
  ((Finset.range V).sum (fun v => if v ∈ focus then 0 else upper v),
    ((List.range V).filter (fun v => decide (v ∈ focus))).map (fun v => (v, upper v, axisSlots ax v)))

def runPlan (p : ScorePlan) (s : List ℕ) : ℕ :=
  p.1 + p.2.toFinset.sum (fun q => min q.2.1 (componentScore (q.2.2.map (fun i => s.getD i 0))))

lemma runPlan_eq (V : ℕ) (ax : List ℕ) (upper : ℕ → ℕ) (focus s : List ℕ) :
    runPlan (scorePlan V ax upper focus) s = (Finset.range V).sum (focusScore ax upper focus s) := by
  let b (v : ℕ) := (v, upper v, axisSlots ax v)
  let g (d : ℕ × ℕ × List ℕ) := min d.2.1 (componentScore (d.2.2.map fun i => s.getD i 0))
  have he : (((List.range V).filter (fun v => decide (v ∈ focus))).map b).toFinset =
      ((Finset.range V).filter (fun v => v ∈ focus)).image b := by
    ext x
    simp [List.mem_range]
  change (Finset.range V).sum (fun v => if v ∈ focus then 0 else upper v) +
    (((List.range V).filter (fun v => decide (v ∈ focus))).map b).toFinset.sum g = _
  rw [he, Finset.sum_image (fun _ _ _ _ eq => congrArg Prod.fst eq)]
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases k : v ∈ focus <;> simp [k, b, focusScore, clip]

def paintPlan (F : Formula) (E : List Edge) (V : ℕ) (order : List ℕ)
    (upper : ℕ → ℕ) (focus paints : List ℕ) : PaintPlan :=
  (scorePlan V (axisVector F order) upper focus,
    orderedChoices F (E.filter fun e => decide (e.axis ∈ focus)) order paints)

def fastPaint (F : Formula) (E : List Edge) (V : ℕ) (order : List ℕ)
    (upper : ℕ → ℕ) (focus paints : List ℕ) (p : PaintPlan) : Bool :=
  (decide (p = paintPlan F E V order upper focus paints) && paints.all (goodPaint F order)) &&
    closeChoices order.length (runPlan p.1) (List.range (3 * order.length)) p.2

lemma fastPaint_sound {F : Formula} {E : List Edge} {V : ℕ} {order : List ℕ}
    {upper : ℕ → ℕ} {focus paints : List ℕ} {p : PaintPlan}
    (cert : fastPaint F E V order upper focus paints p = true) :
    focusedProof F E V order upper focus paints = true := by
  obtain ⟨⟨eq, good⟩, witness⟩ :=
    (show (decide (p = paintPlan F E V order upper focus paints) = true ∧
      paints.all (goodPaint F order) = true) ∧
      closeChoices order.length (runPlan p.1) (List.range (3 * order.length)) p.2 = true from by
      simpa only [fastPaint, Bool.and_eq_true] using cert)
  have eq' := of_decide_eq_true eq
  subst p
  have named : runPlan (scorePlan V (axisVector F order) upper focus) =
      fun s => (Finset.range V).sum (focusScore (axisVector F order) upper focus s) :=
    funext (runPlan_eq V (axisVector F order) upper focus)
  rw [paintPlan] at witness
  change closeChoices order.length (runPlan (scorePlan V (axisVector F order) upper focus))
    (List.range (3 * order.length))
    (orderedChoices F (E.filter fun e => decide (e.axis ∈ focus)) order paints) = true at witness
  rw [named] at witness
  exact Bool.and_eq_true_iff.mpr ⟨good, witness⟩

lemma fastFoldImpossible {C F : Formula} {f : ℕ → ℕ} {rk : Rank} {E : List Edge} {V cap : ℕ}
    (sh : Shape F) (axes : ∀ (d : Fin F.length) (p : Fin 3), clauseVar F d.val p.val < V)
    (eh : checkedEdges F rk E = true) (minF : Minimal F) (sq : square C)
    (bad : Unsat C) (minC : Minimal C) (maps : mapsInto C F f)
    (size : C.length ≤ cap) (capOK : cap ≤ F.length + 2)
    (upper : ℕ → ℕ → ℕ → ℕ) (focus palettes : ℕ → ℕ → List ℕ)
    (plans : ℕ → ℕ → PaintPlan)
    (localBound : ∀ (v : Fin V) (a b : Fin (F.length + 1)),
      joinChecks (withExtras F v.val a.val b.val) (axisEdges E v.val) (upper v.val a.val b.val) = true)
    (allProofs : ∀ a b : Fin (F.length + 1), F.length + (extrasRows F a.val b.val).length ≤ cap →
      ((Finset.range V).sum fun v => upper v a.val b.val) < F.length + (extrasRows F a.val b.val).length ∨
      fastPaint F E V (List.range F.length ++ extrasRows F a.val b.val) (fun v => upper v a.val b.val)
        (focus a.val b.val) (palettes a.val b.val) (plans a.val b.val) = true) : False := by
  apply mixedFoldImpossible sh axes eh minF sq bad minC maps size capOK upper focus palettes localBound
  intro a b hb
  exact (allProofs a b hb).imp id fastPaint_sound


def instanceRows : Formula := [
  [0, 2, 5], [6, 9, 10], [7, 12, 14], [14, 16, 19], [8, 6, 21], [10, 22, 25], [27, 23, 29], [30, 3, 32], 
  [31, 34, 29], [31, 16, 11], [4, 36, 7], [39, 18, 24], [39, 41, 43], [28, 8, 3], [44, 46, 49], 
  [46, 48, 25], [39, 42, 16], [50, 2, 34], [45, 21, 23], [20, 13, 51], [48, 23, 44], [19, 4, 7], 
  [6, 29, 46], [53, 1, 32], [13, 54, 30], [6, 31, 53], [54, 45, 12], [28, 27, 34], [51, 5, 36], 
  [9, 48, 28], [24, 16, 48], [12, 28, 43], [29, 40, 43], [9, 53, 30]
]

def masks : List ℕ := [
  240035788, 241133485, 102163720, 102163848, 112620704, 112620680, 95878366, 110618509, 43054386, 
  32684146, 225618120, 105817416, 105293128, 72329039, 84911967, 25864053, 256707213, 225249997, 258805453, 
  258804429, 258385096, 107915208, 128892120, 91142349, 61414513, 208315232, 195566704, 172499744, 
  224823496, 208578526, 241607880, 258214024, 257165448, 158763213
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem shapeOK : Shape instanceRows := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem axesOK : ∀ d : Fin 34, ∀ p : Fin 3, clauseVar instanceRows d.val p.val < 28 := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem deletionOK : checkDeletes instanceRows masks = true := by
  decide +kernel


def rank : Rank := Prod.fst

def edges0 : List Edge := [
  ⟨0, 0, 0, 23, 1, 240035788, true⟩,
  ⟨1, 0, 1, 13, 2, 68069196, true⟩,
  ⟨1, 0, 1, 17, 1, 101640076, true⟩,
  ⟨1, 7, 1, 13, 2, 72328141, true⟩,
  ⟨1, 7, 1, 17, 1, 102754189, true⟩,
  ⟨1, 13, 2, 17, 1, 35579805, true⟩,
  ⟨2, 0, 2, 10, 0, 177563571, true⟩,
  ⟨2, 0, 2, 21, 1, 28399667, true⟩,
  ⟨2, 0, 2, 28, 1, 43075507, true⟩,
  ⟨3, 1, 0, 4, 1, 158051159, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges0OK : checkedEdges instanceRows rank edges0 = true := by
  decide +kernel


def edges1 : List Edge := [
  ⟨3, 1, 0, 22, 0, 61774929, true⟩,
  ⟨3, 10, 2, 25, 0, 177563575, true⟩,
  ⟨4, 1, 1, 33, 0, 246764714, true⟩,
  ⟨4, 4, 0, 13, 1, 179655841, true⟩,
  ⟨4, 4, 0, 33, 0, 246764706, true⟩,
  ⟨4, 13, 1, 29, 0, 70232014, true⟩,
  ⟨4, 13, 1, 33, 0, 233379938, true⟩,
  ⟨4, 29, 0, 33, 0, 233920610, true⟩,
  ⟨5, 1, 2, 5, 0, 157985618, true⟩,
  ⟨5, 1, 2, 9, 2, 157988946, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges1OK : checkedEdges instanceRows rank edges1 = true := by
  decide +kernel


def edges2 : List Edge := [
  ⟨5, 5, 0, 9, 2, 28767326, true⟩,
  ⟨6, 2, 1, 31, 0, 102163720, true⟩,
  ⟨6, 19, 1, 31, 0, 69134222, true⟩,
  ⟨6, 24, 0, 31, 0, 207545230, true⟩,
  ⟨6, 26, 2, 31, 0, 73327502, true⟩,
  ⟨7, 2, 2, 3, 0, 110552328, true⟩,
  ⟨8, 3, 1, 30, 1, 166271607, true⟩,
  ⟨8, 9, 1, 16, 2, 11727986, true⟩,
  ⟨8, 9, 1, 30, 1, 27964530, true⟩,
  ⟨8, 16, 2, 30, 1, 25778871, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges2OK : checkedEdges instanceRows rank edges2 = true := by
  decide +kernel


def edges3 : List Edge := [
  ⟨9, 3, 2, 21, 0, 102163848, true⟩,
  ⟨9, 11, 1, 21, 0, 103720264, true⟩,
  ⟨10, 4, 2, 18, 1, 225941727, true⟩,
  ⟨10, 18, 1, 19, 0, 143745975, true⟩,
  ⟨11, 5, 1, 6, 1, 95941855, true⟩,
  ⟨11, 5, 1, 20, 1, 112546959, true⟩,
  ⟨11, 18, 2, 20, 1, 10048439, true⟩,
  ⟨12, 5, 2, 15, 2, 239864608, true⟩,
  ⟨12, 5, 2, 30, 0, 256641824, true⟩,
  ⟨12, 15, 2, 30, 0, 59418416, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges3OK : checkedEdges instanceRows rank edges3 = true := by
  decide +kernel


def edges4 : List Edge := [
  ⟨13, 6, 0, 27, 1, 239862560, true⟩,
  ⟨14, 6, 2, 22, 1, 239666081, true⟩,
  ⟨14, 8, 2, 22, 1, 206250789, true⟩,
  ⟨14, 13, 0, 29, 2, 233904226, true⟩,
  ⟨14, 13, 0, 31, 1, 67872590, true⟩,
  ⟨14, 13, 0, 32, 0, 69969742, true⟩,
  ⟨14, 22, 1, 27, 0, 95657054, true⟩,
  ⟨14, 29, 2, 31, 1, 9090418, true⟩,
  ⟨14, 29, 2, 32, 0, 11187570, true⟩,
  ⟨14, 31, 1, 32, 0, 27859639, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges4OK : checkedEdges instanceRows rank edges4 = true := by
  decide +kernel


def edges5 : List Edge := [
  ⟨15, 7, 0, 8, 0, 43800498, true⟩,
  ⟨15, 7, 0, 9, 0, 165681266, true⟩,
  ⟨15, 8, 0, 9, 0, 165812337, true⟩,
  ⟨15, 8, 0, 25, 1, 225581120, true⟩,
  ⟨15, 8, 0, 33, 2, 158472256, true⟩,
  ⟨15, 9, 0, 24, 2, 206529422, true⟩,
  ⟨16, 7, 2, 23, 2, 200562866, true⟩,
  ⟨17, 8, 1, 17, 2, 102623167, true⟩,
  ⟨17, 8, 1, 27, 2, 95739102, true⟩,
  ⟨18, 10, 1, 28, 2, 225622216, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges5OK : checkedEdges instanceRows rank edges5 = true := by
  decide +kernel


def edges6 : List Edge := [
  ⟨19, 11, 0, 12, 0, 166812343, true⟩,
  ⟨19, 11, 0, 16, 0, 164715191, true⟩,
  ⟨19, 12, 0, 16, 0, 197204145, true⟩,
  ⟨20, 12, 1, 32, 1, 264575137, true⟩,
  ⟨21, 12, 2, 16, 1, 239510856, true⟩,
  ⟨21, 12, 2, 31, 2, 256120832, true⟩,
  ⟨21, 16, 1, 31, 2, 189274800, true⟩,
  ⟨21, 16, 1, 32, 2, 164190903, true⟩,
  ⟨21, 31, 2, 32, 2, 206301183, true⟩,
  ⟨22, 14, 0, 18, 0, 51220447, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges6OK : checkedEdges instanceRows rank edges6 = true := by
  decide +kernel


def edges7 : List Edge := [
  ⟨22, 14, 0, 20, 2, 51292125, true⟩,
  ⟨22, 18, 0, 26, 1, 68084622, true⟩,
  ⟨23, 14, 1, 15, 0, 51292081, true⟩,
  ⟨23, 14, 1, 22, 2, 52870361, true⟩,
  ⟨24, 14, 2, 29, 1, 248797320, true⟩,
  ⟨24, 14, 2, 30, 2, 248256800, true⟩,
  ⟨24, 15, 1, 29, 1, 240408712, true⟩,
  ⟨24, 15, 1, 30, 2, 239868192, true⟩,
  ⟨24, 20, 0, 29, 1, 244602912, true⟩,
  ⟨24, 20, 0, 30, 2, 244062496, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges7OK : checkedEdges instanceRows rank edges7 = true := by
  decide +kernel


def edges8 : List Edge := [
  ⟨24, 29, 1, 30, 2, 42906928, true⟩,
  ⟨25, 17, 0, 19, 2, 233904193, true⟩,
  ⟨25, 19, 2, 28, 0, 10057655, true⟩,
  ⟨26, 23, 0, 33, 1, 157358194, true⟩,
  ⟨26, 25, 2, 33, 1, 196435135, true⟩,
  ⟨27, 24, 1, 26, 0, 61938801, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem edges8OK : checkedEdges instanceRows rank edges8 = true := by
  decide +kernel


def edges : List Edge := edges0 ++ edges1 ++ edges2 ++ edges3 ++ edges4 ++ edges5 ++ edges6 ++ edges7 ++ edges8

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
lemma edgesOK : checkedEdges instanceRows rank edges = true :=
  checkedEdges_append (a := edges0) (b := edges1 ++ edges2 ++ edges3 ++ edges4 ++ edges5 ++ edges6 ++ edges7 ++ edges8) edges0OK (checkedEdges_append (a := edges1) (b := edges2 ++ edges3 ++ edges4 ++ edges5 ++ edges6 ++ edges7 ++ edges8) edges1OK (checkedEdges_append (a := edges2) (b := edges3 ++ edges4 ++ edges5 ++ edges6 ++ edges7 ++ edges8) edges2OK (checkedEdges_append (a := edges3) (b := edges4 ++ edges5 ++ edges6 ++ edges7 ++ edges8) edges3OK (checkedEdges_append (a := edges4) (b := edges5 ++ edges6 ++ edges7 ++ edges8) edges4OK (checkedEdges_append (a := edges5) (b := edges6 ++ edges7 ++ edges8) edges5OK (checkedEdges_append (a := edges6) (b := edges7 ++ edges8) edges6OK (checkedEdges_append (a := edges7) (b := edges8) edges7OK (edges8OK))))))))

def incidence : List (List ℕ) := [
  [0, 23], [0, 7, 13, 17], [0, 10, 21, 28], [1, 2, 4, 10, 21, 22, 25], [1, 4, 13, 29, 33], [1, 5, 9], 
  [2, 19, 24, 26, 31], [2, 3], [3, 9, 16, 30], [3, 11, 21], [4, 18, 19], [5, 6, 18, 20], [5, 11, 15, 30], 
  [6, 27], [6, 8, 13, 22, 27, 29, 31, 32], [7, 8, 9, 24, 25, 33], [7, 23], [8, 17, 27], [10, 28], 
  [11, 12, 16], [12, 32], [12, 16, 31, 32], [14, 18, 20, 26], [14, 15, 22], [14, 15, 20, 29, 30], 
  [17, 19, 28], [23, 25, 33], [24, 26]
]

def pairs : List (List (ℕ × ℕ)) := [
  [(0, 23)],
  [(0, 13), (0, 17), (7, 13), (7, 17), (13, 17)],
  [(0, 10), (0, 21), (0, 28)],
  [(1, 4), (1, 22), (10, 25)],
  [(1, 33), (4, 13), (4, 33), (13, 29), (13, 33), (29, 33)],
  [(1, 5), (1, 9), (5, 9)],
  [(2, 31), (19, 31), (24, 31), (26, 31)],
  [(2, 3)],
  [(3, 30), (9, 16), (9, 30), (16, 30)],
  [(3, 21), (11, 21)],
  [(4, 18), (18, 19)],
  [(5, 6), (5, 20), (18, 20)],
  [(5, 15), (5, 30), (15, 30)],
  [(6, 27)],
  [(6, 22), (8, 22), (13, 29), (13, 31), (13, 32), (22, 27), (29, 31), (29, 32), (31, 32)],
  [(7, 8), (7, 9), (8, 9), (8, 25), (8, 33), (9, 24)],
  [(7, 23)],
  [(8, 17), (8, 27)],
  [(10, 28)],
  [(11, 12), (11, 16), (12, 16)],
  [(12, 32)],
  [(12, 16), (12, 31), (16, 31), (16, 32), (31, 32)],
  [(14, 18), (14, 20), (18, 26)],
  [(14, 15), (14, 22)],
  [(14, 29), (14, 30), (15, 29), (15, 30), (20, 29), (20, 30), (29, 30)],
  [(17, 19), (19, 28)],
  [(23, 33), (25, 33)],
  [(24, 26)]
]

def codes : List ℕ := [
  4581368098, 84510045052334150831310971426, 84511253978153765460485743139, 
  23158417874535518862585645603662697820442023481963025465016754741781314421828, 
  1573828721115663223316277688489022978138658, 1229784110791266850, 
  1573828726307960081851105317019519307358754, 4581368098, 89461880767339397845230887458, 
  1301859297015239202, 1234287710687072802, 89463089694311933979012510242, 89791917516166249272683143714, 
  4581368098, 
  4556774380335990023746721039767790498157939747897674697983427298181924124971248211756327464284979, 
  6695676953253405099564185933542246060576299012845052502562, 4581368098, 1230065585767981602, 4581368098, 
  1229784110791266850, 4581368098, 84510045052334150831310971426, 84530596791267599596001567282, 
  1230065585767981602, 1486716352107153240112411732498549048484386, 1234287710687072802, 
  1301859297015239202, 4581368098
]


def part (v : ℕ) : List ℕ := incidence.getD v []
def arcs (v : ℕ) : List (ℕ × ℕ) := pairs.getD v []

def codeAt (v i j : ℕ) : ℕ :=
  (codes.getD v 0 >>> (4 * (i * ((part v).length + 1) + j))) % 16

def upper (v a b : ℕ) : ℕ := codeAt v ((part v).idxOf a) ((part v).idxOf b)


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem incidenceOK : ∀ v : Fin 28, axisRows instanceRows v.val = part v.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem pairsOK : ∀ v : Fin 28, axisEdges edges v.val = arcs v.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart0 : ∀ i j : Fin 3, joinChecks (slots (part 0) 34 i.val j.val) (arcs 0) (codeAt 0 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart1 : ∀ i j : Fin 5, joinChecks (slots (part 1) 34 i.val j.val) (arcs 1) (codeAt 1 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart2 : ∀ i j : Fin 5, joinChecks (slots (part 2) 34 i.val j.val) (arcs 2) (codeAt 2 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart3_0 : ∀ j : Fin 8, joinChecks (slots (part 3) 34 0 j.val) (arcs 3) (codeAt 3 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart3_1 : ∀ j : Fin 8, joinChecks (slots (part 3) 34 1 j.val) (arcs 3) (codeAt 3 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart3_2 : ∀ j : Fin 8, joinChecks (slots (part 3) 34 2 j.val) (arcs 3) (codeAt 3 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart3_3 : ∀ j : Fin 8, joinChecks (slots (part 3) 34 3 j.val) (arcs 3) (codeAt 3 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart3_4 : ∀ j : Fin 8, joinChecks (slots (part 3) 34 4 j.val) (arcs 3) (codeAt 3 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart3_5 : ∀ j : Fin 8, joinChecks (slots (part 3) 34 5 j.val) (arcs 3) (codeAt 3 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart3_6 : ∀ j : Fin 8, joinChecks (slots (part 3) 34 6 j.val) (arcs 3) (codeAt 3 6 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart3_7 : ∀ j : Fin 8, joinChecks (slots (part 3) 34 7 j.val) (arcs 3) (codeAt 3 7 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart3 (i j : Fin 8) : joinChecks (slots (part 3) 34 i.val j.val) (arcs 3) (codeAt 3 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
  rcases indices with h | h | h | h | h | h | h | h
  · rw [h]; exact checkPart3_0 j
  · rw [h]; exact checkPart3_1 j
  · rw [h]; exact checkPart3_2 j
  · rw [h]; exact checkPart3_3 j
  · rw [h]; exact checkPart3_4 j
  · rw [h]; exact checkPart3_5 j
  · rw [h]; exact checkPart3_6 j
  · rw [h]; exact checkPart3_7 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart4_0 : ∀ j : Fin 6, joinChecks (slots (part 4) 34 0 j.val) (arcs 4) (codeAt 4 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart4_1 : ∀ j : Fin 6, joinChecks (slots (part 4) 34 1 j.val) (arcs 4) (codeAt 4 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart4_2 : ∀ j : Fin 6, joinChecks (slots (part 4) 34 2 j.val) (arcs 4) (codeAt 4 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart4_3 : ∀ j : Fin 6, joinChecks (slots (part 4) 34 3 j.val) (arcs 4) (codeAt 4 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart4_4 : ∀ j : Fin 6, joinChecks (slots (part 4) 34 4 j.val) (arcs 4) (codeAt 4 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart4_5 : ∀ j : Fin 6, joinChecks (slots (part 4) 34 5 j.val) (arcs 4) (codeAt 4 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart4 (i j : Fin 6) : joinChecks (slots (part 4) 34 i.val j.val) (arcs 4) (codeAt 4 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases indices with h | h | h | h | h | h
  · rw [h]; exact checkPart4_0 j
  · rw [h]; exact checkPart4_1 j
  · rw [h]; exact checkPart4_2 j
  · rw [h]; exact checkPart4_3 j
  · rw [h]; exact checkPart4_4 j
  · rw [h]; exact checkPart4_5 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart5 : ∀ i j : Fin 4, joinChecks (slots (part 5) 34 i.val j.val) (arcs 5) (codeAt 5 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart6_0 : ∀ j : Fin 6, joinChecks (slots (part 6) 34 0 j.val) (arcs 6) (codeAt 6 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart6_1 : ∀ j : Fin 6, joinChecks (slots (part 6) 34 1 j.val) (arcs 6) (codeAt 6 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart6_2 : ∀ j : Fin 6, joinChecks (slots (part 6) 34 2 j.val) (arcs 6) (codeAt 6 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart6_3 : ∀ j : Fin 6, joinChecks (slots (part 6) 34 3 j.val) (arcs 6) (codeAt 6 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart6_4 : ∀ j : Fin 6, joinChecks (slots (part 6) 34 4 j.val) (arcs 6) (codeAt 6 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart6_5 : ∀ j : Fin 6, joinChecks (slots (part 6) 34 5 j.val) (arcs 6) (codeAt 6 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart6 (i j : Fin 6) : joinChecks (slots (part 6) 34 i.val j.val) (arcs 6) (codeAt 6 i.val j.val) = true := by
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
theorem checkPart7 : ∀ i j : Fin 3, joinChecks (slots (part 7) 34 i.val j.val) (arcs 7) (codeAt 7 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart8 : ∀ i j : Fin 5, joinChecks (slots (part 8) 34 i.val j.val) (arcs 8) (codeAt 8 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart9 : ∀ i j : Fin 4, joinChecks (slots (part 9) 34 i.val j.val) (arcs 9) (codeAt 9 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart10 : ∀ i j : Fin 4, joinChecks (slots (part 10) 34 i.val j.val) (arcs 10) (codeAt 10 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart11 : ∀ i j : Fin 5, joinChecks (slots (part 11) 34 i.val j.val) (arcs 11) (codeAt 11 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart12 : ∀ i j : Fin 5, joinChecks (slots (part 12) 34 i.val j.val) (arcs 12) (codeAt 12 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart13 : ∀ i j : Fin 3, joinChecks (slots (part 13) 34 i.val j.val) (arcs 13) (codeAt 13 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_0 : ∀ j : Fin 9, joinChecks (slots (part 14) 34 0 j.val) (arcs 14) (codeAt 14 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_1 : ∀ j : Fin 9, joinChecks (slots (part 14) 34 1 j.val) (arcs 14) (codeAt 14 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_2 : ∀ j : Fin 9, joinChecks (slots (part 14) 34 2 j.val) (arcs 14) (codeAt 14 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_3 : ∀ j : Fin 9, joinChecks (slots (part 14) 34 3 j.val) (arcs 14) (codeAt 14 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_4 : ∀ j : Fin 9, joinChecks (slots (part 14) 34 4 j.val) (arcs 14) (codeAt 14 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_5 : ∀ j : Fin 9, joinChecks (slots (part 14) 34 5 j.val) (arcs 14) (codeAt 14 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_6 : ∀ j : Fin 9, joinChecks (slots (part 14) 34 6 j.val) (arcs 14) (codeAt 14 6 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_7 : ∀ j : Fin 9, joinChecks (slots (part 14) 34 7 j.val) (arcs 14) (codeAt 14 7 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart14_8 : ∀ j : Fin 9, joinChecks (slots (part 14) 34 8 j.val) (arcs 14) (codeAt 14 8 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart14 (i j : Fin 9) : joinChecks (slots (part 14) 34 i.val j.val) (arcs 14) (codeAt 14 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by omega
  rcases indices with h | h | h | h | h | h | h | h | h
  · rw [h]; exact checkPart14_0 j
  · rw [h]; exact checkPart14_1 j
  · rw [h]; exact checkPart14_2 j
  · rw [h]; exact checkPart14_3 j
  · rw [h]; exact checkPart14_4 j
  · rw [h]; exact checkPart14_5 j
  · rw [h]; exact checkPart14_6 j
  · rw [h]; exact checkPart14_7 j
  · rw [h]; exact checkPart14_8 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart15_0 : ∀ j : Fin 7, joinChecks (slots (part 15) 34 0 j.val) (arcs 15) (codeAt 15 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart15_1 : ∀ j : Fin 7, joinChecks (slots (part 15) 34 1 j.val) (arcs 15) (codeAt 15 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart15_2 : ∀ j : Fin 7, joinChecks (slots (part 15) 34 2 j.val) (arcs 15) (codeAt 15 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart15_3 : ∀ j : Fin 7, joinChecks (slots (part 15) 34 3 j.val) (arcs 15) (codeAt 15 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart15_4 : ∀ j : Fin 7, joinChecks (slots (part 15) 34 4 j.val) (arcs 15) (codeAt 15 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart15_5 : ∀ j : Fin 7, joinChecks (slots (part 15) 34 5 j.val) (arcs 15) (codeAt 15 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart15_6 : ∀ j : Fin 7, joinChecks (slots (part 15) 34 6 j.val) (arcs 15) (codeAt 15 6 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart15 (i j : Fin 7) : joinChecks (slots (part 15) 34 i.val j.val) (arcs 15) (codeAt 15 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
  rcases indices with h | h | h | h | h | h | h
  · rw [h]; exact checkPart15_0 j
  · rw [h]; exact checkPart15_1 j
  · rw [h]; exact checkPart15_2 j
  · rw [h]; exact checkPart15_3 j
  · rw [h]; exact checkPart15_4 j
  · rw [h]; exact checkPart15_5 j
  · rw [h]; exact checkPart15_6 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart16 : ∀ i j : Fin 3, joinChecks (slots (part 16) 34 i.val j.val) (arcs 16) (codeAt 16 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart17 : ∀ i j : Fin 4, joinChecks (slots (part 17) 34 i.val j.val) (arcs 17) (codeAt 17 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart18 : ∀ i j : Fin 3, joinChecks (slots (part 18) 34 i.val j.val) (arcs 18) (codeAt 18 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart19 : ∀ i j : Fin 4, joinChecks (slots (part 19) 34 i.val j.val) (arcs 19) (codeAt 19 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart20 : ∀ i j : Fin 3, joinChecks (slots (part 20) 34 i.val j.val) (arcs 20) (codeAt 20 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart21 : ∀ i j : Fin 5, joinChecks (slots (part 21) 34 i.val j.val) (arcs 21) (codeAt 21 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart22 : ∀ i j : Fin 5, joinChecks (slots (part 22) 34 i.val j.val) (arcs 22) (codeAt 22 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart23 : ∀ i j : Fin 4, joinChecks (slots (part 23) 34 i.val j.val) (arcs 23) (codeAt 23 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart24_0 : ∀ j : Fin 6, joinChecks (slots (part 24) 34 0 j.val) (arcs 24) (codeAt 24 0 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart24_1 : ∀ j : Fin 6, joinChecks (slots (part 24) 34 1 j.val) (arcs 24) (codeAt 24 1 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart24_2 : ∀ j : Fin 6, joinChecks (slots (part 24) 34 2 j.val) (arcs 24) (codeAt 24 2 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart24_3 : ∀ j : Fin 6, joinChecks (slots (part 24) 34 3 j.val) (arcs 24) (codeAt 24 3 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart24_4 : ∀ j : Fin 6, joinChecks (slots (part 24) 34 4 j.val) (arcs 24) (codeAt 24 4 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart24_5 : ∀ j : Fin 6, joinChecks (slots (part 24) 34 5 j.val) (arcs 24) (codeAt 24 5 j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma checkPart24 (i j : Fin 6) : joinChecks (slots (part 24) 34 i.val j.val) (arcs 24) (codeAt 24 i.val j.val) = true := by
  have within := i.isLt
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases indices with h | h | h | h | h | h
  · rw [h]; exact checkPart24_0 j
  · rw [h]; exact checkPart24_1 j
  · rw [h]; exact checkPart24_2 j
  · rw [h]; exact checkPart24_3 j
  · rw [h]; exact checkPart24_4 j
  · rw [h]; exact checkPart24_5 j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart25 : ∀ i j : Fin 4, joinChecks (slots (part 25) 34 i.val j.val) (arcs 25) (codeAt 25 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart26 : ∀ i j : Fin 4, joinChecks (slots (part 26) 34 i.val j.val) (arcs 26) (codeAt 26 i.val j.val) = true := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem checkPart27 : ∀ i j : Fin 3, joinChecks (slots (part 27) 34 i.val j.val) (arcs 27) (codeAt 27 i.val j.val) = true := by
  decide +kernel



set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
lemma localBounds (v : Fin 28) (a b : Fin 35) :
    joinChecks (withExtras instanceRows v.val a.val b.val) (axisEdges edges v.val) (upper v.val a.val b.val) = true := by
  unfold upper
  rw [← slots_eq, incidenceOK v, pairsOK v]
  have within := v.isLt
  have indices : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨ v.val = 5 ∨ v.val = 6 ∨ v.val = 7 ∨ v.val = 8 ∨ v.val = 9 ∨ v.val = 10 ∨ v.val = 11 ∨ v.val = 12 ∨ v.val = 13 ∨ v.val = 14 ∨ v.val = 15 ∨ v.val = 16 ∨ v.val = 17 ∨ v.val = 18 ∨ v.val = 19 ∨ v.val = 20 ∨ v.val = 21 ∨ v.val = 22 ∨ v.val = 23 ∨ v.val = 24 ∨ v.val = 25 ∨ v.val = 26 ∨ v.val = 27 := by omega
  rcases indices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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


def book : List (ℕ × ℕ × List ℕ) := [
  (14, 30, [90016923279971579593388026258632, 193938049111191091722148390869815]),
  (30, 14, [54522706473581156351480336508104, 264926482723971938205963770370871])
]

def entry (ls : List (ℕ × ℕ × List ℕ)) (a b : ℕ) : List ℕ :=
  ((ls.find? fun q => q.1 == a && q.2.1 == b).map fun q => q.2.2).getD []

def palettes : ℕ → ℕ → List ℕ := entry book

def focusBook : List (ℕ × ℕ × List ℕ) := [
  (14, 30, [12]),
  (30, 14, [12])
]

def focuses : ℕ → ℕ → List ℕ := entry focusBook

def planBook : List (ℕ × ℕ × PaintPlan) := [
  (14, 30, ((34, [(12, 2, [17, 35, 47, 90, 105])]), [
      [(17, 47)],
      [(17, 90), (17, 105)],
      [(47, 90), (47, 105)],
      [(17, 35), (17, 90), (35, 47), (35, 105), (47, 90), (90, 105)],
      [(17, 35), (17, 105), (35, 47), (35, 90), (47, 105), (90, 105)]
    ])),
  (30, 14, ((34, [(12, 2, [17, 35, 47, 90, 102])]), [
      [(17, 47)],
      [(17, 90), (17, 102)],
      [(47, 90), (47, 102)],
      [(17, 35), (17, 90), (35, 47), (35, 102), (47, 90), (90, 102)],
      [(17, 35), (17, 102), (35, 47), (35, 90), (47, 102), (90, 102)]
    ]))
]

def plans (a b : ℕ) : PaintPlan :=
  ((planBook.find? fun q => q.1 == a && q.2.1 == b).map fun q => q.2.2).getD ((0, []), [])

def validPair (a b : ℕ) : Prop :=
  34 + (extrasRows instanceRows a b).length ≤ 36 →
    ((Finset.range 28).sum fun v => upper v a b) < 34 + (extrasRows instanceRows a b).length ∨
    fastPaint instanceRows edges 28 (List.range 34 ++ extrasRows instanceRows a b)
      (fun v => upper v a b) (focuses a b) (palettes a b) (plans a b) = true

instance (a b : ℕ) : Decidable (validPair a b) := by unfold validPair; infer_instance


def casesNeedingPaint : List (ℕ × ℕ) := [(14, 30), (30, 14)]

def easyPair (a b : ℕ) : Prop :=
  (a, b) ∉ casesNeedingPaint →
    34 + (extrasRows instanceRows a b).length ≤ 36 →
      ((Finset.range 28).sum fun v => upper v a b) < 34 + (extrasRows instanceRows a b).length

instance (a b : ℕ) : Decidable (easyPair a b) := by unfold easyPair; infer_instance


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA0 : ∀ b : Fin 35, easyPair 0 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA1 : ∀ b : Fin 35, easyPair 1 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA2 : ∀ b : Fin 35, easyPair 2 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA3 : ∀ b : Fin 35, easyPair 3 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA4 : ∀ b : Fin 35, easyPair 4 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA5 : ∀ b : Fin 35, easyPair 5 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA6 : ∀ b : Fin 35, easyPair 6 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA7 : ∀ b : Fin 35, easyPair 7 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA8 : ∀ b : Fin 35, easyPair 8 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA9 : ∀ b : Fin 35, easyPair 9 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA10 : ∀ b : Fin 35, easyPair 10 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA11 : ∀ b : Fin 35, easyPair 11 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA12 : ∀ b : Fin 35, easyPair 12 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA13 : ∀ b : Fin 35, easyPair 13 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA14 : ∀ b : Fin 35, easyPair 14 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA15 : ∀ b : Fin 35, easyPair 15 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA16 : ∀ b : Fin 35, easyPair 16 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA17 : ∀ b : Fin 35, easyPair 17 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA18 : ∀ b : Fin 35, easyPair 18 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA19 : ∀ b : Fin 35, easyPair 19 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA20 : ∀ b : Fin 35, easyPair 20 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA21 : ∀ b : Fin 35, easyPair 21 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA22 : ∀ b : Fin 35, easyPair 22 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA23 : ∀ b : Fin 35, easyPair 23 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA24 : ∀ b : Fin 35, easyPair 24 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA25 : ∀ b : Fin 35, easyPair 25 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA26 : ∀ b : Fin 35, easyPair 26 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA27 : ∀ b : Fin 35, easyPair 27 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA28 : ∀ b : Fin 35, easyPair 28 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA29 : ∀ b : Fin 35, easyPair 29 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA30 : ∀ b : Fin 35, easyPair 30 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA31 : ∀ b : Fin 35, easyPair 31 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA32 : ∀ b : Fin 35, easyPair 32 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA33 : ∀ b : Fin 35, easyPair 33 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem paintA34 : ∀ b : Fin 35, easyPair 34 b.val := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma allEasy (a b : Fin 35) : easyPair a.val b.val := by
  have within := a.isLt
  have indices : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 7 ∨ a.val = 8 ∨ a.val = 9 ∨ a.val = 10 ∨ a.val = 11 ∨ a.val = 12 ∨ a.val = 13 ∨ a.val = 14 ∨ a.val = 15 ∨ a.val = 16 ∨ a.val = 17 ∨ a.val = 18 ∨ a.val = 19 ∨ a.val = 20 ∨ a.val = 21 ∨ a.val = 22 ∨ a.val = 23 ∨ a.val = 24 ∨ a.val = 25 ∨ a.val = 26 ∨ a.val = 27 ∨ a.val = 28 ∨ a.val = 29 ∨ a.val = 30 ∨ a.val = 31 ∨ a.val = 32 ∨ a.val = 33 ∨ a.val = 34 := by omega
  rcases indices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact paintA0 b
  · rw [h]; exact paintA1 b
  · rw [h]; exact paintA2 b
  · rw [h]; exact paintA3 b
  · rw [h]; exact paintA4 b
  · rw [h]; exact paintA5 b
  · rw [h]; exact paintA6 b
  · rw [h]; exact paintA7 b
  · rw [h]; exact paintA8 b
  · rw [h]; exact paintA9 b
  · rw [h]; exact paintA10 b
  · rw [h]; exact paintA11 b
  · rw [h]; exact paintA12 b
  · rw [h]; exact paintA13 b
  · rw [h]; exact paintA14 b
  · rw [h]; exact paintA15 b
  · rw [h]; exact paintA16 b
  · rw [h]; exact paintA17 b
  · rw [h]; exact paintA18 b
  · rw [h]; exact paintA19 b
  · rw [h]; exact paintA20 b
  · rw [h]; exact paintA21 b
  · rw [h]; exact paintA22 b
  · rw [h]; exact paintA23 b
  · rw [h]; exact paintA24 b
  · rw [h]; exact paintA25 b
  · rw [h]; exact paintA26 b
  · rw [h]; exact paintA27 b
  · rw [h]; exact paintA28 b
  · rw [h]; exact paintA29 b
  · rw [h]; exact paintA30 b
  · rw [h]; exact paintA31 b
  · rw [h]; exact paintA32 b
  · rw [h]; exact paintA33 b
  · rw [h]; exact paintA34 b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem checked_14_30 : validPair 14 30 := by
  decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem checked_30_14 : validPair 30 14 := by
  decide +kernel


set_option maxRecDepth 16384 in
lemma allProofs (a b : Fin 35) : validPair a.val b.val := by
  by_cases h : (a.val, b.val) ∈ casesNeedingPaint
  · simp only [casesNeedingPaint, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]; exact checked_14_30
    · rw [ha, hb]; exact checked_30_14
  · intro z
    exact Or.inl (allEasy a b h z)


end PEqualNP.Outside.L_lib_27733_aux

theorem PEqualNP.Outside.L_lib_27733 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 5], [6, 9, 10], [7, 12, 14], [14, 16, 19], [8, 6, 21], [10, 22, 25], [27, 23, 29], [30, 3, 32], [31, 34, 29], [31, 16, 11], [4, 36, 7], [39, 18, 24], [39, 41, 43], [28, 8, 3], [44, 46, 49], [46, 48, 25], [39, 42, 16], [50, 2, 34], [45, 21, 23], [20, 13, 51], [48, 23, 44], [19, 4, 7], [6, 29, 46], [53, 1, 32], [13, 54, 30], [6, 31, 53], [54, 45, 12], [28, 27, 34], [51, 5, 36], [9, 48, 28], [24, 16, 48], [12, 28, 43], [29, 40, 43], [9, 53, 30]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 36) := by
  intro obstruction
  obtain ⟨C, f, ⟨sq, bad, minC, mapping⟩, size⟩ := obstruction PEqualNP.Outside.L_lib_27733_aux.instanceRows rfl
  exact PEqualNP.Outside.L_lib_27733_aux.fastFoldImpossible PEqualNP.Outside.L_lib_27733_aux.shapeOK PEqualNP.Outside.L_lib_27733_aux.axesOK PEqualNP.Outside.L_lib_27733_aux.edgesOK
    (PEqualNP.Outside.L_lib_27733_aux.deletions_sound PEqualNP.Outside.L_lib_27733_aux.deletionOK) sq bad minC mapping size (by decide)
    PEqualNP.Outside.L_lib_27733_aux.upper PEqualNP.Outside.L_lib_27733_aux.focuses PEqualNP.Outside.L_lib_27733_aux.palettes PEqualNP.Outside.L_lib_27733_aux.plans PEqualNP.Outside.L_lib_27733_aux.localBounds PEqualNP.Outside.L_lib_27733_aux.allProofs
