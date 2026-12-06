import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30555


def baseGraph : List (List ℕ) := [[11,12],[13,14],[3,15],[16,17],[18,19],[6,20],[7,8],[8,21],[9,22],[10,23],[0,1],[1,2,12],[1,2],[2,3,14],[2,3],[3,4],[4,5,17],[4,5],[5,6,19],[5,6],[6,7],[8,9],[9,10],[0,10]]

def vertices : List ℕ :=
  (List.range 24).filter
    (fun v => decide ((baseGraph.getD v []).toFinset.card ≤ 2))

def domain (v : ℕ) : List ℕ :=
  (List.range 24).filter
    (fun w => decide (w ≠ v ∧ w ∉ baseGraph.getD v []))

def colour (m v : ℕ) : Bool :=
  m.testBit v

def bad (m v : ℕ) : Bool :=
  (baseGraph.getD v []).all
    (fun w => colour m w != colour m v)

abbrev admissible (m : ℕ) : Prop :=
  colour m 1 ≠ colour m 3 ∧
    ∀ v : Fin 24, bad m v.val = true → v.val ∈ vertices

def cross (m v : ℕ) : List ℕ :=
  (domain v).filter (fun w => colour m w != colour m v)

abbrev Lit := ℕ × ℕ × Bool

abbrev Clause := List Lit

abbrev Step := Clause × List ℕ

abbrev Desc := ℕ × ℕ × ℕ × ℕ

def flip (l : Lit) : Lit :=
  (l.1,l.2.1,!l.2.2)

def truth (a : ℕ → ℕ) (l : Lit) : Prop :=
  if l.2.2 then a l.1 = l.2.1 else a l.1 ≠ l.2.1

def sat (a : ℕ → ℕ) (c : Clause) : Prop :=
  ∃ l ∈ c, truth a l

def allTrue (a : ℕ → ℕ) (A : List Lit) : Prop :=
  ∀ l ∈ A, truth a l

def soundDB (a : ℕ → ℕ) (db : Array Clause) : Prop :=
  ∀ c ∈ db.toList, sat a c

theorem flip_truth (a : ℕ → ℕ) (l : Lit) :
    truth a (flip l) ↔ ¬ truth a l := by
  classical
  rcases l with ⟨v,w,b⟩
  cases b <;> simp [flip,truth]

def residual (A : List Lit) (c : Clause) : Clause :=
  c.filter (fun l => decide (flip l ∉ A))

theorem residual_sound (a : ℕ → ℕ)
    (A : List Lit) (c : Clause)
    (hA : allTrue a A) (hc : sat a c) :
    sat a (residual A c) := by
  obtain ⟨l,hl,ht⟩ := hc
  have hn : flip l ∉ A := by
    intro hm
    exact (flip_truth a l).mp (hA _ hm) ht
  exact ⟨l,by simp [residual,hl,hn],ht⟩

def rupCheck (db : Array Clause) :
    List Lit → List ℕ → Bool
  | _, [] => false
  | A, i :: is =>
      if hi : i < db.size then
        match residual A db[i] with
        | [] => true
        | [l] => rupCheck db (l :: A) is
        | _ => false
      else false

theorem db_get_sound (a : ℕ → ℕ)
    (db : Array Clause) (hdb : soundDB a db)
    (i : ℕ) (hi : i < db.size) :
    sat a db[i] := by
  apply hdb
  have hi' : i < db.toList.length := by
    simpa using hi
  simpa using
    (List.getElem_mem (l := db.toList) (i := i) hi')

theorem rup_aux (a : ℕ → ℕ)
    (db : Array Clause) (hdb : soundDB a db)
    (A : List Lit) (hs : List ℕ)
    (hA : allTrue a A)
    (h : rupCheck db A hs = true) : False := by
  induction hs generalizing A with
  | nil =>
      simp [rupCheck] at h
  | cons i is ih =>
      by_cases hi : i < db.size
      · have hr :=
          residual_sound a A db[i] hA
            (db_get_sound a db hdb i hi)
        cases he : residual A db[i] with
        | nil =>
            simpa [he,sat] using hr
        | cons l ls =>
            cases ls with
            | nil =>
                have hl : truth a l := by
                  simpa [he,sat] using hr
                have hn : rupCheck db (l :: A) is = true := by
                  simpa [rupCheck,hi,he] using h
                apply ih (A := l :: A) ?_ hn
                intro k hk
                rcases List.mem_cons.mp hk with hk | hk
                · subst k
                  exact hl
                · exact hA k hk
            | cons k ks =>
                simp [rupCheck,hi,he] at h
      · simp [rupCheck,hi] at h

theorem rup_sound (a : ℕ → ℕ)
    (db : Array Clause) (hdb : soundDB a db)
    (c : Clause) (hs : List ℕ)
    (h : rupCheck db (c.map flip) hs = true) :
    sat a c := by
  classical
  by_contra hn
  have hA : allTrue a (c.map flip) := by
    intro l hl
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    apply (flip_truth a k).mpr
    intro ht
    exact hn ⟨k,hk,ht⟩
  exact rup_aux a db hdb (c.map flip) hs hA h

theorem push_sound (a : ℕ → ℕ)
    (db : Array Clause) (c : Clause)
    (hdb : soundDB a db) (hc : sat a c) :
    soundDB a (db.push c) := by
  intro d hd
  simp only [Array.toList_push,List.mem_append,List.mem_singleton]
    at hd
  rcases hd with hd | hd
  · exact hdb d hd
  · subst d
    exact hc

def checkSteps : Array Clause → List Step → Bool
  | _, [] => true
  | db, (c,hs) :: ss =>
      rupCheck db (c.map flip) hs &&
        checkSteps (db.push c) ss

def extend : Array Clause → List Step → Array Clause
  | db, [] => db
  | db, (c,_) :: ss => extend (db.push c) ss

theorem checked_sound (a : ℕ → ℕ)
    (db : Array Clause) (ss : List Step)
    (hdb : soundDB a db)
    (h : checkSteps db ss = true) :
    soundDB a (extend db ss) := by
  induction ss generalizing db with
  | nil =>
      exact hdb
  | cons s ss ih =>
      rcases s with ⟨c,hs⟩
      simp only [checkSteps,Bool.and_eq_true] at h
      have hc := rup_sound a db hdb c hs h.1
      exact ih (db := db.push c)
        (push_sound a db c hdb hc) h.2

def domainClause (v : ℕ) : Clause :=
  (domain v).map (fun w => (v,w,true))

def mutexClause (v w z : ℕ) : Clause :=
  [(v,w,false),(v,z,false)]

def patternClause (m : ℕ) : Clause :=
  vertices.flatMap fun v =>
    if bad m v then
      (cross m v).map (fun w => (v,w,true))
    else []

def initClause : Desc → Clause
  | (0,v,_,_) => domainClause v
  | (1,v,w,z) => mutexClause v w z
  | (_,m,_,_) => patternClause m

def descOK : Desc → Bool
  | (0,v,_,_) => decide (v ∈ vertices)
  | (1,_,w,z) => decide (w ≠ z)
  | (_,m,_,_) => decide (admissible m)

theorem dom_sat (a : ℕ → ℕ)
    (v : ℕ) (ha : a v ∈ domain v) :
    sat a (domainClause v) := by
  refine ⟨(v,a v,true),?_,?_⟩
  · exact List.mem_map.mpr ⟨a v,ha,rfl⟩
  · simp [truth]

theorem mutex_sat (a : ℕ → ℕ)
    (v w z : ℕ) (hne : w ≠ z) :
    sat a (mutexClause v w z) := by
  by_cases hw : a v = w
  · refine ⟨(v,z,false),by simp [mutexClause],?_⟩
    simpa [truth,hw] using hne
  · exact ⟨(v,w,false),by simp [mutexClause],
      by simpa [truth] using hw⟩

abbrev DomainHyp (a : ℕ → ℕ) : Prop :=
  ∀ v ∈ vertices, a v ∈ domain v

abbrev PatternHyp (a : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, admissible m →
    ∃ v : Fin 24,
      bad m v.val = true ∧
        colour m (a v.val) ≠ colour m v.val

theorem pattern_sat (a : ℕ → ℕ)
    (hdom : DomainHyp a) (hbad : PatternHyp a)
    (m : ℕ) (hm : admissible m) :
    sat a (patternClause m) := by
  obtain ⟨v,hv,hc⟩ := hbad m hm
  have hvV : v.val ∈ vertices := hm.2 v hv
  have hwD : a v.val ∈ domain v.val := hdom _ hvV
  refine ⟨(v.val,a v.val,true),?_,by simp [truth]⟩
  unfold patternClause
  apply List.mem_flatMap.mpr
  refine ⟨v.val,hvV,?_⟩
  simp only [hv,if_true]
  apply List.mem_map.mpr
  refine ⟨a v.val,?_,rfl⟩
  simp [cross,hwD,hc]

theorem init_sound (a : ℕ → ℕ)
    (hdom : DomainHyp a) (hbad : PatternHyp a)
    (d : Desc) (h : descOK d = true) :
    sat a (initClause d) := by
  rcases d with ⟨t,v,w,z⟩
  cases t with
  | zero =>
      have hv : v ∈ vertices := by
        simpa [descOK] using h
      simpa [initClause] using dom_sat a v (hdom v hv)
  | succ t =>
      cases t with
      | zero =>
          have hwz : w ≠ z := by
            simpa [descOK] using h
          simpa [initClause] using mutex_sat a v w z hwz
      | succ t =>
          have hm : admissible v := by
            simpa [descOK] using h
          simpa [initClause] using pattern_sat a hdom hbad v hm

theorem initial_sound (a : ℕ → ℕ)
    (hdom : DomainHyp a) (hbad : PatternHyp a)
    (ds : List Desc) (hok : ds.all descOK = true) :
    soundDB a (ds.map initClause).toArray := by
  intro c hc
  have hc' : c ∈ ds.map initClause := by
    simpa using hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc'
  exact init_sound a hdom hbad d
    (List.all_eq_true.mp hok d hd)

def answer (M : List (List ℕ)) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i : ℕ,
      p (i + 1) ∈ M.getD (p i) [] ∧
        q (i + 1) ∈ M.getD (q i) []) ∧
    (∀ i j : ℕ, p i ≠ q j)

def walk (s : ℕ → ℕ) (r : ℕ) : ℕ → ℕ
  | 0 => r
  | i + 1 => s (walk s r i)

theorem make_walks (M : List (List ℕ))
    (c : ℕ → Bool) (hne : c 1 ≠ c 3)
    (h : ∀ v : ℕ, v < 24 →
      ∃ w, w ∈ M.getD v [] ∧ w < 24 ∧ c w = c v) :
    answer M := by
  classical
  let s : ℕ → ℕ :=
    fun v => if hv : v < 24 then
      Classical.choose (h v hv)
    else 0
  have hs : ∀ v : ℕ, v < 24 →
      s v ∈ M.getD v [] ∧ s v < 24 ∧ c (s v) = c v := by
    intro v hv
    simpa only [s,dif_pos hv] using Classical.choose_spec (h v hv)
  have hw (r : ℕ) (hr : r < 24) (i : ℕ) :
      walk s r i < 24 ∧ c (walk s r i) = c r := by
    induction i with
    | zero =>
        exact ⟨hr,rfl⟩
    | succ i ih =>
        have hh := hs (walk s r i) ih.1
        exact ⟨hh.2.1,hh.2.2.trans ih.2⟩
  refine ⟨walk s 1,walk s 3,rfl,rfl,?_,?_⟩
  · intro i
    exact ⟨(hs _ (hw 1 (by decide) i).1).1,
      (hs _ (hw 3 (by decide) i).1).1⟩
  · intro i j hij
    apply hne
    exact (hw 1 (by decide) i).2.symm.trans
      ((congrArg c hij).trans (hw 3 (by decide) j).2)

theorem obstruction (M : List (List ℕ))
    (c : ℕ → Bool) (hne : c 1 ≠ c 3)
    (hb : ∀ v : ℕ, v < 24 →
      ∀ w ∈ M.getD v [], w < 24)
    (hn : ¬ answer M) :
    ∃ v : Fin 24, ∀ w ∈ M.getD v.val [], c w ≠ c v.val := by
  classical
  by_contra hnone
  apply hn
  apply make_walks M c hne
  intro v hv
  by_contra hbad
  apply hnone
  refine ⟨⟨v,hv⟩,?_⟩
  intro w hw heq
  exact hbad ⟨w,hw,hb v hv w hw,heq⟩

theorem extra_exists (L B : List ℕ)
    (hL : 3 ≤ L.toFinset.card)
    (hB : B.toFinset.card ≤ 2) :
    ∃ w, w ∈ L ∧ w ∉ B := by
  classical
  by_contra hn
  have hsub : L.toFinset ⊆ B.toFinset := by
    intro w hw
    have hwL : w ∈ L := by simpa using hw
    by_contra hnot
    exact hn ⟨w,hwL,by simpa using hnot⟩
  have hle := Finset.card_le_card hsub
  omega

theorem graph_reduce
    (cert : ∀ a : ℕ → ℕ,
      DomainHyp a → PatternHyp a → False)
    (M : List (List ℕ)) (hlen : M.length = 24)
    (hM : ∀ v : ℕ, v < 24 →
      (∀ w ∈ baseGraph.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) :
    answer M := by
  classical
  by_contra hn
  have hvInfo : ∀ v ∈ vertices,
      v < 24 ∧ (baseGraph.getD v []).toFinset.card ≤ 2 := by
    intro v hv
    simpa [vertices] using hv
  have hextra : ∀ v ∈ vertices,
      ∃ w, w ∈ M.getD v [] ∧ w < 24 ∧
        w ≠ v ∧ w ∉ baseGraph.getD v [] := by
    intro v hv
    have hinfo := hvInfo v hv
    have hh := hM v hinfo.1
    obtain ⟨w,hw,hnot⟩ :=
      extra_exists (M.getD v []) (baseGraph.getD v [])
        hh.2.2 hinfo.2
    exact ⟨w,hw,(hh.2.1 w hw).1,(hh.2.1 w hw).2,hnot⟩
  let a : ℕ → ℕ :=
    fun v => if hv : v ∈ vertices then
      Classical.choose (hextra v hv)
    else 0
  have ha : ∀ v ∈ vertices,
      a v ∈ M.getD v [] ∧ a v < 24 ∧
        a v ≠ v ∧ a v ∉ baseGraph.getD v [] := by
    intro v hv
    simpa only [a,dif_pos hv] using Classical.choose_spec (hextra v hv)
  have hdom : DomainHyp a := by
    intro v hv
    have hh := ha v hv
    unfold domain
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr hh.2.1,?_⟩
    exact decide_eq_true_eq.mpr ⟨hh.2.2.1,hh.2.2.2⟩
  have hbad : PatternHyp a := by
    intro m hm
    have hb : ∀ v : ℕ, v < 24 →
        ∀ w ∈ M.getD v [], w < 24 := by
      intro v hv w hw
      exact ((hM v hv).2.1 w hw).1
    obtain ⟨v,hv⟩ := obstruction M (colour m) hm.1 hb hn
    have hvBad : bad m v.val = true := by
      unfold bad
      apply List.all_eq_true.mpr
      intro w hw
      have hne := hv w ((hM v.val v.isLt).1 w hw)
      simpa using hne
    have hvV : v.val ∈ vertices := hm.2 v hvBad
    exact ⟨v,hvBad,hv _ (ha _ hvV).1⟩
  exact cert a hdom hbad




abbrev PClause := List ℕ

def unpackLit (l : ℕ) : Lit :=
  (l / 64, l / 2 % 32, decide (l % 2 = 0))

def pFlip (l : ℕ) : ℕ :=
  if l % 2 = 0 then l + 1 else l - 1

theorem unpack_flip (l : ℕ) :
    unpackLit (pFlip l) = flip (unpackLit l) := by
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) / 64 = l / 64 := by omega
    have h2 : (l + 1) / 2 = l / 2 := by omega
    have h3 : (l + 1) % 2 ≠ 0 := by omega
    simp [pFlip,unpackLit,flip,h,h1,h2,h3]
  · have h1 : (l - 1) / 64 = l / 64 := by omega
    have h2 : (l - 1) / 2 = l / 2 := by omega
    have h3 : (l - 1) % 2 = 0 := by omega
    simp [pFlip,unpackLit,flip,h,h1,h2,h3]

def pTruth (a : ℕ → ℕ) (l : ℕ) : Prop :=
  truth a (unpackLit l)

def pSat (a : ℕ → ℕ) (c : PClause) : Prop :=
  ∃ l ∈ c, pTruth a l

theorem pSat_iff (a : ℕ → ℕ) (c : PClause) :
    pSat a c ↔ sat a (c.map unpackLit) := by
  constructor
  · rintro ⟨l,hl,ht⟩
    exact ⟨unpackLit l,List.mem_map.mpr ⟨l,hl,rfl⟩,ht⟩
  · rintro ⟨l,hl,ht⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    exact ⟨k,hk,ht⟩

theorem pFlip_truth (a : ℕ → ℕ) (l : ℕ) :
    pTruth a (pFlip l) ↔ ¬ pTruth a l := by
  unfold pTruth
  rw [unpack_flip]
  exact flip_truth a (unpackLit l)

def pAllTrue (a : ℕ → ℕ) (A : List ℕ) : Prop :=
  ∀ l ∈ A, pTruth a l

def pResidual (A : List ℕ) (c : PClause) : PClause :=
  c.filter (fun l => decide (pFlip l ∉ A))

theorem pResidual_sound (a : ℕ → ℕ)
    (A : List ℕ) (c : PClause)
    (hA : pAllTrue a A) (hc : pSat a c) :
    pSat a (pResidual A c) := by
  obtain ⟨l,hl,ht⟩ := hc
  have hn : pFlip l ∉ A := by
    intro hm
    exact (pFlip_truth a l).mp (hA _ hm) ht
  refine ⟨l,?_,ht⟩
  exact List.mem_filter.mpr ⟨hl,decide_eq_true_eq.mpr hn⟩

def pSatList (a : ℕ → ℕ) : List PClause → Prop
  | [] => True
  | c :: cs => pSat a c ∧ pSatList a cs

def pCheck (A : List ℕ) : List PClause → Bool
  | [] => false
  | c :: cs =>
      match pResidual A c with
      | [] => true
      | [l] => pCheck (l :: A) cs
      | _ => false

theorem pCheck_aux (a : ℕ → ℕ)
    (cs : List PClause) (A : List ℕ)
    (hcs : pSatList a cs)
    (hA : pAllTrue a A)
    (h : pCheck A cs = true) : False := by
  induction cs generalizing A with
  | nil =>
      simp [pCheck] at h
  | cons c cs ih =>
      change pSat a c ∧ pSatList a cs at hcs
      have hr := pResidual_sound a A c hA hcs.1
      cases he : pResidual A c with
      | nil =>
          simpa [he,pSat] using hr
      | cons l ls =>
          cases ls with
          | nil =>
              have hl : pTruth a l := by
                simpa [he,pSat] using hr
              have hn : pCheck (l :: A) cs = true := by
                simpa [pCheck,he] using h
              apply ih (A := l :: A) hcs.2 ?_ hn
              intro k hk
              rcases List.mem_cons.mp hk with hk | hk
              · subst k
                exact hl
              · exact hA k hk
          | cons k ks =>
              simp [pCheck,he] at h

theorem pRup_sound (a : ℕ → ℕ)
    (c : PClause) (cs : List PClause)
    (hcs : pSatList a cs)
    (h : pCheck (c.map pFlip) cs = true) :
    pSat a c := by
  classical
  by_contra hn
  have hA : pAllTrue a (c.map pFlip) := by
    intro l hl
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    apply (pFlip_truth a k).mpr
    intro ht
    exact hn ⟨k,hk,ht⟩
  exact pCheck_aux a cs (c.map pFlip) hcs hA h

abbrev CompletionHyp (a : ℕ → ℕ) : Prop :=
  DomainHyp a ∧ PatternHyp a

theorem pInitial_sound (a : ℕ → ℕ)
    (h : CompletionHyp a)
    (d : Desc) (c : PClause)
    (he : c.map unpackLit = initClause d)
    (hok : descOK d = true) :
    pSat a c := by
  apply (pSat_iff a c).mpr
  rw [he]
  exact init_sound a h.1 h.2 d hok

abbrev PCert (a : ℕ → ℕ) :=
  {c : PClause // pSat a c}

theorem certifiedList_sound (a : ℕ → ℕ)
    (cs : List (PCert a)) :
    pSatList a (cs.map Subtype.val) := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
      exact ⟨c.property,ih⟩

theorem pRup_cert (a : ℕ → ℕ)
    (c : PClause)
    (cs : List (PCert a))
    (h : pCheck (c.map pFlip) (cs.map Subtype.val) = true) :
    pSat a c :=
  pRup_sound a c _ (certifiedList_sound a cs) h


def p0 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[129,137],pInitial_sound a h (1,2,0,4) _ (by decide) (by decide)⟩

def p1 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[129,139],pInitial_sound a h (1,2,0,5) _ (by decide) (by decide)⟩

def p2 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[129,141],pInitial_sound a h (1,2,0,6) _ (by decide) (by decide)⟩

def p3 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[129,143],pInitial_sound a h (1,2,0,7) _ (by decide) (by decide)⟩

def p4 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[129,145],pInitial_sound a h (1,2,0,8) _ (by decide) (by decide)⟩

def p5 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[129,147],pInitial_sound a h (1,2,0,9) _ (by decide) (by decide)⟩

def p6 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[129,149],pInitial_sound a h (1,2,0,10) _ (by decide) (by decide)⟩

def p7 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[129,157],pInitial_sound a h (1,2,0,14) _ (by decide) (by decide)⟩

def p8 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[129,161],pInitial_sound a h (1,2,0,16) _ (by decide) (by decide)⟩

def p9 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[129,163],pInitial_sound a h (1,2,0,17) _ (by decide) (by decide)⟩

def p10 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[129,165],pInitial_sound a h (1,2,0,18) _ (by decide) (by decide)⟩

def p11 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[129,167],pInitial_sound a h (1,2,0,19) _ (by decide) (by decide)⟩

def p12 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[129,169],pInitial_sound a h (1,2,0,20) _ (by decide) (by decide)⟩

def p13 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[129,171],pInitial_sound a h (1,2,0,21) _ (by decide) (by decide)⟩

def p14 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[129,173],pInitial_sound a h (1,2,0,22) _ (by decide) (by decide)⟩

def p15 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[129,175],pInitial_sound a h (1,2,0,23) _ (by decide) (by decide)⟩

def p16 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[137,139],pInitial_sound a h (1,2,4,5) _ (by decide) (by decide)⟩

def p17 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[137,143],pInitial_sound a h (1,2,4,7) _ (by decide) (by decide)⟩

def p18 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[137,147],pInitial_sound a h (1,2,4,9) _ (by decide) (by decide)⟩

def p19 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[137,149],pInitial_sound a h (1,2,4,10) _ (by decide) (by decide)⟩

def p20 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[137,153],pInitial_sound a h (1,2,4,12) _ (by decide) (by decide)⟩

def p21 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[137,163],pInitial_sound a h (1,2,4,17) _ (by decide) (by decide)⟩

def p22 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[137,167],pInitial_sound a h (1,2,4,19) _ (by decide) (by decide)⟩

def p23 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[137,169],pInitial_sound a h (1,2,4,20) _ (by decide) (by decide)⟩

def p24 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[137,171],pInitial_sound a h (1,2,4,21) _ (by decide) (by decide)⟩

def p25 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[137,175],pInitial_sound a h (1,2,4,23) _ (by decide) (by decide)⟩

def p26 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[139,141],pInitial_sound a h (1,2,5,6) _ (by decide) (by decide)⟩

def p27 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[139,145],pInitial_sound a h (1,2,5,8) _ (by decide) (by decide)⟩

def p28 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[139,149],pInitial_sound a h (1,2,5,10) _ (by decide) (by decide)⟩

def p29 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[139,153],pInitial_sound a h (1,2,5,12) _ (by decide) (by decide)⟩

def p30 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[139,157],pInitial_sound a h (1,2,5,14) _ (by decide) (by decide)⟩

def p31 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[139,161],pInitial_sound a h (1,2,5,16) _ (by decide) (by decide)⟩

def p32 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[139,165],pInitial_sound a h (1,2,5,18) _ (by decide) (by decide)⟩

def p33 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[139,167],pInitial_sound a h (1,2,5,19) _ (by decide) (by decide)⟩

def p34 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[139,173],pInitial_sound a h (1,2,5,22) _ (by decide) (by decide)⟩

def p35 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[141,143],pInitial_sound a h (1,2,6,7) _ (by decide) (by decide)⟩

def p36 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[141,147],pInitial_sound a h (1,2,6,9) _ (by decide) (by decide)⟩

def p37 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[141,149],pInitial_sound a h (1,2,6,10) _ (by decide) (by decide)⟩

def p38 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[141,153],pInitial_sound a h (1,2,6,12) _ (by decide) (by decide)⟩

def p39 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[141,163],pInitial_sound a h (1,2,6,17) _ (by decide) (by decide)⟩

def p40 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[141,167],pInitial_sound a h (1,2,6,19) _ (by decide) (by decide)⟩

def p41 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[141,169],pInitial_sound a h (1,2,6,20) _ (by decide) (by decide)⟩

def p42 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[141,171],pInitial_sound a h (1,2,6,21) _ (by decide) (by decide)⟩

def p43 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[141,175],pInitial_sound a h (1,2,6,23) _ (by decide) (by decide)⟩

def p44 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[143,145],pInitial_sound a h (1,2,7,8) _ (by decide) (by decide)⟩

def p45 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[143,149],pInitial_sound a h (1,2,7,10) _ (by decide) (by decide)⟩

def p46 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[143,153],pInitial_sound a h (1,2,7,12) _ (by decide) (by decide)⟩

def p47 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[143,157],pInitial_sound a h (1,2,7,14) _ (by decide) (by decide)⟩

def p48 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[143,161],pInitial_sound a h (1,2,7,16) _ (by decide) (by decide)⟩

def p49 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[143,165],pInitial_sound a h (1,2,7,18) _ (by decide) (by decide)⟩

def p50 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[143,167],pInitial_sound a h (1,2,7,19) _ (by decide) (by decide)⟩

def p51 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[143,173],pInitial_sound a h (1,2,7,22) _ (by decide) (by decide)⟩

def p52 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[145,147],pInitial_sound a h (1,2,8,9) _ (by decide) (by decide)⟩

def p53 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[145,149],pInitial_sound a h (1,2,8,10) _ (by decide) (by decide)⟩

def p54 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[145,153],pInitial_sound a h (1,2,8,12) _ (by decide) (by decide)⟩

def p55 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[145,163],pInitial_sound a h (1,2,8,17) _ (by decide) (by decide)⟩

def p56 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[145,169],pInitial_sound a h (1,2,8,20) _ (by decide) (by decide)⟩

def p57 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[145,171],pInitial_sound a h (1,2,8,21) _ (by decide) (by decide)⟩

def p58 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[145,175],pInitial_sound a h (1,2,8,23) _ (by decide) (by decide)⟩

def p59 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[147,149],pInitial_sound a h (1,2,9,10) _ (by decide) (by decide)⟩

def p60 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[147,153],pInitial_sound a h (1,2,9,12) _ (by decide) (by decide)⟩

def p61 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[147,157],pInitial_sound a h (1,2,9,14) _ (by decide) (by decide)⟩

def p62 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[147,161],pInitial_sound a h (1,2,9,16) _ (by decide) (by decide)⟩

def p63 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[147,165],pInitial_sound a h (1,2,9,18) _ (by decide) (by decide)⟩

def p64 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[147,167],pInitial_sound a h (1,2,9,19) _ (by decide) (by decide)⟩

def p65 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[147,173],pInitial_sound a h (1,2,9,22) _ (by decide) (by decide)⟩

def p66 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[149,153],pInitial_sound a h (1,2,10,12) _ (by decide) (by decide)⟩

def p67 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[149,157],pInitial_sound a h (1,2,10,14) _ (by decide) (by decide)⟩

def p68 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[149,161],pInitial_sound a h (1,2,10,16) _ (by decide) (by decide)⟩

def p69 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[149,163],pInitial_sound a h (1,2,10,17) _ (by decide) (by decide)⟩

def p70 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[149,167],pInitial_sound a h (1,2,10,19) _ (by decide) (by decide)⟩

def p71 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[149,169],pInitial_sound a h (1,2,10,20) _ (by decide) (by decide)⟩

def p72 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[149,171],pInitial_sound a h (1,2,10,21) _ (by decide) (by decide)⟩

def p73 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[149,173],pInitial_sound a h (1,2,10,22) _ (by decide) (by decide)⟩

def p74 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[149,175],pInitial_sound a h (1,2,10,23) _ (by decide) (by decide)⟩

def p75 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[153,157],pInitial_sound a h (1,2,12,14) _ (by decide) (by decide)⟩

def p76 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[153,161],pInitial_sound a h (1,2,12,16) _ (by decide) (by decide)⟩

def p77 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[153,163],pInitial_sound a h (1,2,12,17) _ (by decide) (by decide)⟩

def p78 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[153,165],pInitial_sound a h (1,2,12,18) _ (by decide) (by decide)⟩

def p79 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[153,167],pInitial_sound a h (1,2,12,19) _ (by decide) (by decide)⟩

def p80 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[153,169],pInitial_sound a h (1,2,12,20) _ (by decide) (by decide)⟩

def p81 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[153,171],pInitial_sound a h (1,2,12,21) _ (by decide) (by decide)⟩

def p82 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[153,173],pInitial_sound a h (1,2,12,22) _ (by decide) (by decide)⟩

def p83 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[153,175],pInitial_sound a h (1,2,12,23) _ (by decide) (by decide)⟩

def p84 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[157,163],pInitial_sound a h (1,2,14,17) _ (by decide) (by decide)⟩

def p85 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[157,167],pInitial_sound a h (1,2,14,19) _ (by decide) (by decide)⟩

def p86 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[157,169],pInitial_sound a h (1,2,14,20) _ (by decide) (by decide)⟩

def p87 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[157,171],pInitial_sound a h (1,2,14,21) _ (by decide) (by decide)⟩

def p88 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[157,175],pInitial_sound a h (1,2,14,23) _ (by decide) (by decide)⟩

def p89 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[161,163],pInitial_sound a h (1,2,16,17) _ (by decide) (by decide)⟩

def p90 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[161,169],pInitial_sound a h (1,2,16,20) _ (by decide) (by decide)⟩

def p91 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[161,171],pInitial_sound a h (1,2,16,21) _ (by decide) (by decide)⟩

def p92 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[161,175],pInitial_sound a h (1,2,16,23) _ (by decide) (by decide)⟩

def p93 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[163,165],pInitial_sound a h (1,2,17,18) _ (by decide) (by decide)⟩

def p94 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[163,167],pInitial_sound a h (1,2,17,19) _ (by decide) (by decide)⟩

def p95 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[163,173],pInitial_sound a h (1,2,17,22) _ (by decide) (by decide)⟩

def p96 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[165,169],pInitial_sound a h (1,2,18,20) _ (by decide) (by decide)⟩

def p97 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[165,171],pInitial_sound a h (1,2,18,21) _ (by decide) (by decide)⟩

def p98 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[165,173],pInitial_sound a h (1,2,18,22) _ (by decide) (by decide)⟩

def p99 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[165,175],pInitial_sound a h (1,2,18,23) _ (by decide) (by decide)⟩

def p100 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[167,169],pInitial_sound a h (1,2,19,20) _ (by decide) (by decide)⟩

def p101 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[167,171],pInitial_sound a h (1,2,19,21) _ (by decide) (by decide)⟩

def p102 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[167,175],pInitial_sound a h (1,2,19,23) _ (by decide) (by decide)⟩

def p103 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[169,173],pInitial_sound a h (1,2,20,22) _ (by decide) (by decide)⟩

def p104 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[171,173],pInitial_sound a h (1,2,21,22) _ (by decide) (by decide)⟩

def p105 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[173,175],pInitial_sound a h (1,2,22,23) _ (by decide) (by decide)⟩

def p106 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[385,387],pInitial_sound a h (1,6,0,1) _ (by decide) (by decide)⟩

def p107 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[385,391],pInitial_sound a h (1,6,0,3) _ (by decide) (by decide)⟩

def p108 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[385,395],pInitial_sound a h (1,6,0,5) _ (by decide) (by decide)⟩

def p109 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[385,403],pInitial_sound a h (1,6,0,9) _ (by decide) (by decide)⟩

def p110 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[385,405],pInitial_sound a h (1,6,0,10) _ (by decide) (by decide)⟩

def p111 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[385,413],pInitial_sound a h (1,6,0,14) _ (by decide) (by decide)⟩

def p112 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[385,417],pInitial_sound a h (1,6,0,16) _ (by decide) (by decide)⟩

def p113 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[385,425],pInitial_sound a h (1,6,0,20) _ (by decide) (by decide)⟩

def p114 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[385,427],pInitial_sound a h (1,6,0,21) _ (by decide) (by decide)⟩

def p115 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[385,429],pInitial_sound a h (1,6,0,22) _ (by decide) (by decide)⟩

def p116 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[385,431],pInitial_sound a h (1,6,0,23) _ (by decide) (by decide)⟩

def p117 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[387,391],pInitial_sound a h (1,6,1,3) _ (by decide) (by decide)⟩

def p118 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[387,395],pInitial_sound a h (1,6,1,5) _ (by decide) (by decide)⟩

def p119 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[387,409],pInitial_sound a h (1,6,1,12) _ (by decide) (by decide)⟩

def p120 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[387,411],pInitial_sound a h (1,6,1,13) _ (by decide) (by decide)⟩

def p121 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[387,417],pInitial_sound a h (1,6,1,16) _ (by decide) (by decide)⟩

def p122 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[387,419],pInitial_sound a h (1,6,1,17) _ (by decide) (by decide)⟩

def p123 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[387,425],pInitial_sound a h (1,6,1,20) _ (by decide) (by decide)⟩

def p124 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[387,427],pInitial_sound a h (1,6,1,21) _ (by decide) (by decide)⟩

def p125 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[387,429],pInitial_sound a h (1,6,1,22) _ (by decide) (by decide)⟩

def p126 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[387,431],pInitial_sound a h (1,6,1,23) _ (by decide) (by decide)⟩

def p127 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[389,395],pInitial_sound a h (1,6,2,5) _ (by decide) (by decide)⟩

def p128 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[389,425],pInitial_sound a h (1,6,2,20) _ (by decide) (by decide)⟩

def p129 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[389,427],pInitial_sound a h (1,6,2,21) _ (by decide) (by decide)⟩

def p130 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[391,403],pInitial_sound a h (1,6,3,9) _ (by decide) (by decide)⟩

def p131 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[391,405],pInitial_sound a h (1,6,3,10) _ (by decide) (by decide)⟩

def p132 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[391,407],pInitial_sound a h (1,6,3,11) _ (by decide) (by decide)⟩

def p133 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[391,413],pInitial_sound a h (1,6,3,14) _ (by decide) (by decide)⟩

def p134 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[391,427],pInitial_sound a h (1,6,3,21) _ (by decide) (by decide)⟩

def p135 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[391,429],pInitial_sound a h (1,6,3,22) _ (by decide) (by decide)⟩

def p136 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[391,431],pInitial_sound a h (1,6,3,23) _ (by decide) (by decide)⟩

def p137 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[393,395],pInitial_sound a h (1,6,4,5) _ (by decide) (by decide)⟩

def p138 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[393,425],pInitial_sound a h (1,6,4,20) _ (by decide) (by decide)⟩

def p139 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[395,403],pInitial_sound a h (1,6,5,9) _ (by decide) (by decide)⟩

def p140 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[395,405],pInitial_sound a h (1,6,5,10) _ (by decide) (by decide)⟩

def p141 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[395,407],pInitial_sound a h (1,6,5,11) _ (by decide) (by decide)⟩

def p142 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[395,409],pInitial_sound a h (1,6,5,12) _ (by decide) (by decide)⟩

def p143 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[395,411],pInitial_sound a h (1,6,5,13) _ (by decide) (by decide)⟩

def p144 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[395,413],pInitial_sound a h (1,6,5,14) _ (by decide) (by decide)⟩

def p145 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[395,415],pInitial_sound a h (1,6,5,15) _ (by decide) (by decide)⟩

def p146 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[395,417],pInitial_sound a h (1,6,5,16) _ (by decide) (by decide)⟩

def p147 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[395,421],pInitial_sound a h (1,6,5,18) _ (by decide) (by decide)⟩

def p148 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[395,423],pInitial_sound a h (1,6,5,19) _ (by decide) (by decide)⟩

def p149 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[395,427],pInitial_sound a h (1,6,5,21) _ (by decide) (by decide)⟩

def p150 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[395,429],pInitial_sound a h (1,6,5,22) _ (by decide) (by decide)⟩

def p151 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[395,431],pInitial_sound a h (1,6,5,23) _ (by decide) (by decide)⟩

def p152 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[403,405],pInitial_sound a h (1,6,9,10) _ (by decide) (by decide)⟩

def p153 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[403,409],pInitial_sound a h (1,6,9,12) _ (by decide) (by decide)⟩

def p154 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[403,411],pInitial_sound a h (1,6,9,13) _ (by decide) (by decide)⟩

def p155 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[403,413],pInitial_sound a h (1,6,9,14) _ (by decide) (by decide)⟩

def p156 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[403,417],pInitial_sound a h (1,6,9,16) _ (by decide) (by decide)⟩

def p157 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[403,419],pInitial_sound a h (1,6,9,17) _ (by decide) (by decide)⟩

def p158 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[403,425],pInitial_sound a h (1,6,9,20) _ (by decide) (by decide)⟩

def p159 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[403,427],pInitial_sound a h (1,6,9,21) _ (by decide) (by decide)⟩

def p160 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[403,429],pInitial_sound a h (1,6,9,22) _ (by decide) (by decide)⟩

def p161 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[405,409],pInitial_sound a h (1,6,10,12) _ (by decide) (by decide)⟩

def p162 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[405,411],pInitial_sound a h (1,6,10,13) _ (by decide) (by decide)⟩

def p163 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[405,417],pInitial_sound a h (1,6,10,16) _ (by decide) (by decide)⟩

def p164 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[405,425],pInitial_sound a h (1,6,10,20) _ (by decide) (by decide)⟩

def p165 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[405,427],pInitial_sound a h (1,6,10,21) _ (by decide) (by decide)⟩

def p166 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[405,429],pInitial_sound a h (1,6,10,22) _ (by decide) (by decide)⟩

def p167 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[405,431],pInitial_sound a h (1,6,10,23) _ (by decide) (by decide)⟩

def p168 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[407,417],pInitial_sound a h (1,6,11,16) _ (by decide) (by decide)⟩

def p169 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[407,425],pInitial_sound a h (1,6,11,20) _ (by decide) (by decide)⟩

def p170 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[407,429],pInitial_sound a h (1,6,11,22) _ (by decide) (by decide)⟩

def p171 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[409,413],pInitial_sound a h (1,6,12,14) _ (by decide) (by decide)⟩

def p172 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[409,425],pInitial_sound a h (1,6,12,20) _ (by decide) (by decide)⟩

def p173 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[409,427],pInitial_sound a h (1,6,12,21) _ (by decide) (by decide)⟩

def p174 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[409,429],pInitial_sound a h (1,6,12,22) _ (by decide) (by decide)⟩

def p175 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[409,431],pInitial_sound a h (1,6,12,23) _ (by decide) (by decide)⟩

def p176 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[411,413],pInitial_sound a h (1,6,13,14) _ (by decide) (by decide)⟩

def p177 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[411,425],pInitial_sound a h (1,6,13,20) _ (by decide) (by decide)⟩

def p178 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[411,427],pInitial_sound a h (1,6,13,21) _ (by decide) (by decide)⟩

def p179 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[411,429],pInitial_sound a h (1,6,13,22) _ (by decide) (by decide)⟩

def p180 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[411,431],pInitial_sound a h (1,6,13,23) _ (by decide) (by decide)⟩

def p181 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[413,417],pInitial_sound a h (1,6,14,16) _ (by decide) (by decide)⟩

def p182 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[413,419],pInitial_sound a h (1,6,14,17) _ (by decide) (by decide)⟩

def p183 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[413,425],pInitial_sound a h (1,6,14,20) _ (by decide) (by decide)⟩

def p184 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[413,427],pInitial_sound a h (1,6,14,21) _ (by decide) (by decide)⟩

def p185 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[413,429],pInitial_sound a h (1,6,14,22) _ (by decide) (by decide)⟩

def p186 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[413,431],pInitial_sound a h (1,6,14,23) _ (by decide) (by decide)⟩

def p187 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[415,425],pInitial_sound a h (1,6,15,20) _ (by decide) (by decide)⟩

def p188 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[417,425],pInitial_sound a h (1,6,16,20) _ (by decide) (by decide)⟩

def p189 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[417,427],pInitial_sound a h (1,6,16,21) _ (by decide) (by decide)⟩

def p190 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[417,429],pInitial_sound a h (1,6,16,22) _ (by decide) (by decide)⟩

def p191 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[417,431],pInitial_sound a h (1,6,16,23) _ (by decide) (by decide)⟩

def p192 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[419,427],pInitial_sound a h (1,6,17,21) _ (by decide) (by decide)⟩

def p193 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[419,431],pInitial_sound a h (1,6,17,23) _ (by decide) (by decide)⟩

def p194 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[421,425],pInitial_sound a h (1,6,18,20) _ (by decide) (by decide)⟩

def p195 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[421,427],pInitial_sound a h (1,6,18,21) _ (by decide) (by decide)⟩

def p196 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[423,425],pInitial_sound a h (1,6,19,20) _ (by decide) (by decide)⟩

def p197 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[423,429],pInitial_sound a h (1,6,19,22) _ (by decide) (by decide)⟩

def p198 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[425,427],pInitial_sound a h (1,6,20,21) _ (by decide) (by decide)⟩

def p199 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[425,429],pInitial_sound a h (1,6,20,22) _ (by decide) (by decide)⟩

def p200 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[425,431],pInitial_sound a h (1,6,20,23) _ (by decide) (by decide)⟩

def p201 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[427,429],pInitial_sound a h (1,6,21,22) _ (by decide) (by decide)⟩

def p202 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[427,431],pInitial_sound a h (1,6,21,23) _ (by decide) (by decide)⟩

def p203 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[429,431],pInitial_sound a h (1,6,22,23) _ (by decide) (by decide)⟩

def p204 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[449,451],pInitial_sound a h (1,7,0,1) _ (by decide) (by decide)⟩

def p205 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[449,459],pInitial_sound a h (1,7,0,5) _ (by decide) (by decide)⟩

def p206 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[449,469],pInitial_sound a h (1,7,0,10) _ (by decide) (by decide)⟩

def p207 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[449,473],pInitial_sound a h (1,7,0,12) _ (by decide) (by decide)⟩

def p208 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[449,477],pInitial_sound a h (1,7,0,14) _ (by decide) (by decide)⟩

def p209 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[449,483],pInitial_sound a h (1,7,0,17) _ (by decide) (by decide)⟩

def p210 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[449,485],pInitial_sound a h (1,7,0,18) _ (by decide) (by decide)⟩

def p211 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[449,489],pInitial_sound a h (1,7,0,20) _ (by decide) (by decide)⟩

def p212 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[449,493],pInitial_sound a h (1,7,0,22) _ (by decide) (by decide)⟩

def p213 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[451,453],pInitial_sound a h (1,7,1,2) _ (by decide) (by decide)⟩

def p214 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[451,455],pInitial_sound a h (1,7,1,3) _ (by decide) (by decide)⟩

def p215 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[451,457],pInitial_sound a h (1,7,1,4) _ (by decide) (by decide)⟩

def p216 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[451,461],pInitial_sound a h (1,7,1,6) _ (by decide) (by decide)⟩

def p217 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[451,467],pInitial_sound a h (1,7,1,9) _ (by decide) (by decide)⟩

def p218 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[451,471],pInitial_sound a h (1,7,1,11) _ (by decide) (by decide)⟩

def p219 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[451,475],pInitial_sound a h (1,7,1,13) _ (by decide) (by decide)⟩

def p220 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[451,479],pInitial_sound a h (1,7,1,15) _ (by decide) (by decide)⟩

def p221 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[451,481],pInitial_sound a h (1,7,1,16) _ (by decide) (by decide)⟩

def p222 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[451,483],pInitial_sound a h (1,7,1,17) _ (by decide) (by decide)⟩

def p223 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[451,485],pInitial_sound a h (1,7,1,18) _ (by decide) (by decide)⟩

def p224 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[451,487],pInitial_sound a h (1,7,1,19) _ (by decide) (by decide)⟩

def p225 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[451,495],pInitial_sound a h (1,7,1,23) _ (by decide) (by decide)⟩

def p226 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[453,459],pInitial_sound a h (1,7,2,5) _ (by decide) (by decide)⟩

def p227 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[453,469],pInitial_sound a h (1,7,2,10) _ (by decide) (by decide)⟩

def p228 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[453,473],pInitial_sound a h (1,7,2,12) _ (by decide) (by decide)⟩

def p229 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[453,475],pInitial_sound a h (1,7,2,13) _ (by decide) (by decide)⟩

def p230 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[453,477],pInitial_sound a h (1,7,2,14) _ (by decide) (by decide)⟩

def p231 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[453,487],pInitial_sound a h (1,7,2,19) _ (by decide) (by decide)⟩

def p232 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[453,489],pInitial_sound a h (1,7,2,20) _ (by decide) (by decide)⟩

def p233 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[453,493],pInitial_sound a h (1,7,2,22) _ (by decide) (by decide)⟩

def p234 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[455,459],pInitial_sound a h (1,7,3,5) _ (by decide) (by decide)⟩

def p235 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[455,469],pInitial_sound a h (1,7,3,10) _ (by decide) (by decide)⟩

def p236 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[455,473],pInitial_sound a h (1,7,3,12) _ (by decide) (by decide)⟩

def p237 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[455,477],pInitial_sound a h (1,7,3,14) _ (by decide) (by decide)⟩

def p238 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[455,489],pInitial_sound a h (1,7,3,20) _ (by decide) (by decide)⟩

def p239 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[455,493],pInitial_sound a h (1,7,3,22) _ (by decide) (by decide)⟩

def p240 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[457,459],pInitial_sound a h (1,7,4,5) _ (by decide) (by decide)⟩

def p241 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[457,469],pInitial_sound a h (1,7,4,10) _ (by decide) (by decide)⟩

def p242 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[457,473],pInitial_sound a h (1,7,4,12) _ (by decide) (by decide)⟩

def p243 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[457,475],pInitial_sound a h (1,7,4,13) _ (by decide) (by decide)⟩

def p244 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[457,477],pInitial_sound a h (1,7,4,14) _ (by decide) (by decide)⟩

def p245 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[457,487],pInitial_sound a h (1,7,4,19) _ (by decide) (by decide)⟩

def p246 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[457,489],pInitial_sound a h (1,7,4,20) _ (by decide) (by decide)⟩

def p247 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[457,493],pInitial_sound a h (1,7,4,22) _ (by decide) (by decide)⟩

def p248 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[459,461],pInitial_sound a h (1,7,5,6) _ (by decide) (by decide)⟩

def p249 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[459,467],pInitial_sound a h (1,7,5,9) _ (by decide) (by decide)⟩

def p250 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[459,471],pInitial_sound a h (1,7,5,11) _ (by decide) (by decide)⟩

def p251 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[459,475],pInitial_sound a h (1,7,5,13) _ (by decide) (by decide)⟩

def p252 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[459,479],pInitial_sound a h (1,7,5,15) _ (by decide) (by decide)⟩

def p253 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[459,481],pInitial_sound a h (1,7,5,16) _ (by decide) (by decide)⟩

def p254 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[459,483],pInitial_sound a h (1,7,5,17) _ (by decide) (by decide)⟩

def p255 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[459,485],pInitial_sound a h (1,7,5,18) _ (by decide) (by decide)⟩

def p256 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[459,487],pInitial_sound a h (1,7,5,19) _ (by decide) (by decide)⟩

def p257 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[459,495],pInitial_sound a h (1,7,5,23) _ (by decide) (by decide)⟩

def p258 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[461,469],pInitial_sound a h (1,7,6,10) _ (by decide) (by decide)⟩

def p259 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[461,473],pInitial_sound a h (1,7,6,12) _ (by decide) (by decide)⟩

def p260 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[461,477],pInitial_sound a h (1,7,6,14) _ (by decide) (by decide)⟩

def p261 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[461,489],pInitial_sound a h (1,7,6,20) _ (by decide) (by decide)⟩

def p262 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[461,493],pInitial_sound a h (1,7,6,22) _ (by decide) (by decide)⟩

def p263 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[467,469],pInitial_sound a h (1,7,9,10) _ (by decide) (by decide)⟩

def p264 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[467,473],pInitial_sound a h (1,7,9,12) _ (by decide) (by decide)⟩

def p265 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[467,477],pInitial_sound a h (1,7,9,14) _ (by decide) (by decide)⟩

def p266 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[467,489],pInitial_sound a h (1,7,9,20) _ (by decide) (by decide)⟩

def p267 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[467,493],pInitial_sound a h (1,7,9,22) _ (by decide) (by decide)⟩

def p268 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[469,471],pInitial_sound a h (1,7,10,11) _ (by decide) (by decide)⟩

def p269 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[469,475],pInitial_sound a h (1,7,10,13) _ (by decide) (by decide)⟩

def p270 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[469,479],pInitial_sound a h (1,7,10,15) _ (by decide) (by decide)⟩

def p271 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[469,481],pInitial_sound a h (1,7,10,16) _ (by decide) (by decide)⟩

def p272 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[469,483],pInitial_sound a h (1,7,10,17) _ (by decide) (by decide)⟩

def p273 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[469,485],pInitial_sound a h (1,7,10,18) _ (by decide) (by decide)⟩

def p274 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[469,487],pInitial_sound a h (1,7,10,19) _ (by decide) (by decide)⟩

def p275 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[469,495],pInitial_sound a h (1,7,10,23) _ (by decide) (by decide)⟩

def p276 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[471,473],pInitial_sound a h (1,7,11,12) _ (by decide) (by decide)⟩

def p277 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[471,477],pInitial_sound a h (1,7,11,14) _ (by decide) (by decide)⟩

def p278 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[471,489],pInitial_sound a h (1,7,11,20) _ (by decide) (by decide)⟩

def p279 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[471,493],pInitial_sound a h (1,7,11,22) _ (by decide) (by decide)⟩

def p280 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[473,475],pInitial_sound a h (1,7,12,13) _ (by decide) (by decide)⟩

def p281 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[473,479],pInitial_sound a h (1,7,12,15) _ (by decide) (by decide)⟩

def p282 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[473,481],pInitial_sound a h (1,7,12,16) _ (by decide) (by decide)⟩

def p283 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[473,483],pInitial_sound a h (1,7,12,17) _ (by decide) (by decide)⟩

def p284 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[473,485],pInitial_sound a h (1,7,12,18) _ (by decide) (by decide)⟩

def p285 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[473,487],pInitial_sound a h (1,7,12,19) _ (by decide) (by decide)⟩

def p286 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[473,495],pInitial_sound a h (1,7,12,23) _ (by decide) (by decide)⟩

def p287 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[475,477],pInitial_sound a h (1,7,13,14) _ (by decide) (by decide)⟩

def p288 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[475,479],pInitial_sound a h (1,7,13,15) _ (by decide) (by decide)⟩

def p289 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[475,483],pInitial_sound a h (1,7,13,17) _ (by decide) (by decide)⟩

def p290 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[475,485],pInitial_sound a h (1,7,13,18) _ (by decide) (by decide)⟩

def p291 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[475,489],pInitial_sound a h (1,7,13,20) _ (by decide) (by decide)⟩

def p292 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[475,493],pInitial_sound a h (1,7,13,22) _ (by decide) (by decide)⟩

def p293 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[475,495],pInitial_sound a h (1,7,13,23) _ (by decide) (by decide)⟩

def p294 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[477,479],pInitial_sound a h (1,7,14,15) _ (by decide) (by decide)⟩

def p295 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[477,481],pInitial_sound a h (1,7,14,16) _ (by decide) (by decide)⟩

def p296 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[477,483],pInitial_sound a h (1,7,14,17) _ (by decide) (by decide)⟩

def p297 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[477,485],pInitial_sound a h (1,7,14,18) _ (by decide) (by decide)⟩

def p298 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[477,487],pInitial_sound a h (1,7,14,19) _ (by decide) (by decide)⟩

def p299 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[477,495],pInitial_sound a h (1,7,14,23) _ (by decide) (by decide)⟩

def p300 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[479,487],pInitial_sound a h (1,7,15,19) _ (by decide) (by decide)⟩

def p301 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[479,489],pInitial_sound a h (1,7,15,20) _ (by decide) (by decide)⟩

def p302 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[479,493],pInitial_sound a h (1,7,15,22) _ (by decide) (by decide)⟩

def p303 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[481,489],pInitial_sound a h (1,7,16,20) _ (by decide) (by decide)⟩

def p304 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[481,493],pInitial_sound a h (1,7,16,22) _ (by decide) (by decide)⟩

def p305 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[483,487],pInitial_sound a h (1,7,17,19) _ (by decide) (by decide)⟩

def p306 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[483,489],pInitial_sound a h (1,7,17,20) _ (by decide) (by decide)⟩

def p307 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[483,493],pInitial_sound a h (1,7,17,22) _ (by decide) (by decide)⟩

def p308 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[485,487],pInitial_sound a h (1,7,18,19) _ (by decide) (by decide)⟩

def p309 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[485,489],pInitial_sound a h (1,7,18,20) _ (by decide) (by decide)⟩

def p310 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[485,493],pInitial_sound a h (1,7,18,22) _ (by decide) (by decide)⟩

def p311 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[487,489],pInitial_sound a h (1,7,19,20) _ (by decide) (by decide)⟩

def p312 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[487,493],pInitial_sound a h (1,7,19,22) _ (by decide) (by decide)⟩

def p313 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[487,495],pInitial_sound a h (1,7,19,23) _ (by decide) (by decide)⟩

def p314 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[489,495],pInitial_sound a h (1,7,20,23) _ (by decide) (by decide)⟩

def p315 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[493,495],pInitial_sound a h (1,7,22,23) _ (by decide) (by decide)⟩

def p316 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[513,515],pInitial_sound a h (1,8,0,1) _ (by decide) (by decide)⟩

def p317 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[513,519],pInitial_sound a h (1,8,0,3) _ (by decide) (by decide)⟩

def p318 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[513,523],pInitial_sound a h (1,8,0,5) _ (by decide) (by decide)⟩

def p319 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[513,527],pInitial_sound a h (1,8,0,7) _ (by decide) (by decide)⟩

def p320 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[513,533],pInitial_sound a h (1,8,0,10) _ (by decide) (by decide)⟩

def p321 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[513,541],pInitial_sound a h (1,8,0,14) _ (by decide) (by decide)⟩

def p322 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[513,547],pInitial_sound a h (1,8,0,17) _ (by decide) (by decide)⟩

def p323 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[513,553],pInitial_sound a h (1,8,0,20) _ (by decide) (by decide)⟩

def p324 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[513,555],pInitial_sound a h (1,8,0,21) _ (by decide) (by decide)⟩

def p325 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[513,559],pInitial_sound a h (1,8,0,23) _ (by decide) (by decide)⟩

def p326 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[515,517],pInitial_sound a h (1,8,1,2) _ (by decide) (by decide)⟩

def p327 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[515,519],pInitial_sound a h (1,8,1,3) _ (by decide) (by decide)⟩

def p328 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[515,521],pInitial_sound a h (1,8,1,4) _ (by decide) (by decide)⟩

def p329 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[515,523],pInitial_sound a h (1,8,1,5) _ (by decide) (by decide)⟩

def p330 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[515,525],pInitial_sound a h (1,8,1,6) _ (by decide) (by decide)⟩

def p331 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[515,527],pInitial_sound a h (1,8,1,7) _ (by decide) (by decide)⟩

def p332 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[515,535],pInitial_sound a h (1,8,1,11) _ (by decide) (by decide)⟩

def p333 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[515,537],pInitial_sound a h (1,8,1,12) _ (by decide) (by decide)⟩

def p334 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[515,543],pInitial_sound a h (1,8,1,15) _ (by decide) (by decide)⟩

def p335 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[515,547],pInitial_sound a h (1,8,1,17) _ (by decide) (by decide)⟩

def p336 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[515,549],pInitial_sound a h (1,8,1,18) _ (by decide) (by decide)⟩

def p337 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[515,553],pInitial_sound a h (1,8,1,20) _ (by decide) (by decide)⟩

def p338 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[515,555],pInitial_sound a h (1,8,1,21) _ (by decide) (by decide)⟩

def p339 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[515,559],pInitial_sound a h (1,8,1,23) _ (by decide) (by decide)⟩

def p340 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[517,519],pInitial_sound a h (1,8,2,3) _ (by decide) (by decide)⟩

def p341 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[517,523],pInitial_sound a h (1,8,2,5) _ (by decide) (by decide)⟩

def p342 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[517,527],pInitial_sound a h (1,8,2,7) _ (by decide) (by decide)⟩

def p343 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[517,533],pInitial_sound a h (1,8,2,10) _ (by decide) (by decide)⟩

def p344 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[517,541],pInitial_sound a h (1,8,2,14) _ (by decide) (by decide)⟩

def p345 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[517,553],pInitial_sound a h (1,8,2,20) _ (by decide) (by decide)⟩

def p346 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[517,555],pInitial_sound a h (1,8,2,21) _ (by decide) (by decide)⟩

def p347 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[519,521],pInitial_sound a h (1,8,3,4) _ (by decide) (by decide)⟩

def p348 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[519,523],pInitial_sound a h (1,8,3,5) _ (by decide) (by decide)⟩

def p349 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[519,525],pInitial_sound a h (1,8,3,6) _ (by decide) (by decide)⟩

def p350 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[519,527],pInitial_sound a h (1,8,3,7) _ (by decide) (by decide)⟩

def p351 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[519,533],pInitial_sound a h (1,8,3,10) _ (by decide) (by decide)⟩

def p352 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[519,535],pInitial_sound a h (1,8,3,11) _ (by decide) (by decide)⟩

def p353 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[519,537],pInitial_sound a h (1,8,3,12) _ (by decide) (by decide)⟩

def p354 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[519,541],pInitial_sound a h (1,8,3,14) _ (by decide) (by decide)⟩

def p355 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[519,543],pInitial_sound a h (1,8,3,15) _ (by decide) (by decide)⟩

def p356 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[519,547],pInitial_sound a h (1,8,3,17) _ (by decide) (by decide)⟩

def p357 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[519,549],pInitial_sound a h (1,8,3,18) _ (by decide) (by decide)⟩

def p358 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[519,551],pInitial_sound a h (1,8,3,19) _ (by decide) (by decide)⟩

def p359 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[519,553],pInitial_sound a h (1,8,3,20) _ (by decide) (by decide)⟩

def p360 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[519,559],pInitial_sound a h (1,8,3,23) _ (by decide) (by decide)⟩

def p361 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[521,523],pInitial_sound a h (1,8,4,5) _ (by decide) (by decide)⟩

def p362 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[521,527],pInitial_sound a h (1,8,4,7) _ (by decide) (by decide)⟩

def p363 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[521,533],pInitial_sound a h (1,8,4,10) _ (by decide) (by decide)⟩

def p364 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[521,541],pInitial_sound a h (1,8,4,14) _ (by decide) (by decide)⟩

def p365 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[521,553],pInitial_sound a h (1,8,4,20) _ (by decide) (by decide)⟩

def p366 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[521,555],pInitial_sound a h (1,8,4,21) _ (by decide) (by decide)⟩

def p367 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[523,525],pInitial_sound a h (1,8,5,6) _ (by decide) (by decide)⟩

def p368 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[523,533],pInitial_sound a h (1,8,5,10) _ (by decide) (by decide)⟩

def p369 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[523,535],pInitial_sound a h (1,8,5,11) _ (by decide) (by decide)⟩

def p370 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[523,537],pInitial_sound a h (1,8,5,12) _ (by decide) (by decide)⟩

def p371 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[523,541],pInitial_sound a h (1,8,5,14) _ (by decide) (by decide)⟩

def p372 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[523,543],pInitial_sound a h (1,8,5,15) _ (by decide) (by decide)⟩

def p373 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[523,547],pInitial_sound a h (1,8,5,17) _ (by decide) (by decide)⟩

def p374 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[523,549],pInitial_sound a h (1,8,5,18) _ (by decide) (by decide)⟩

def p375 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[523,551],pInitial_sound a h (1,8,5,19) _ (by decide) (by decide)⟩

def p376 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[523,559],pInitial_sound a h (1,8,5,23) _ (by decide) (by decide)⟩

def p377 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[525,527],pInitial_sound a h (1,8,6,7) _ (by decide) (by decide)⟩

def p378 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[525,533],pInitial_sound a h (1,8,6,10) _ (by decide) (by decide)⟩

def p379 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[525,541],pInitial_sound a h (1,8,6,14) _ (by decide) (by decide)⟩

def p380 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[525,553],pInitial_sound a h (1,8,6,20) _ (by decide) (by decide)⟩

def p381 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[525,555],pInitial_sound a h (1,8,6,21) _ (by decide) (by decide)⟩

def p382 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[527,533],pInitial_sound a h (1,8,7,10) _ (by decide) (by decide)⟩

def p383 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[527,535],pInitial_sound a h (1,8,7,11) _ (by decide) (by decide)⟩

def p384 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[527,537],pInitial_sound a h (1,8,7,12) _ (by decide) (by decide)⟩

def p385 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[527,541],pInitial_sound a h (1,8,7,14) _ (by decide) (by decide)⟩

def p386 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[527,543],pInitial_sound a h (1,8,7,15) _ (by decide) (by decide)⟩

def p387 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[527,547],pInitial_sound a h (1,8,7,17) _ (by decide) (by decide)⟩

def p388 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[527,549],pInitial_sound a h (1,8,7,18) _ (by decide) (by decide)⟩

def p389 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[527,551],pInitial_sound a h (1,8,7,19) _ (by decide) (by decide)⟩

def p390 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[527,559],pInitial_sound a h (1,8,7,23) _ (by decide) (by decide)⟩

def p391 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[533,537],pInitial_sound a h (1,8,10,12) _ (by decide) (by decide)⟩

def p392 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[533,543],pInitial_sound a h (1,8,10,15) _ (by decide) (by decide)⟩

def p393 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[533,545],pInitial_sound a h (1,8,10,16) _ (by decide) (by decide)⟩

def p394 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[533,547],pInitial_sound a h (1,8,10,17) _ (by decide) (by decide)⟩

def p395 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[533,549],pInitial_sound a h (1,8,10,18) _ (by decide) (by decide)⟩

def p396 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[533,553],pInitial_sound a h (1,8,10,20) _ (by decide) (by decide)⟩

def p397 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[533,555],pInitial_sound a h (1,8,10,21) _ (by decide) (by decide)⟩

def p398 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[533,559],pInitial_sound a h (1,8,10,23) _ (by decide) (by decide)⟩

def p399 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[535,553],pInitial_sound a h (1,8,11,20) _ (by decide) (by decide)⟩

def p400 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[535,555],pInitial_sound a h (1,8,11,21) _ (by decide) (by decide)⟩

def p401 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[535,559],pInitial_sound a h (1,8,11,23) _ (by decide) (by decide)⟩

def p402 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[537,541],pInitial_sound a h (1,8,12,14) _ (by decide) (by decide)⟩

def p403 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[537,547],pInitial_sound a h (1,8,12,17) _ (by decide) (by decide)⟩

def p404 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[537,553],pInitial_sound a h (1,8,12,20) _ (by decide) (by decide)⟩

def p405 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[537,555],pInitial_sound a h (1,8,12,21) _ (by decide) (by decide)⟩

def p406 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[537,559],pInitial_sound a h (1,8,12,23) _ (by decide) (by decide)⟩

def p407 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[541,543],pInitial_sound a h (1,8,14,15) _ (by decide) (by decide)⟩

def p408 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[541,545],pInitial_sound a h (1,8,14,16) _ (by decide) (by decide)⟩

def p409 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[541,547],pInitial_sound a h (1,8,14,17) _ (by decide) (by decide)⟩

def p410 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[541,549],pInitial_sound a h (1,8,14,18) _ (by decide) (by decide)⟩

def p411 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[541,553],pInitial_sound a h (1,8,14,20) _ (by decide) (by decide)⟩

def p412 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[541,555],pInitial_sound a h (1,8,14,21) _ (by decide) (by decide)⟩

def p413 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[541,559],pInitial_sound a h (1,8,14,23) _ (by decide) (by decide)⟩

def p414 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[543,553],pInitial_sound a h (1,8,15,20) _ (by decide) (by decide)⟩

def p415 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[543,555],pInitial_sound a h (1,8,15,21) _ (by decide) (by decide)⟩

def p416 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[545,547],pInitial_sound a h (1,8,16,17) _ (by decide) (by decide)⟩

def p417 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[547,553],pInitial_sound a h (1,8,17,20) _ (by decide) (by decide)⟩

def p418 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[547,555],pInitial_sound a h (1,8,17,21) _ (by decide) (by decide)⟩

def p419 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[547,559],pInitial_sound a h (1,8,17,23) _ (by decide) (by decide)⟩

def p420 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[549,553],pInitial_sound a h (1,8,18,20) _ (by decide) (by decide)⟩

def p421 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[549,555],pInitial_sound a h (1,8,18,21) _ (by decide) (by decide)⟩

def p422 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[551,553],pInitial_sound a h (1,8,19,20) _ (by decide) (by decide)⟩

def p423 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[551,555],pInitial_sound a h (1,8,19,21) _ (by decide) (by decide)⟩

def p424 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[553,559],pInitial_sound a h (1,8,20,23) _ (by decide) (by decide)⟩

def p425 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[555,559],pInitial_sound a h (1,8,21,23) _ (by decide) (by decide)⟩

def p426 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[577,579],pInitial_sound a h (1,9,0,1) _ (by decide) (by decide)⟩

def p427 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[577,585],pInitial_sound a h (1,9,0,4) _ (by decide) (by decide)⟩

def p428 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[577,587],pInitial_sound a h (1,9,0,5) _ (by decide) (by decide)⟩

def p429 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[577,591],pInitial_sound a h (1,9,0,7) _ (by decide) (by decide)⟩

def p430 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[577,603],pInitial_sound a h (1,9,0,13) _ (by decide) (by decide)⟩

def p431 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[577,605],pInitial_sound a h (1,9,0,14) _ (by decide) (by decide)⟩

def p432 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[577,611],pInitial_sound a h (1,9,0,17) _ (by decide) (by decide)⟩

def p433 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[577,613],pInitial_sound a h (1,9,0,18) _ (by decide) (by decide)⟩

def p434 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[577,615],pInitial_sound a h (1,9,0,19) _ (by decide) (by decide)⟩

def p435 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[577,617],pInitial_sound a h (1,9,0,20) _ (by decide) (by decide)⟩

def p436 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[577,619],pInitial_sound a h (1,9,0,21) _ (by decide) (by decide)⟩

def p437 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[579,581],pInitial_sound a h (1,9,1,2) _ (by decide) (by decide)⟩

def p438 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[579,583],pInitial_sound a h (1,9,1,3) _ (by decide) (by decide)⟩

def p439 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[579,585],pInitial_sound a h (1,9,1,4) _ (by decide) (by decide)⟩

def p440 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[579,587],pInitial_sound a h (1,9,1,5) _ (by decide) (by decide)⟩

def p441 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[579,589],pInitial_sound a h (1,9,1,6) _ (by decide) (by decide)⟩

def p442 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[579,593],pInitial_sound a h (1,9,1,8) _ (by decide) (by decide)⟩

def p443 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[579,599],pInitial_sound a h (1,9,1,11) _ (by decide) (by decide)⟩

def p444 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[579,603],pInitial_sound a h (1,9,1,13) _ (by decide) (by decide)⟩

def p445 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[579,607],pInitial_sound a h (1,9,1,15) _ (by decide) (by decide)⟩

def p446 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[579,609],pInitial_sound a h (1,9,1,16) _ (by decide) (by decide)⟩

def p447 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[579,611],pInitial_sound a h (1,9,1,17) _ (by decide) (by decide)⟩

def p448 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[579,613],pInitial_sound a h (1,9,1,18) _ (by decide) (by decide)⟩

def p449 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[579,615],pInitial_sound a h (1,9,1,19) _ (by decide) (by decide)⟩

def p450 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[579,617],pInitial_sound a h (1,9,1,20) _ (by decide) (by decide)⟩

def p451 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[579,621],pInitial_sound a h (1,9,1,22) _ (by decide) (by decide)⟩

def p452 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[581,585],pInitial_sound a h (1,9,2,4) _ (by decide) (by decide)⟩

def p453 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[581,587],pInitial_sound a h (1,9,2,5) _ (by decide) (by decide)⟩

def p454 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[581,591],pInitial_sound a h (1,9,2,7) _ (by decide) (by decide)⟩

def p455 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[581,603],pInitial_sound a h (1,9,2,13) _ (by decide) (by decide)⟩

def p456 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[581,605],pInitial_sound a h (1,9,2,14) _ (by decide) (by decide)⟩

def p457 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[581,611],pInitial_sound a h (1,9,2,17) _ (by decide) (by decide)⟩

def p458 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[581,613],pInitial_sound a h (1,9,2,18) _ (by decide) (by decide)⟩

def p459 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[581,615],pInitial_sound a h (1,9,2,19) _ (by decide) (by decide)⟩

def p460 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[581,617],pInitial_sound a h (1,9,2,20) _ (by decide) (by decide)⟩

def p461 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[581,619],pInitial_sound a h (1,9,2,21) _ (by decide) (by decide)⟩

def p462 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[583,599],pInitial_sound a h (1,9,3,11) _ (by decide) (by decide)⟩

def p463 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[583,601],pInitial_sound a h (1,9,3,12) _ (by decide) (by decide)⟩

def p464 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[585,587],pInitial_sound a h (1,9,4,5) _ (by decide) (by decide)⟩

def p465 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[585,591],pInitial_sound a h (1,9,4,7) _ (by decide) (by decide)⟩

def p466 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[585,593],pInitial_sound a h (1,9,4,8) _ (by decide) (by decide)⟩

def p467 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[585,603],pInitial_sound a h (1,9,4,13) _ (by decide) (by decide)⟩

def p468 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[585,605],pInitial_sound a h (1,9,4,14) _ (by decide) (by decide)⟩

def p469 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[585,607],pInitial_sound a h (1,9,4,15) _ (by decide) (by decide)⟩

def p470 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[585,611],pInitial_sound a h (1,9,4,17) _ (by decide) (by decide)⟩

def p471 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[585,613],pInitial_sound a h (1,9,4,18) _ (by decide) (by decide)⟩

def p472 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[585,615],pInitial_sound a h (1,9,4,19) _ (by decide) (by decide)⟩

def p473 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[585,617],pInitial_sound a h (1,9,4,20) _ (by decide) (by decide)⟩

def p474 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[585,619],pInitial_sound a h (1,9,4,21) _ (by decide) (by decide)⟩

def p475 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[585,621],pInitial_sound a h (1,9,4,22) _ (by decide) (by decide)⟩

def p476 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[587,589],pInitial_sound a h (1,9,5,6) _ (by decide) (by decide)⟩

def p477 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[587,593],pInitial_sound a h (1,9,5,8) _ (by decide) (by decide)⟩

def p478 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[587,599],pInitial_sound a h (1,9,5,11) _ (by decide) (by decide)⟩

def p479 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[587,601],pInitial_sound a h (1,9,5,12) _ (by decide) (by decide)⟩

def p480 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[587,603],pInitial_sound a h (1,9,5,13) _ (by decide) (by decide)⟩

def p481 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[587,607],pInitial_sound a h (1,9,5,15) _ (by decide) (by decide)⟩

def p482 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[587,613],pInitial_sound a h (1,9,5,18) _ (by decide) (by decide)⟩

def p483 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[587,621],pInitial_sound a h (1,9,5,22) _ (by decide) (by decide)⟩

def p484 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[589,591],pInitial_sound a h (1,9,6,7) _ (by decide) (by decide)⟩

def p485 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[589,603],pInitial_sound a h (1,9,6,13) _ (by decide) (by decide)⟩

def p486 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[589,605],pInitial_sound a h (1,9,6,14) _ (by decide) (by decide)⟩

def p487 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[589,611],pInitial_sound a h (1,9,6,17) _ (by decide) (by decide)⟩

def p488 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[589,613],pInitial_sound a h (1,9,6,18) _ (by decide) (by decide)⟩

def p489 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[589,615],pInitial_sound a h (1,9,6,19) _ (by decide) (by decide)⟩

def p490 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[589,617],pInitial_sound a h (1,9,6,20) _ (by decide) (by decide)⟩

def p491 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[589,619],pInitial_sound a h (1,9,6,21) _ (by decide) (by decide)⟩

def p492 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[591,593],pInitial_sound a h (1,9,7,8) _ (by decide) (by decide)⟩

def p493 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[591,599],pInitial_sound a h (1,9,7,11) _ (by decide) (by decide)⟩

def p494 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[591,601],pInitial_sound a h (1,9,7,12) _ (by decide) (by decide)⟩

def p495 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[591,605],pInitial_sound a h (1,9,7,14) _ (by decide) (by decide)⟩

def p496 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[591,607],pInitial_sound a h (1,9,7,15) _ (by decide) (by decide)⟩

def p497 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[591,621],pInitial_sound a h (1,9,7,22) _ (by decide) (by decide)⟩

def p498 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[593,603],pInitial_sound a h (1,9,8,13) _ (by decide) (by decide)⟩

def p499 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[593,605],pInitial_sound a h (1,9,8,14) _ (by decide) (by decide)⟩

def p500 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[593,611],pInitial_sound a h (1,9,8,17) _ (by decide) (by decide)⟩

def p501 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[593,613],pInitial_sound a h (1,9,8,18) _ (by decide) (by decide)⟩

def p502 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[593,615],pInitial_sound a h (1,9,8,19) _ (by decide) (by decide)⟩

def p503 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[593,617],pInitial_sound a h (1,9,8,20) _ (by decide) (by decide)⟩

def p504 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[593,619],pInitial_sound a h (1,9,8,21) _ (by decide) (by decide)⟩

def p505 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[599,603],pInitial_sound a h (1,9,11,13) _ (by decide) (by decide)⟩

def p506 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[599,605],pInitial_sound a h (1,9,11,14) _ (by decide) (by decide)⟩

def p507 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[599,609],pInitial_sound a h (1,9,11,16) _ (by decide) (by decide)⟩

def p508 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[599,611],pInitial_sound a h (1,9,11,17) _ (by decide) (by decide)⟩

def p509 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[599,613],pInitial_sound a h (1,9,11,18) _ (by decide) (by decide)⟩

def p510 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[599,615],pInitial_sound a h (1,9,11,19) _ (by decide) (by decide)⟩

def p511 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[599,617],pInitial_sound a h (1,9,11,20) _ (by decide) (by decide)⟩

def p512 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[599,619],pInitial_sound a h (1,9,11,21) _ (by decide) (by decide)⟩

def p513 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[601,603],pInitial_sound a h (1,9,12,13) _ (by decide) (by decide)⟩

def p514 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[601,605],pInitial_sound a h (1,9,12,14) _ (by decide) (by decide)⟩

def p515 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[601,609],pInitial_sound a h (1,9,12,16) _ (by decide) (by decide)⟩

def p516 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[601,611],pInitial_sound a h (1,9,12,17) _ (by decide) (by decide)⟩

def p517 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[601,613],pInitial_sound a h (1,9,12,18) _ (by decide) (by decide)⟩

def p518 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[601,615],pInitial_sound a h (1,9,12,19) _ (by decide) (by decide)⟩

def p519 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[601,617],pInitial_sound a h (1,9,12,20) _ (by decide) (by decide)⟩

def p520 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[601,619],pInitial_sound a h (1,9,12,21) _ (by decide) (by decide)⟩

def p521 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[603,605],pInitial_sound a h (1,9,13,14) _ (by decide) (by decide)⟩

def p522 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[603,607],pInitial_sound a h (1,9,13,15) _ (by decide) (by decide)⟩

def p523 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[603,615],pInitial_sound a h (1,9,13,19) _ (by decide) (by decide)⟩

def p524 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[603,617],pInitial_sound a h (1,9,13,20) _ (by decide) (by decide)⟩

def p525 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[603,621],pInitial_sound a h (1,9,13,22) _ (by decide) (by decide)⟩

def p526 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[605,607],pInitial_sound a h (1,9,14,15) _ (by decide) (by decide)⟩

def p527 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[605,613],pInitial_sound a h (1,9,14,18) _ (by decide) (by decide)⟩

def p528 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[605,621],pInitial_sound a h (1,9,14,22) _ (by decide) (by decide)⟩

def p529 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[607,611],pInitial_sound a h (1,9,15,17) _ (by decide) (by decide)⟩

def p530 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[607,613],pInitial_sound a h (1,9,15,18) _ (by decide) (by decide)⟩

def p531 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[607,615],pInitial_sound a h (1,9,15,19) _ (by decide) (by decide)⟩

def p532 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[607,617],pInitial_sound a h (1,9,15,20) _ (by decide) (by decide)⟩

def p533 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[607,619],pInitial_sound a h (1,9,15,21) _ (by decide) (by decide)⟩

def p534 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[611,621],pInitial_sound a h (1,9,17,22) _ (by decide) (by decide)⟩

def p535 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[613,615],pInitial_sound a h (1,9,18,19) _ (by decide) (by decide)⟩

def p536 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[613,617],pInitial_sound a h (1,9,18,20) _ (by decide) (by decide)⟩

def p537 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[613,621],pInitial_sound a h (1,9,18,22) _ (by decide) (by decide)⟩

def p538 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[615,621],pInitial_sound a h (1,9,19,22) _ (by decide) (by decide)⟩

def p539 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[617,621],pInitial_sound a h (1,9,20,22) _ (by decide) (by decide)⟩

def p540 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[619,621],pInitial_sound a h (1,9,21,22) _ (by decide) (by decide)⟩

def p541 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[645,651],pInitial_sound a h (1,10,2,5) _ (by decide) (by decide)⟩

def p542 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[645,655],pInitial_sound a h (1,10,2,7) _ (by decide) (by decide)⟩

def p543 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[645,659],pInitial_sound a h (1,10,2,9) _ (by decide) (by decide)⟩

def p544 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[645,669],pInitial_sound a h (1,10,2,14) _ (by decide) (by decide)⟩

def p545 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[645,681],pInitial_sound a h (1,10,2,20) _ (by decide) (by decide)⟩

def p546 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[645,683],pInitial_sound a h (1,10,2,21) _ (by decide) (by decide)⟩

def p547 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[645,687],pInitial_sound a h (1,10,2,23) _ (by decide) (by decide)⟩

def p548 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[649,651],pInitial_sound a h (1,10,4,5) _ (by decide) (by decide)⟩

def p549 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[649,655],pInitial_sound a h (1,10,4,7) _ (by decide) (by decide)⟩

def p550 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[649,659],pInitial_sound a h (1,10,4,9) _ (by decide) (by decide)⟩

def p551 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[649,665],pInitial_sound a h (1,10,4,12) _ (by decide) (by decide)⟩

def p552 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[649,669],pInitial_sound a h (1,10,4,14) _ (by decide) (by decide)⟩

def p553 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[649,681],pInitial_sound a h (1,10,4,20) _ (by decide) (by decide)⟩

def p554 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[649,683],pInitial_sound a h (1,10,4,21) _ (by decide) (by decide)⟩

def p555 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[649,687],pInitial_sound a h (1,10,4,23) _ (by decide) (by decide)⟩

def p556 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[651,653],pInitial_sound a h (1,10,5,6) _ (by decide) (by decide)⟩

def p557 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[651,657],pInitial_sound a h (1,10,5,8) _ (by decide) (by decide)⟩

def p558 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[651,659],pInitial_sound a h (1,10,5,9) _ (by decide) (by decide)⟩

def p559 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[651,663],pInitial_sound a h (1,10,5,11) _ (by decide) (by decide)⟩

def p560 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[651,665],pInitial_sound a h (1,10,5,12) _ (by decide) (by decide)⟩

def p561 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[651,667],pInitial_sound a h (1,10,5,13) _ (by decide) (by decide)⟩

def p562 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[651,669],pInitial_sound a h (1,10,5,14) _ (by decide) (by decide)⟩

def p563 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[651,671],pInitial_sound a h (1,10,5,15) _ (by decide) (by decide)⟩

def p564 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[651,673],pInitial_sound a h (1,10,5,16) _ (by decide) (by decide)⟩

def p565 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[651,675],pInitial_sound a h (1,10,5,17) _ (by decide) (by decide)⟩

def p566 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[651,677],pInitial_sound a h (1,10,5,18) _ (by decide) (by decide)⟩

def p567 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[651,679],pInitial_sound a h (1,10,5,19) _ (by decide) (by decide)⟩

def p568 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[651,683],pInitial_sound a h (1,10,5,21) _ (by decide) (by decide)⟩

def p569 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[651,685],pInitial_sound a h (1,10,5,22) _ (by decide) (by decide)⟩

def p570 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[653,655],pInitial_sound a h (1,10,6,7) _ (by decide) (by decide)⟩

def p571 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[653,659],pInitial_sound a h (1,10,6,9) _ (by decide) (by decide)⟩

def p572 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[653,663],pInitial_sound a h (1,10,6,11) _ (by decide) (by decide)⟩

def p573 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[653,669],pInitial_sound a h (1,10,6,14) _ (by decide) (by decide)⟩

def p574 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[653,681],pInitial_sound a h (1,10,6,20) _ (by decide) (by decide)⟩

def p575 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[653,683],pInitial_sound a h (1,10,6,21) _ (by decide) (by decide)⟩

def p576 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[653,687],pInitial_sound a h (1,10,6,23) _ (by decide) (by decide)⟩

def p577 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[655,657],pInitial_sound a h (1,10,7,8) _ (by decide) (by decide)⟩

def p578 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[655,663],pInitial_sound a h (1,10,7,11) _ (by decide) (by decide)⟩

def p579 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[655,665],pInitial_sound a h (1,10,7,12) _ (by decide) (by decide)⟩

def p580 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[655,667],pInitial_sound a h (1,10,7,13) _ (by decide) (by decide)⟩

def p581 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[655,669],pInitial_sound a h (1,10,7,14) _ (by decide) (by decide)⟩

def p582 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[655,671],pInitial_sound a h (1,10,7,15) _ (by decide) (by decide)⟩

def p583 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[655,673],pInitial_sound a h (1,10,7,16) _ (by decide) (by decide)⟩

def p584 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[655,675],pInitial_sound a h (1,10,7,17) _ (by decide) (by decide)⟩

def p585 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[655,677],pInitial_sound a h (1,10,7,18) _ (by decide) (by decide)⟩

def p586 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[655,679],pInitial_sound a h (1,10,7,19) _ (by decide) (by decide)⟩

def p587 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[655,685],pInitial_sound a h (1,10,7,22) _ (by decide) (by decide)⟩

def p588 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[657,659],pInitial_sound a h (1,10,8,9) _ (by decide) (by decide)⟩

def p589 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[657,669],pInitial_sound a h (1,10,8,14) _ (by decide) (by decide)⟩

def p590 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[657,681],pInitial_sound a h (1,10,8,20) _ (by decide) (by decide)⟩

def p591 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[657,683],pInitial_sound a h (1,10,8,21) _ (by decide) (by decide)⟩

def p592 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[657,687],pInitial_sound a h (1,10,8,23) _ (by decide) (by decide)⟩

def p593 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[659,663],pInitial_sound a h (1,10,9,11) _ (by decide) (by decide)⟩

def p594 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[659,665],pInitial_sound a h (1,10,9,12) _ (by decide) (by decide)⟩

def p595 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[659,667],pInitial_sound a h (1,10,9,13) _ (by decide) (by decide)⟩

def p596 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[659,669],pInitial_sound a h (1,10,9,14) _ (by decide) (by decide)⟩

def p597 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[659,671],pInitial_sound a h (1,10,9,15) _ (by decide) (by decide)⟩

def p598 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[659,673],pInitial_sound a h (1,10,9,16) _ (by decide) (by decide)⟩

def p599 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[659,677],pInitial_sound a h (1,10,9,18) _ (by decide) (by decide)⟩

def p600 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[659,679],pInitial_sound a h (1,10,9,19) _ (by decide) (by decide)⟩

def p601 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[659,681],pInitial_sound a h (1,10,9,20) _ (by decide) (by decide)⟩

def p602 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[659,685],pInitial_sound a h (1,10,9,22) _ (by decide) (by decide)⟩

def p603 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[663,665],pInitial_sound a h (1,10,11,12) _ (by decide) (by decide)⟩

def p604 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[663,669],pInitial_sound a h (1,10,11,14) _ (by decide) (by decide)⟩

def p605 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[663,673],pInitial_sound a h (1,10,11,16) _ (by decide) (by decide)⟩

def p606 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[663,681],pInitial_sound a h (1,10,11,20) _ (by decide) (by decide)⟩

def p607 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[663,683],pInitial_sound a h (1,10,11,21) _ (by decide) (by decide)⟩

def p608 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[663,685],pInitial_sound a h (1,10,11,22) _ (by decide) (by decide)⟩

def p609 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[663,687],pInitial_sound a h (1,10,11,23) _ (by decide) (by decide)⟩

def p610 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[665,669],pInitial_sound a h (1,10,12,14) _ (by decide) (by decide)⟩

def p611 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[665,677],pInitial_sound a h (1,10,12,18) _ (by decide) (by decide)⟩

def p612 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[665,681],pInitial_sound a h (1,10,12,20) _ (by decide) (by decide)⟩

def p613 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[665,683],pInitial_sound a h (1,10,12,21) _ (by decide) (by decide)⟩

def p614 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[665,685],pInitial_sound a h (1,10,12,22) _ (by decide) (by decide)⟩

def p615 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[665,687],pInitial_sound a h (1,10,12,23) _ (by decide) (by decide)⟩

def p616 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[667,669],pInitial_sound a h (1,10,13,14) _ (by decide) (by decide)⟩

def p617 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[667,681],pInitial_sound a h (1,10,13,20) _ (by decide) (by decide)⟩

def p618 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[667,683],pInitial_sound a h (1,10,13,21) _ (by decide) (by decide)⟩

def p619 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[667,687],pInitial_sound a h (1,10,13,23) _ (by decide) (by decide)⟩

def p620 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[669,671],pInitial_sound a h (1,10,14,15) _ (by decide) (by decide)⟩

def p621 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[669,673],pInitial_sound a h (1,10,14,16) _ (by decide) (by decide)⟩

def p622 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[669,675],pInitial_sound a h (1,10,14,17) _ (by decide) (by decide)⟩

def p623 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[669,677],pInitial_sound a h (1,10,14,18) _ (by decide) (by decide)⟩

def p624 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[669,679],pInitial_sound a h (1,10,14,19) _ (by decide) (by decide)⟩

def p625 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[669,681],pInitial_sound a h (1,10,14,20) _ (by decide) (by decide)⟩

def p626 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[669,683],pInitial_sound a h (1,10,14,21) _ (by decide) (by decide)⟩

def p627 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[669,685],pInitial_sound a h (1,10,14,22) _ (by decide) (by decide)⟩

def p628 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[669,687],pInitial_sound a h (1,10,14,23) _ (by decide) (by decide)⟩

def p629 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[671,681],pInitial_sound a h (1,10,15,20) _ (by decide) (by decide)⟩

def p630 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[671,683],pInitial_sound a h (1,10,15,21) _ (by decide) (by decide)⟩

def p631 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[671,687],pInitial_sound a h (1,10,15,23) _ (by decide) (by decide)⟩

def p632 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[673,681],pInitial_sound a h (1,10,16,20) _ (by decide) (by decide)⟩

def p633 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[673,683],pInitial_sound a h (1,10,16,21) _ (by decide) (by decide)⟩

def p634 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[673,687],pInitial_sound a h (1,10,16,23) _ (by decide) (by decide)⟩

def p635 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[675,681],pInitial_sound a h (1,10,17,20) _ (by decide) (by decide)⟩

def p636 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[677,681],pInitial_sound a h (1,10,18,20) _ (by decide) (by decide)⟩

def p637 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[677,683],pInitial_sound a h (1,10,18,21) _ (by decide) (by decide)⟩

def p638 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[677,687],pInitial_sound a h (1,10,18,23) _ (by decide) (by decide)⟩

def p639 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[679,681],pInitial_sound a h (1,10,19,20) _ (by decide) (by decide)⟩

def p640 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[679,683],pInitial_sound a h (1,10,19,21) _ (by decide) (by decide)⟩

def p641 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[681,685],pInitial_sound a h (1,10,20,22) _ (by decide) (by decide)⟩

def p642 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[683,685],pInitial_sound a h (1,10,21,22) _ (by decide) (by decide)⟩

def p643 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[685,687],pInitial_sound a h (1,10,22,23) _ (by decide) (by decide)⟩

def p644 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[777,779],pInitial_sound a h (1,12,4,5) _ (by decide) (by decide)⟩

def p645 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[777,781],pInitial_sound a h (1,12,4,6) _ (by decide) (by decide)⟩

def p646 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[777,783],pInitial_sound a h (1,12,4,7) _ (by decide) (by decide)⟩

def p647 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[777,785],pInitial_sound a h (1,12,4,8) _ (by decide) (by decide)⟩

def p648 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[777,787],pInitial_sound a h (1,12,4,9) _ (by decide) (by decide)⟩

def p649 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[777,789],pInitial_sound a h (1,12,4,10) _ (by decide) (by decide)⟩

def p650 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[777,791],pInitial_sound a h (1,12,4,11) _ (by decide) (by decide)⟩

def p651 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[777,795],pInitial_sound a h (1,12,4,13) _ (by decide) (by decide)⟩

def p652 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[777,797],pInitial_sound a h (1,12,4,14) _ (by decide) (by decide)⟩

def p653 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[777,799],pInitial_sound a h (1,12,4,15) _ (by decide) (by decide)⟩

def p654 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[777,801],pInitial_sound a h (1,12,4,16) _ (by decide) (by decide)⟩

def p655 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[777,803],pInitial_sound a h (1,12,4,17) _ (by decide) (by decide)⟩

def p656 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[777,805],pInitial_sound a h (1,12,4,18) _ (by decide) (by decide)⟩

def p657 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[777,807],pInitial_sound a h (1,12,4,19) _ (by decide) (by decide)⟩

def p658 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[777,809],pInitial_sound a h (1,12,4,20) _ (by decide) (by decide)⟩

def p659 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[777,811],pInitial_sound a h (1,12,4,21) _ (by decide) (by decide)⟩

def p660 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[777,813],pInitial_sound a h (1,12,4,22) _ (by decide) (by decide)⟩

def p661 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[777,815],pInitial_sound a h (1,12,4,23) _ (by decide) (by decide)⟩

def p662 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[779,799],pInitial_sound a h (1,12,5,15) _ (by decide) (by decide)⟩

def p663 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[781,783],pInitial_sound a h (1,12,6,7) _ (by decide) (by decide)⟩

def p664 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[781,785],pInitial_sound a h (1,12,6,8) _ (by decide) (by decide)⟩

def p665 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[781,787],pInitial_sound a h (1,12,6,9) _ (by decide) (by decide)⟩

def p666 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[781,789],pInitial_sound a h (1,12,6,10) _ (by decide) (by decide)⟩

def p667 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[781,791],pInitial_sound a h (1,12,6,11) _ (by decide) (by decide)⟩

def p668 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[781,795],pInitial_sound a h (1,12,6,13) _ (by decide) (by decide)⟩

def p669 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[781,797],pInitial_sound a h (1,12,6,14) _ (by decide) (by decide)⟩

def p670 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[781,799],pInitial_sound a h (1,12,6,15) _ (by decide) (by decide)⟩

def p671 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[781,801],pInitial_sound a h (1,12,6,16) _ (by decide) (by decide)⟩

def p672 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[781,803],pInitial_sound a h (1,12,6,17) _ (by decide) (by decide)⟩

def p673 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[781,805],pInitial_sound a h (1,12,6,18) _ (by decide) (by decide)⟩

def p674 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[781,807],pInitial_sound a h (1,12,6,19) _ (by decide) (by decide)⟩

def p675 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[781,809],pInitial_sound a h (1,12,6,20) _ (by decide) (by decide)⟩

def p676 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[781,811],pInitial_sound a h (1,12,6,21) _ (by decide) (by decide)⟩

def p677 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[781,813],pInitial_sound a h (1,12,6,22) _ (by decide) (by decide)⟩

def p678 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[781,815],pInitial_sound a h (1,12,6,23) _ (by decide) (by decide)⟩

def p679 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[783,785],pInitial_sound a h (1,12,7,8) _ (by decide) (by decide)⟩

def p680 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[783,789],pInitial_sound a h (1,12,7,10) _ (by decide) (by decide)⟩

def p681 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[783,795],pInitial_sound a h (1,12,7,13) _ (by decide) (by decide)⟩

def p682 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[783,799],pInitial_sound a h (1,12,7,15) _ (by decide) (by decide)⟩

def p683 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[783,805],pInitial_sound a h (1,12,7,18) _ (by decide) (by decide)⟩

def p684 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[783,813],pInitial_sound a h (1,12,7,22) _ (by decide) (by decide)⟩

def p685 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[785,787],pInitial_sound a h (1,12,8,9) _ (by decide) (by decide)⟩

def p686 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[785,789],pInitial_sound a h (1,12,8,10) _ (by decide) (by decide)⟩

def p687 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[785,791],pInitial_sound a h (1,12,8,11) _ (by decide) (by decide)⟩

def p688 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[785,795],pInitial_sound a h (1,12,8,13) _ (by decide) (by decide)⟩

def p689 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[785,797],pInitial_sound a h (1,12,8,14) _ (by decide) (by decide)⟩

def p690 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[785,799],pInitial_sound a h (1,12,8,15) _ (by decide) (by decide)⟩

def p691 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[785,801],pInitial_sound a h (1,12,8,16) _ (by decide) (by decide)⟩

def p692 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[785,803],pInitial_sound a h (1,12,8,17) _ (by decide) (by decide)⟩

def p693 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[785,805],pInitial_sound a h (1,12,8,18) _ (by decide) (by decide)⟩

def p694 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[785,807],pInitial_sound a h (1,12,8,19) _ (by decide) (by decide)⟩

def p695 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[785,809],pInitial_sound a h (1,12,8,20) _ (by decide) (by decide)⟩

def p696 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[785,811],pInitial_sound a h (1,12,8,21) _ (by decide) (by decide)⟩

def p697 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[785,813],pInitial_sound a h (1,12,8,22) _ (by decide) (by decide)⟩

def p698 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[785,815],pInitial_sound a h (1,12,8,23) _ (by decide) (by decide)⟩

def p699 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[787,789],pInitial_sound a h (1,12,9,10) _ (by decide) (by decide)⟩

def p700 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[787,799],pInitial_sound a h (1,12,9,15) _ (by decide) (by decide)⟩

def p701 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[787,813],pInitial_sound a h (1,12,9,22) _ (by decide) (by decide)⟩

def p702 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[789,791],pInitial_sound a h (1,12,10,11) _ (by decide) (by decide)⟩

def p703 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[789,795],pInitial_sound a h (1,12,10,13) _ (by decide) (by decide)⟩

def p704 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[789,797],pInitial_sound a h (1,12,10,14) _ (by decide) (by decide)⟩

def p705 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[789,799],pInitial_sound a h (1,12,10,15) _ (by decide) (by decide)⟩

def p706 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[789,801],pInitial_sound a h (1,12,10,16) _ (by decide) (by decide)⟩

def p707 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[789,803],pInitial_sound a h (1,12,10,17) _ (by decide) (by decide)⟩

def p708 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[789,805],pInitial_sound a h (1,12,10,18) _ (by decide) (by decide)⟩

def p709 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[789,807],pInitial_sound a h (1,12,10,19) _ (by decide) (by decide)⟩

def p710 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[789,809],pInitial_sound a h (1,12,10,20) _ (by decide) (by decide)⟩

def p711 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[789,811],pInitial_sound a h (1,12,10,21) _ (by decide) (by decide)⟩

def p712 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[789,813],pInitial_sound a h (1,12,10,22) _ (by decide) (by decide)⟩

def p713 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[789,815],pInitial_sound a h (1,12,10,23) _ (by decide) (by decide)⟩

def p714 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[791,795],pInitial_sound a h (1,12,11,13) _ (by decide) (by decide)⟩

def p715 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[791,799],pInitial_sound a h (1,12,11,15) _ (by decide) (by decide)⟩

def p716 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[791,805],pInitial_sound a h (1,12,11,18) _ (by decide) (by decide)⟩

def p717 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[791,813],pInitial_sound a h (1,12,11,22) _ (by decide) (by decide)⟩

def p718 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[795,797],pInitial_sound a h (1,12,13,14) _ (by decide) (by decide)⟩

def p719 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[795,799],pInitial_sound a h (1,12,13,15) _ (by decide) (by decide)⟩

def p720 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[795,807],pInitial_sound a h (1,12,13,19) _ (by decide) (by decide)⟩

def p721 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[795,809],pInitial_sound a h (1,12,13,20) _ (by decide) (by decide)⟩

def p722 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[795,813],pInitial_sound a h (1,12,13,22) _ (by decide) (by decide)⟩

def p723 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[797,799],pInitial_sound a h (1,12,14,15) _ (by decide) (by decide)⟩

def p724 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[797,805],pInitial_sound a h (1,12,14,18) _ (by decide) (by decide)⟩

def p725 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[797,813],pInitial_sound a h (1,12,14,22) _ (by decide) (by decide)⟩

def p726 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[799,801],pInitial_sound a h (1,12,15,16) _ (by decide) (by decide)⟩

def p727 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[799,803],pInitial_sound a h (1,12,15,17) _ (by decide) (by decide)⟩

def p728 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[799,805],pInitial_sound a h (1,12,15,18) _ (by decide) (by decide)⟩

def p729 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[799,807],pInitial_sound a h (1,12,15,19) _ (by decide) (by decide)⟩

def p730 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[799,809],pInitial_sound a h (1,12,15,20) _ (by decide) (by decide)⟩

def p731 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[799,811],pInitial_sound a h (1,12,15,21) _ (by decide) (by decide)⟩

def p732 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[799,813],pInitial_sound a h (1,12,15,22) _ (by decide) (by decide)⟩

def p733 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[799,815],pInitial_sound a h (1,12,15,23) _ (by decide) (by decide)⟩

def p734 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[801,813],pInitial_sound a h (1,12,16,22) _ (by decide) (by decide)⟩

def p735 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[803,813],pInitial_sound a h (1,12,17,22) _ (by decide) (by decide)⟩

def p736 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[805,807],pInitial_sound a h (1,12,18,19) _ (by decide) (by decide)⟩

def p737 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[805,809],pInitial_sound a h (1,12,18,20) _ (by decide) (by decide)⟩

def p738 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[805,813],pInitial_sound a h (1,12,18,22) _ (by decide) (by decide)⟩

def p739 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[807,813],pInitial_sound a h (1,12,19,22) _ (by decide) (by decide)⟩

def p740 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[809,813],pInitial_sound a h (1,12,20,22) _ (by decide) (by decide)⟩

def p741 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[811,813],pInitial_sound a h (1,12,21,22) _ (by decide) (by decide)⟩

def p742 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[813,815],pInitial_sound a h (1,12,22,23) _ (by decide) (by decide)⟩

def p743 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[897,905],pInitial_sound a h (1,14,0,4) _ (by decide) (by decide)⟩

def p744 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[897,907],pInitial_sound a h (1,14,0,5) _ (by decide) (by decide)⟩

def p745 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[897,909],pInitial_sound a h (1,14,0,6) _ (by decide) (by decide)⟩

def p746 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[897,911],pInitial_sound a h (1,14,0,7) _ (by decide) (by decide)⟩

def p747 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[897,913],pInitial_sound a h (1,14,0,8) _ (by decide) (by decide)⟩

def p748 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[897,915],pInitial_sound a h (1,14,0,9) _ (by decide) (by decide)⟩

def p749 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[897,917],pInitial_sound a h (1,14,0,10) _ (by decide) (by decide)⟩

def p750 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[897,919],pInitial_sound a h (1,14,0,11) _ (by decide) (by decide)⟩

def p751 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[897,921],pInitial_sound a h (1,14,0,12) _ (by decide) (by decide)⟩

def p752 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[897,923],pInitial_sound a h (1,14,0,13) _ (by decide) (by decide)⟩

def p753 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[897,927],pInitial_sound a h (1,14,0,15) _ (by decide) (by decide)⟩

def p754 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[897,929],pInitial_sound a h (1,14,0,16) _ (by decide) (by decide)⟩

def p755 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[897,931],pInitial_sound a h (1,14,0,17) _ (by decide) (by decide)⟩

def p756 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[897,933],pInitial_sound a h (1,14,0,18) _ (by decide) (by decide)⟩

def p757 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[897,935],pInitial_sound a h (1,14,0,19) _ (by decide) (by decide)⟩

def p758 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[897,937],pInitial_sound a h (1,14,0,20) _ (by decide) (by decide)⟩

def p759 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[897,939],pInitial_sound a h (1,14,0,21) _ (by decide) (by decide)⟩

def p760 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[897,941],pInitial_sound a h (1,14,0,22) _ (by decide) (by decide)⟩

def p761 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[897,943],pInitial_sound a h (1,14,0,23) _ (by decide) (by decide)⟩

def p762 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[905,907],pInitial_sound a h (1,14,4,5) _ (by decide) (by decide)⟩

def p763 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[905,911],pInitial_sound a h (1,14,4,7) _ (by decide) (by decide)⟩

def p764 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[905,915],pInitial_sound a h (1,14,4,9) _ (by decide) (by decide)⟩

def p765 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[905,921],pInitial_sound a h (1,14,4,12) _ (by decide) (by decide)⟩

def p766 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[905,931],pInitial_sound a h (1,14,4,17) _ (by decide) (by decide)⟩

def p767 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[905,937],pInitial_sound a h (1,14,4,20) _ (by decide) (by decide)⟩

def p768 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[905,939],pInitial_sound a h (1,14,4,21) _ (by decide) (by decide)⟩

def p769 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[905,943],pInitial_sound a h (1,14,4,23) _ (by decide) (by decide)⟩

def p770 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[907,909],pInitial_sound a h (1,14,5,6) _ (by decide) (by decide)⟩

def p771 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[907,911],pInitial_sound a h (1,14,5,7) _ (by decide) (by decide)⟩

def p772 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[907,913],pInitial_sound a h (1,14,5,8) _ (by decide) (by decide)⟩

def p773 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[907,915],pInitial_sound a h (1,14,5,9) _ (by decide) (by decide)⟩

def p774 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[907,917],pInitial_sound a h (1,14,5,10) _ (by decide) (by decide)⟩

def p775 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[907,919],pInitial_sound a h (1,14,5,11) _ (by decide) (by decide)⟩

def p776 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[907,921],pInitial_sound a h (1,14,5,12) _ (by decide) (by decide)⟩

def p777 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[907,923],pInitial_sound a h (1,14,5,13) _ (by decide) (by decide)⟩

def p778 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[907,927],pInitial_sound a h (1,14,5,15) _ (by decide) (by decide)⟩

def p779 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[907,929],pInitial_sound a h (1,14,5,16) _ (by decide) (by decide)⟩

def p780 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[907,931],pInitial_sound a h (1,14,5,17) _ (by decide) (by decide)⟩

def p781 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[907,933],pInitial_sound a h (1,14,5,18) _ (by decide) (by decide)⟩

def p782 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[907,935],pInitial_sound a h (1,14,5,19) _ (by decide) (by decide)⟩

def p783 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[907,937],pInitial_sound a h (1,14,5,20) _ (by decide) (by decide)⟩

def p784 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[907,939],pInitial_sound a h (1,14,5,21) _ (by decide) (by decide)⟩

def p785 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[907,941],pInitial_sound a h (1,14,5,22) _ (by decide) (by decide)⟩

def p786 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[907,943],pInitial_sound a h (1,14,5,23) _ (by decide) (by decide)⟩

def p787 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[909,911],pInitial_sound a h (1,14,6,7) _ (by decide) (by decide)⟩

def p788 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[909,915],pInitial_sound a h (1,14,6,9) _ (by decide) (by decide)⟩

def p789 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[909,919],pInitial_sound a h (1,14,6,11) _ (by decide) (by decide)⟩

def p790 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[909,937],pInitial_sound a h (1,14,6,20) _ (by decide) (by decide)⟩

def p791 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[909,939],pInitial_sound a h (1,14,6,21) _ (by decide) (by decide)⟩

def p792 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[909,943],pInitial_sound a h (1,14,6,23) _ (by decide) (by decide)⟩

def p793 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[911,913],pInitial_sound a h (1,14,7,8) _ (by decide) (by decide)⟩

def p794 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[911,915],pInitial_sound a h (1,14,7,9) _ (by decide) (by decide)⟩

def p795 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[911,917],pInitial_sound a h (1,14,7,10) _ (by decide) (by decide)⟩

def p796 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[911,919],pInitial_sound a h (1,14,7,11) _ (by decide) (by decide)⟩

def p797 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[911,921],pInitial_sound a h (1,14,7,12) _ (by decide) (by decide)⟩

def p798 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[911,923],pInitial_sound a h (1,14,7,13) _ (by decide) (by decide)⟩

def p799 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[911,927],pInitial_sound a h (1,14,7,15) _ (by decide) (by decide)⟩

def p800 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[911,929],pInitial_sound a h (1,14,7,16) _ (by decide) (by decide)⟩

def p801 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[911,931],pInitial_sound a h (1,14,7,17) _ (by decide) (by decide)⟩

def p802 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[911,933],pInitial_sound a h (1,14,7,18) _ (by decide) (by decide)⟩

def p803 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[911,935],pInitial_sound a h (1,14,7,19) _ (by decide) (by decide)⟩

def p804 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[911,937],pInitial_sound a h (1,14,7,20) _ (by decide) (by decide)⟩

def p805 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[911,939],pInitial_sound a h (1,14,7,21) _ (by decide) (by decide)⟩

def p806 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[911,941],pInitial_sound a h (1,14,7,22) _ (by decide) (by decide)⟩

def p807 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[911,943],pInitial_sound a h (1,14,7,23) _ (by decide) (by decide)⟩

def p808 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[913,915],pInitial_sound a h (1,14,8,9) _ (by decide) (by decide)⟩

def p809 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[913,919],pInitial_sound a h (1,14,8,11) _ (by decide) (by decide)⟩

def p810 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[913,921],pInitial_sound a h (1,14,8,12) _ (by decide) (by decide)⟩

def p811 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[913,931],pInitial_sound a h (1,14,8,17) _ (by decide) (by decide)⟩

def p812 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[913,937],pInitial_sound a h (1,14,8,20) _ (by decide) (by decide)⟩

def p813 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[913,939],pInitial_sound a h (1,14,8,21) _ (by decide) (by decide)⟩

def p814 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[913,943],pInitial_sound a h (1,14,8,23) _ (by decide) (by decide)⟩

def p815 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[915,917],pInitial_sound a h (1,14,9,10) _ (by decide) (by decide)⟩

def p816 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[915,919],pInitial_sound a h (1,14,9,11) _ (by decide) (by decide)⟩

def p817 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[915,921],pInitial_sound a h (1,14,9,12) _ (by decide) (by decide)⟩

def p818 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[915,923],pInitial_sound a h (1,14,9,13) _ (by decide) (by decide)⟩

def p819 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[915,927],pInitial_sound a h (1,14,9,15) _ (by decide) (by decide)⟩

def p820 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[915,929],pInitial_sound a h (1,14,9,16) _ (by decide) (by decide)⟩

def p821 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[915,931],pInitial_sound a h (1,14,9,17) _ (by decide) (by decide)⟩

def p822 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[915,933],pInitial_sound a h (1,14,9,18) _ (by decide) (by decide)⟩

def p823 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[915,935],pInitial_sound a h (1,14,9,19) _ (by decide) (by decide)⟩

def p824 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[915,937],pInitial_sound a h (1,14,9,20) _ (by decide) (by decide)⟩

def p825 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[915,939],pInitial_sound a h (1,14,9,21) _ (by decide) (by decide)⟩

def p826 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[915,941],pInitial_sound a h (1,14,9,22) _ (by decide) (by decide)⟩

def p827 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[915,943],pInitial_sound a h (1,14,9,23) _ (by decide) (by decide)⟩

def p828 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[917,921],pInitial_sound a h (1,14,10,12) _ (by decide) (by decide)⟩

def p829 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[917,931],pInitial_sound a h (1,14,10,17) _ (by decide) (by decide)⟩

def p830 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[917,937],pInitial_sound a h (1,14,10,20) _ (by decide) (by decide)⟩

def p831 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[917,939],pInitial_sound a h (1,14,10,21) _ (by decide) (by decide)⟩

def p832 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[917,943],pInitial_sound a h (1,14,10,23) _ (by decide) (by decide)⟩

def p833 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[919,921],pInitial_sound a h (1,14,11,12) _ (by decide) (by decide)⟩

def p834 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[919,931],pInitial_sound a h (1,14,11,17) _ (by decide) (by decide)⟩

def p835 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[919,937],pInitial_sound a h (1,14,11,20) _ (by decide) (by decide)⟩

def p836 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[919,939],pInitial_sound a h (1,14,11,21) _ (by decide) (by decide)⟩

def p837 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[919,943],pInitial_sound a h (1,14,11,23) _ (by decide) (by decide)⟩

def p838 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[921,923],pInitial_sound a h (1,14,12,13) _ (by decide) (by decide)⟩

def p839 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[921,927],pInitial_sound a h (1,14,12,15) _ (by decide) (by decide)⟩

def p840 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[921,929],pInitial_sound a h (1,14,12,16) _ (by decide) (by decide)⟩

def p841 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[921,933],pInitial_sound a h (1,14,12,18) _ (by decide) (by decide)⟩

def p842 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[921,935],pInitial_sound a h (1,14,12,19) _ (by decide) (by decide)⟩

def p843 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[921,937],pInitial_sound a h (1,14,12,20) _ (by decide) (by decide)⟩

def p844 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[921,939],pInitial_sound a h (1,14,12,21) _ (by decide) (by decide)⟩

def p845 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[921,941],pInitial_sound a h (1,14,12,22) _ (by decide) (by decide)⟩

def p846 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[921,943],pInitial_sound a h (1,14,12,23) _ (by decide) (by decide)⟩

def p847 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[923,931],pInitial_sound a h (1,14,13,17) _ (by decide) (by decide)⟩

def p848 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[923,937],pInitial_sound a h (1,14,13,20) _ (by decide) (by decide)⟩

def p849 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[923,939],pInitial_sound a h (1,14,13,21) _ (by decide) (by decide)⟩

def p850 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[923,943],pInitial_sound a h (1,14,13,23) _ (by decide) (by decide)⟩

def p851 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[927,931],pInitial_sound a h (1,14,15,17) _ (by decide) (by decide)⟩

def p852 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[927,937],pInitial_sound a h (1,14,15,20) _ (by decide) (by decide)⟩

def p853 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[927,939],pInitial_sound a h (1,14,15,21) _ (by decide) (by decide)⟩

def p854 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[927,943],pInitial_sound a h (1,14,15,23) _ (by decide) (by decide)⟩

def p855 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[929,931],pInitial_sound a h (1,14,16,17) _ (by decide) (by decide)⟩

def p856 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[929,937],pInitial_sound a h (1,14,16,20) _ (by decide) (by decide)⟩

def p857 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[929,939],pInitial_sound a h (1,14,16,21) _ (by decide) (by decide)⟩

def p858 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[929,943],pInitial_sound a h (1,14,16,23) _ (by decide) (by decide)⟩

def p859 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[931,933],pInitial_sound a h (1,14,17,18) _ (by decide) (by decide)⟩

def p860 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[931,935],pInitial_sound a h (1,14,17,19) _ (by decide) (by decide)⟩

def p861 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[931,937],pInitial_sound a h (1,14,17,20) _ (by decide) (by decide)⟩

def p862 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[931,939],pInitial_sound a h (1,14,17,21) _ (by decide) (by decide)⟩

def p863 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[931,941],pInitial_sound a h (1,14,17,22) _ (by decide) (by decide)⟩

def p864 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[931,943],pInitial_sound a h (1,14,17,23) _ (by decide) (by decide)⟩

def p865 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[933,937],pInitial_sound a h (1,14,18,20) _ (by decide) (by decide)⟩

def p866 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[933,939],pInitial_sound a h (1,14,18,21) _ (by decide) (by decide)⟩

def p867 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[933,943],pInitial_sound a h (1,14,18,23) _ (by decide) (by decide)⟩

def p868 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[935,937],pInitial_sound a h (1,14,19,20) _ (by decide) (by decide)⟩

def p869 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[935,939],pInitial_sound a h (1,14,19,21) _ (by decide) (by decide)⟩

def p870 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[935,943],pInitial_sound a h (1,14,19,23) _ (by decide) (by decide)⟩

def p871 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[937,939],pInitial_sound a h (1,14,20,21) _ (by decide) (by decide)⟩

def p872 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[937,941],pInitial_sound a h (1,14,20,22) _ (by decide) (by decide)⟩

def p873 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[937,943],pInitial_sound a h (1,14,20,23) _ (by decide) (by decide)⟩

def p874 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[939,941],pInitial_sound a h (1,14,21,22) _ (by decide) (by decide)⟩

def p875 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[939,943],pInitial_sound a h (1,14,21,23) _ (by decide) (by decide)⟩

def p876 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[941,943],pInitial_sound a h (1,14,22,23) _ (by decide) (by decide)⟩

def p877 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[961,971],pInitial_sound a h (1,15,0,5) _ (by decide) (by decide)⟩

def p878 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[961,973],pInitial_sound a h (1,15,0,6) _ (by decide) (by decide)⟩

def p879 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[961,975],pInitial_sound a h (1,15,0,7) _ (by decide) (by decide)⟩

def p880 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[961,977],pInitial_sound a h (1,15,0,8) _ (by decide) (by decide)⟩

def p881 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[961,979],pInitial_sound a h (1,15,0,9) _ (by decide) (by decide)⟩

def p882 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[961,981],pInitial_sound a h (1,15,0,10) _ (by decide) (by decide)⟩

def p883 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[961,989],pInitial_sound a h (1,15,0,14) _ (by decide) (by decide)⟩

def p884 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[961,993],pInitial_sound a h (1,15,0,16) _ (by decide) (by decide)⟩

def p885 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[961,995],pInitial_sound a h (1,15,0,17) _ (by decide) (by decide)⟩

def p886 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[961,997],pInitial_sound a h (1,15,0,18) _ (by decide) (by decide)⟩

def p887 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[961,999],pInitial_sound a h (1,15,0,19) _ (by decide) (by decide)⟩

def p888 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[961,1001],pInitial_sound a h (1,15,0,20) _ (by decide) (by decide)⟩

def p889 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[961,1003],pInitial_sound a h (1,15,0,21) _ (by decide) (by decide)⟩

def p890 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[961,1005],pInitial_sound a h (1,15,0,22) _ (by decide) (by decide)⟩

def p891 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[961,1007],pInitial_sound a h (1,15,0,23) _ (by decide) (by decide)⟩

def p892 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[971,973],pInitial_sound a h (1,15,5,6) _ (by decide) (by decide)⟩

def p893 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[971,977],pInitial_sound a h (1,15,5,8) _ (by decide) (by decide)⟩

def p894 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[971,981],pInitial_sound a h (1,15,5,10) _ (by decide) (by decide)⟩

def p895 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[971,985],pInitial_sound a h (1,15,5,12) _ (by decide) (by decide)⟩

def p896 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[971,989],pInitial_sound a h (1,15,5,14) _ (by decide) (by decide)⟩

def p897 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[971,999],pInitial_sound a h (1,15,5,19) _ (by decide) (by decide)⟩

def p898 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[971,1005],pInitial_sound a h (1,15,5,22) _ (by decide) (by decide)⟩

def p899 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[973,975],pInitial_sound a h (1,15,6,7) _ (by decide) (by decide)⟩

def p900 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[973,979],pInitial_sound a h (1,15,6,9) _ (by decide) (by decide)⟩

def p901 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[973,985],pInitial_sound a h (1,15,6,12) _ (by decide) (by decide)⟩

def p902 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[973,993],pInitial_sound a h (1,15,6,16) _ (by decide) (by decide)⟩

def p903 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[973,995],pInitial_sound a h (1,15,6,17) _ (by decide) (by decide)⟩

def p904 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[973,997],pInitial_sound a h (1,15,6,18) _ (by decide) (by decide)⟩

def p905 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[973,1001],pInitial_sound a h (1,15,6,20) _ (by decide) (by decide)⟩

def p906 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[973,1003],pInitial_sound a h (1,15,6,21) _ (by decide) (by decide)⟩

def p907 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[973,1007],pInitial_sound a h (1,15,6,23) _ (by decide) (by decide)⟩

def p908 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[975,977],pInitial_sound a h (1,15,7,8) _ (by decide) (by decide)⟩

def p909 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[975,981],pInitial_sound a h (1,15,7,10) _ (by decide) (by decide)⟩

def p910 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[975,985],pInitial_sound a h (1,15,7,12) _ (by decide) (by decide)⟩

def p911 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[975,989],pInitial_sound a h (1,15,7,14) _ (by decide) (by decide)⟩

def p912 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[975,999],pInitial_sound a h (1,15,7,19) _ (by decide) (by decide)⟩

def p913 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[975,1005],pInitial_sound a h (1,15,7,22) _ (by decide) (by decide)⟩

def p914 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[977,979],pInitial_sound a h (1,15,8,9) _ (by decide) (by decide)⟩

def p915 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[977,985],pInitial_sound a h (1,15,8,12) _ (by decide) (by decide)⟩

def p916 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[977,993],pInitial_sound a h (1,15,8,16) _ (by decide) (by decide)⟩

def p917 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[977,995],pInitial_sound a h (1,15,8,17) _ (by decide) (by decide)⟩

def p918 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[977,997],pInitial_sound a h (1,15,8,18) _ (by decide) (by decide)⟩

def p919 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[977,1001],pInitial_sound a h (1,15,8,20) _ (by decide) (by decide)⟩

def p920 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[977,1003],pInitial_sound a h (1,15,8,21) _ (by decide) (by decide)⟩

def p921 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[977,1007],pInitial_sound a h (1,15,8,23) _ (by decide) (by decide)⟩

def p922 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[979,981],pInitial_sound a h (1,15,9,10) _ (by decide) (by decide)⟩

def p923 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[979,983],pInitial_sound a h (1,15,9,11) _ (by decide) (by decide)⟩

def p924 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[979,985],pInitial_sound a h (1,15,9,12) _ (by decide) (by decide)⟩

def p925 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[979,989],pInitial_sound a h (1,15,9,14) _ (by decide) (by decide)⟩

def p926 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[979,999],pInitial_sound a h (1,15,9,19) _ (by decide) (by decide)⟩

def p927 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[979,1005],pInitial_sound a h (1,15,9,22) _ (by decide) (by decide)⟩

def p928 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[981,985],pInitial_sound a h (1,15,10,12) _ (by decide) (by decide)⟩

def p929 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[981,993],pInitial_sound a h (1,15,10,16) _ (by decide) (by decide)⟩

def p930 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[981,995],pInitial_sound a h (1,15,10,17) _ (by decide) (by decide)⟩

def p931 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[981,997],pInitial_sound a h (1,15,10,18) _ (by decide) (by decide)⟩

def p932 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[981,1001],pInitial_sound a h (1,15,10,20) _ (by decide) (by decide)⟩

def p933 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[981,1003],pInitial_sound a h (1,15,10,21) _ (by decide) (by decide)⟩

def p934 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[981,1007],pInitial_sound a h (1,15,10,23) _ (by decide) (by decide)⟩

def p935 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[983,995],pInitial_sound a h (1,15,11,17) _ (by decide) (by decide)⟩

def p936 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[985,989],pInitial_sound a h (1,15,12,14) _ (by decide) (by decide)⟩

def p937 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[985,993],pInitial_sound a h (1,15,12,16) _ (by decide) (by decide)⟩

def p938 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[985,995],pInitial_sound a h (1,15,12,17) _ (by decide) (by decide)⟩

def p939 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[985,997],pInitial_sound a h (1,15,12,18) _ (by decide) (by decide)⟩

def p940 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[985,999],pInitial_sound a h (1,15,12,19) _ (by decide) (by decide)⟩

def p941 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[985,1001],pInitial_sound a h (1,15,12,20) _ (by decide) (by decide)⟩

def p942 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[985,1003],pInitial_sound a h (1,15,12,21) _ (by decide) (by decide)⟩

def p943 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[985,1005],pInitial_sound a h (1,15,12,22) _ (by decide) (by decide)⟩

def p944 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[985,1007],pInitial_sound a h (1,15,12,23) _ (by decide) (by decide)⟩

def p945 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[989,993],pInitial_sound a h (1,15,14,16) _ (by decide) (by decide)⟩

def p946 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[989,995],pInitial_sound a h (1,15,14,17) _ (by decide) (by decide)⟩

def p947 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[989,997],pInitial_sound a h (1,15,14,18) _ (by decide) (by decide)⟩

def p948 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[989,1001],pInitial_sound a h (1,15,14,20) _ (by decide) (by decide)⟩

def p949 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[989,1003],pInitial_sound a h (1,15,14,21) _ (by decide) (by decide)⟩

def p950 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[989,1007],pInitial_sound a h (1,15,14,23) _ (by decide) (by decide)⟩

def p951 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[993,995],pInitial_sound a h (1,15,16,17) _ (by decide) (by decide)⟩

def p952 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[993,997],pInitial_sound a h (1,15,16,18) _ (by decide) (by decide)⟩

def p953 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[993,999],pInitial_sound a h (1,15,16,19) _ (by decide) (by decide)⟩

def p954 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[993,1005],pInitial_sound a h (1,15,16,22) _ (by decide) (by decide)⟩

def p955 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[995,999],pInitial_sound a h (1,15,17,19) _ (by decide) (by decide)⟩

def p956 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[995,1005],pInitial_sound a h (1,15,17,22) _ (by decide) (by decide)⟩

def p957 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[997,999],pInitial_sound a h (1,15,18,19) _ (by decide) (by decide)⟩

def p958 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[997,1005],pInitial_sound a h (1,15,18,22) _ (by decide) (by decide)⟩

def p959 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[999,1001],pInitial_sound a h (1,15,19,20) _ (by decide) (by decide)⟩

def p960 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[999,1003],pInitial_sound a h (1,15,19,21) _ (by decide) (by decide)⟩

def p961 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[999,1007],pInitial_sound a h (1,15,19,23) _ (by decide) (by decide)⟩

def p962 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1001,1005],pInitial_sound a h (1,15,20,22) _ (by decide) (by decide)⟩

def p963 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1003,1005],pInitial_sound a h (1,15,21,22) _ (by decide) (by decide)⟩

def p964 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1005,1007],pInitial_sound a h (1,15,22,23) _ (by decide) (by decide)⟩

def p965 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1217,1219],pInitial_sound a h (1,19,0,1) _ (by decide) (by decide)⟩

def p966 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1217,1223],pInitial_sound a h (1,19,0,3) _ (by decide) (by decide)⟩

def p967 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1217,1231],pInitial_sound a h (1,19,0,7) _ (by decide) (by decide)⟩

def p968 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1217,1233],pInitial_sound a h (1,19,0,8) _ (by decide) (by decide)⟩

def p969 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1217,1235],pInitial_sound a h (1,19,0,9) _ (by decide) (by decide)⟩

def p970 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1217,1237],pInitial_sound a h (1,19,0,10) _ (by decide) (by decide)⟩

def p971 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1217,1245],pInitial_sound a h (1,19,0,14) _ (by decide) (by decide)⟩

def p972 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1217,1249],pInitial_sound a h (1,19,0,16) _ (by decide) (by decide)⟩

def p973 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1217,1251],pInitial_sound a h (1,19,0,17) _ (by decide) (by decide)⟩

def p974 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1217,1253],pInitial_sound a h (1,19,0,18) _ (by decide) (by decide)⟩

def p975 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1217,1257],pInitial_sound a h (1,19,0,20) _ (by decide) (by decide)⟩

def p976 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1217,1259],pInitial_sound a h (1,19,0,21) _ (by decide) (by decide)⟩

def p977 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1217,1261],pInitial_sound a h (1,19,0,22) _ (by decide) (by decide)⟩

def p978 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1217,1263],pInitial_sound a h (1,19,0,23) _ (by decide) (by decide)⟩

def p979 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1219,1223],pInitial_sound a h (1,19,1,3) _ (by decide) (by decide)⟩

def p980 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1219,1241],pInitial_sound a h (1,19,1,12) _ (by decide) (by decide)⟩

def p981 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1219,1249],pInitial_sound a h (1,19,1,16) _ (by decide) (by decide)⟩

def p982 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1219,1251],pInitial_sound a h (1,19,1,17) _ (by decide) (by decide)⟩

def p983 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1219,1253],pInitial_sound a h (1,19,1,18) _ (by decide) (by decide)⟩

def p984 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1219,1257],pInitial_sound a h (1,19,1,20) _ (by decide) (by decide)⟩

def p985 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1221,1257],pInitial_sound a h (1,19,2,20) _ (by decide) (by decide)⟩

def p986 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1223,1231],pInitial_sound a h (1,19,3,7) _ (by decide) (by decide)⟩

def p987 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1223,1233],pInitial_sound a h (1,19,3,8) _ (by decide) (by decide)⟩

def p988 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1223,1235],pInitial_sound a h (1,19,3,9) _ (by decide) (by decide)⟩

def p989 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1223,1237],pInitial_sound a h (1,19,3,10) _ (by decide) (by decide)⟩

def p990 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1223,1241],pInitial_sound a h (1,19,3,12) _ (by decide) (by decide)⟩

def p991 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1223,1245],pInitial_sound a h (1,19,3,14) _ (by decide) (by decide)⟩

def p992 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1223,1257],pInitial_sound a h (1,19,3,20) _ (by decide) (by decide)⟩

def p993 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1223,1259],pInitial_sound a h (1,19,3,21) _ (by decide) (by decide)⟩

def p994 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1223,1261],pInitial_sound a h (1,19,3,22) _ (by decide) (by decide)⟩

def p995 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1223,1263],pInitial_sound a h (1,19,3,23) _ (by decide) (by decide)⟩

def p996 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1231,1233],pInitial_sound a h (1,19,7,8) _ (by decide) (by decide)⟩

def p997 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1231,1237],pInitial_sound a h (1,19,7,10) _ (by decide) (by decide)⟩

def p998 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1231,1239],pInitial_sound a h (1,19,7,11) _ (by decide) (by decide)⟩

def p999 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1231,1241],pInitial_sound a h (1,19,7,12) _ (by decide) (by decide)⟩

def p1000 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1231,1243],pInitial_sound a h (1,19,7,13) _ (by decide) (by decide)⟩

def p1001 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1231,1245],pInitial_sound a h (1,19,7,14) _ (by decide) (by decide)⟩

def p1002 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1231,1249],pInitial_sound a h (1,19,7,16) _ (by decide) (by decide)⟩

def p1003 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1231,1251],pInitial_sound a h (1,19,7,17) _ (by decide) (by decide)⟩

def p1004 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1231,1253],pInitial_sound a h (1,19,7,18) _ (by decide) (by decide)⟩

def p1005 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1231,1257],pInitial_sound a h (1,19,7,20) _ (by decide) (by decide)⟩

def p1006 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1231,1261],pInitial_sound a h (1,19,7,22) _ (by decide) (by decide)⟩

def p1007 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1233,1235],pInitial_sound a h (1,19,8,9) _ (by decide) (by decide)⟩

def p1008 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1233,1241],pInitial_sound a h (1,19,8,12) _ (by decide) (by decide)⟩

def p1009 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1233,1251],pInitial_sound a h (1,19,8,17) _ (by decide) (by decide)⟩

def p1010 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1233,1257],pInitial_sound a h (1,19,8,20) _ (by decide) (by decide)⟩

def p1011 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1233,1259],pInitial_sound a h (1,19,8,21) _ (by decide) (by decide)⟩

def p1012 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1233,1263],pInitial_sound a h (1,19,8,23) _ (by decide) (by decide)⟩

def p1013 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1235,1237],pInitial_sound a h (1,19,9,10) _ (by decide) (by decide)⟩

def p1014 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1235,1239],pInitial_sound a h (1,19,9,11) _ (by decide) (by decide)⟩

def p1015 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1235,1241],pInitial_sound a h (1,19,9,12) _ (by decide) (by decide)⟩

def p1016 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1235,1243],pInitial_sound a h (1,19,9,13) _ (by decide) (by decide)⟩

def p1017 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1235,1245],pInitial_sound a h (1,19,9,14) _ (by decide) (by decide)⟩

def p1018 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1235,1249],pInitial_sound a h (1,19,9,16) _ (by decide) (by decide)⟩

def p1019 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1235,1251],pInitial_sound a h (1,19,9,17) _ (by decide) (by decide)⟩

def p1020 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1235,1257],pInitial_sound a h (1,19,9,20) _ (by decide) (by decide)⟩

def p1021 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1235,1261],pInitial_sound a h (1,19,9,22) _ (by decide) (by decide)⟩

def p1022 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1237,1241],pInitial_sound a h (1,19,10,12) _ (by decide) (by decide)⟩

def p1023 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1237,1249],pInitial_sound a h (1,19,10,16) _ (by decide) (by decide)⟩

def p1024 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1237,1251],pInitial_sound a h (1,19,10,17) _ (by decide) (by decide)⟩

def p1025 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1237,1253],pInitial_sound a h (1,19,10,18) _ (by decide) (by decide)⟩

def p1026 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1237,1257],pInitial_sound a h (1,19,10,20) _ (by decide) (by decide)⟩

def p1027 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1237,1259],pInitial_sound a h (1,19,10,21) _ (by decide) (by decide)⟩

def p1028 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1237,1263],pInitial_sound a h (1,19,10,23) _ (by decide) (by decide)⟩

def p1029 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1239,1257],pInitial_sound a h (1,19,11,20) _ (by decide) (by decide)⟩

def p1030 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1239,1259],pInitial_sound a h (1,19,11,21) _ (by decide) (by decide)⟩

def p1031 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1239,1263],pInitial_sound a h (1,19,11,23) _ (by decide) (by decide)⟩

def p1032 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1241,1245],pInitial_sound a h (1,19,12,14) _ (by decide) (by decide)⟩

def p1033 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1241,1249],pInitial_sound a h (1,19,12,16) _ (by decide) (by decide)⟩

def p1034 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1241,1251],pInitial_sound a h (1,19,12,17) _ (by decide) (by decide)⟩

def p1035 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1241,1253],pInitial_sound a h (1,19,12,18) _ (by decide) (by decide)⟩

def p1036 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1241,1257],pInitial_sound a h (1,19,12,20) _ (by decide) (by decide)⟩

def p1037 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1241,1259],pInitial_sound a h (1,19,12,21) _ (by decide) (by decide)⟩

def p1038 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1241,1261],pInitial_sound a h (1,19,12,22) _ (by decide) (by decide)⟩

def p1039 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1241,1263],pInitial_sound a h (1,19,12,23) _ (by decide) (by decide)⟩

def p1040 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1243,1257],pInitial_sound a h (1,19,13,20) _ (by decide) (by decide)⟩

def p1041 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1243,1259],pInitial_sound a h (1,19,13,21) _ (by decide) (by decide)⟩

def p1042 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1243,1263],pInitial_sound a h (1,19,13,23) _ (by decide) (by decide)⟩

def p1043 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1245,1249],pInitial_sound a h (1,19,14,16) _ (by decide) (by decide)⟩

def p1044 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1245,1251],pInitial_sound a h (1,19,14,17) _ (by decide) (by decide)⟩

def p1045 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1245,1253],pInitial_sound a h (1,19,14,18) _ (by decide) (by decide)⟩

def p1046 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1245,1257],pInitial_sound a h (1,19,14,20) _ (by decide) (by decide)⟩

def p1047 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1245,1259],pInitial_sound a h (1,19,14,21) _ (by decide) (by decide)⟩

def p1048 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1245,1263],pInitial_sound a h (1,19,14,23) _ (by decide) (by decide)⟩

def p1049 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1249,1257],pInitial_sound a h (1,19,16,20) _ (by decide) (by decide)⟩

def p1050 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1249,1259],pInitial_sound a h (1,19,16,21) _ (by decide) (by decide)⟩

def p1051 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1249,1263],pInitial_sound a h (1,19,16,23) _ (by decide) (by decide)⟩

def p1052 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1251,1257],pInitial_sound a h (1,19,17,20) _ (by decide) (by decide)⟩

def p1053 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1251,1259],pInitial_sound a h (1,19,17,21) _ (by decide) (by decide)⟩

def p1054 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1251,1261],pInitial_sound a h (1,19,17,22) _ (by decide) (by decide)⟩

def p1055 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1251,1263],pInitial_sound a h (1,19,17,23) _ (by decide) (by decide)⟩

def p1056 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1253,1257],pInitial_sound a h (1,19,18,20) _ (by decide) (by decide)⟩

def p1057 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1253,1259],pInitial_sound a h (1,19,18,21) _ (by decide) (by decide)⟩

def p1058 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1257,1259],pInitial_sound a h (1,19,20,21) _ (by decide) (by decide)⟩

def p1059 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1257,1261],pInitial_sound a h (1,19,20,22) _ (by decide) (by decide)⟩

def p1060 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1257,1263],pInitial_sound a h (1,19,20,23) _ (by decide) (by decide)⟩

def p1061 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1259,1261],pInitial_sound a h (1,19,21,22) _ (by decide) (by decide)⟩

def p1062 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1261,1263],pInitial_sound a h (1,19,22,23) _ (by decide) (by decide)⟩

def p1063 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1281,1287],pInitial_sound a h (1,20,0,3) _ (by decide) (by decide)⟩

def p1064 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1281,1291],pInitial_sound a h (1,20,0,5) _ (by decide) (by decide)⟩

def p1065 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1281,1309],pInitial_sound a h (1,20,0,14) _ (by decide) (by decide)⟩

def p1066 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1281,1313],pInitial_sound a h (1,20,0,16) _ (by decide) (by decide)⟩

def p1067 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1281,1315],pInitial_sound a h (1,20,0,17) _ (by decide) (by decide)⟩

def p1068 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1281,1323],pInitial_sound a h (1,20,0,21) _ (by decide) (by decide)⟩

def p1069 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1283,1287],pInitial_sound a h (1,20,1,3) _ (by decide) (by decide)⟩

def p1070 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1283,1291],pInitial_sound a h (1,20,1,5) _ (by decide) (by decide)⟩

def p1071 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1283,1309],pInitial_sound a h (1,20,1,14) _ (by decide) (by decide)⟩

def p1072 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1283,1313],pInitial_sound a h (1,20,1,16) _ (by decide) (by decide)⟩

def p1073 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1283,1315],pInitial_sound a h (1,20,1,17) _ (by decide) (by decide)⟩

def p1074 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1285,1287],pInitial_sound a h (1,20,2,3) _ (by decide) (by decide)⟩

def p1075 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1285,1291],pInitial_sound a h (1,20,2,5) _ (by decide) (by decide)⟩

def p1076 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1285,1309],pInitial_sound a h (1,20,2,14) _ (by decide) (by decide)⟩

def p1077 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1285,1313],pInitial_sound a h (1,20,2,16) _ (by decide) (by decide)⟩

def p1078 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1285,1315],pInitial_sound a h (1,20,2,17) _ (by decide) (by decide)⟩

def p1079 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1285,1323],pInitial_sound a h (1,20,2,21) _ (by decide) (by decide)⟩

def p1080 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1287,1289],pInitial_sound a h (1,20,3,4) _ (by decide) (by decide)⟩

def p1081 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1287,1297],pInitial_sound a h (1,20,3,8) _ (by decide) (by decide)⟩

def p1082 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1287,1299],pInitial_sound a h (1,20,3,9) _ (by decide) (by decide)⟩

def p1083 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1287,1301],pInitial_sound a h (1,20,3,10) _ (by decide) (by decide)⟩

def p1084 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1287,1303],pInitial_sound a h (1,20,3,11) _ (by decide) (by decide)⟩

def p1085 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1287,1305],pInitial_sound a h (1,20,3,12) _ (by decide) (by decide)⟩

def p1086 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1287,1307],pInitial_sound a h (1,20,3,13) _ (by decide) (by decide)⟩

def p1087 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1287,1311],pInitial_sound a h (1,20,3,15) _ (by decide) (by decide)⟩

def p1088 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1287,1317],pInitial_sound a h (1,20,3,18) _ (by decide) (by decide)⟩

def p1089 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1287,1323],pInitial_sound a h (1,20,3,21) _ (by decide) (by decide)⟩

def p1090 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1287,1325],pInitial_sound a h (1,20,3,22) _ (by decide) (by decide)⟩

def p1091 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1287,1327],pInitial_sound a h (1,20,3,23) _ (by decide) (by decide)⟩

def p1092 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1289,1291],pInitial_sound a h (1,20,4,5) _ (by decide) (by decide)⟩

def p1093 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1289,1309],pInitial_sound a h (1,20,4,14) _ (by decide) (by decide)⟩

def p1094 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1289,1313],pInitial_sound a h (1,20,4,16) _ (by decide) (by decide)⟩

def p1095 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1289,1315],pInitial_sound a h (1,20,4,17) _ (by decide) (by decide)⟩

def p1096 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1289,1323],pInitial_sound a h (1,20,4,21) _ (by decide) (by decide)⟩

def p1097 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1291,1297],pInitial_sound a h (1,20,5,8) _ (by decide) (by decide)⟩

def p1098 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1291,1299],pInitial_sound a h (1,20,5,9) _ (by decide) (by decide)⟩

def p1099 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1291,1301],pInitial_sound a h (1,20,5,10) _ (by decide) (by decide)⟩

def p1100 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1291,1303],pInitial_sound a h (1,20,5,11) _ (by decide) (by decide)⟩

def p1101 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1291,1305],pInitial_sound a h (1,20,5,12) _ (by decide) (by decide)⟩

def p1102 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1291,1307],pInitial_sound a h (1,20,5,13) _ (by decide) (by decide)⟩

def p1103 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1291,1311],pInitial_sound a h (1,20,5,15) _ (by decide) (by decide)⟩

def p1104 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1291,1317],pInitial_sound a h (1,20,5,18) _ (by decide) (by decide)⟩

def p1105 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1291,1323],pInitial_sound a h (1,20,5,21) _ (by decide) (by decide)⟩

def p1106 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1291,1325],pInitial_sound a h (1,20,5,22) _ (by decide) (by decide)⟩

def p1107 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1291,1327],pInitial_sound a h (1,20,5,23) _ (by decide) (by decide)⟩

def p1108 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1297,1309],pInitial_sound a h (1,20,8,14) _ (by decide) (by decide)⟩

def p1109 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1297,1313],pInitial_sound a h (1,20,8,16) _ (by decide) (by decide)⟩

def p1110 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1297,1315],pInitial_sound a h (1,20,8,17) _ (by decide) (by decide)⟩

def p1111 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1299,1309],pInitial_sound a h (1,20,9,14) _ (by decide) (by decide)⟩

def p1112 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1299,1313],pInitial_sound a h (1,20,9,16) _ (by decide) (by decide)⟩

def p1113 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1299,1315],pInitial_sound a h (1,20,9,17) _ (by decide) (by decide)⟩

def p1114 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1299,1323],pInitial_sound a h (1,20,9,21) _ (by decide) (by decide)⟩

def p1115 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1301,1309],pInitial_sound a h (1,20,10,14) _ (by decide) (by decide)⟩

def p1116 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1301,1313],pInitial_sound a h (1,20,10,16) _ (by decide) (by decide)⟩

def p1117 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1301,1315],pInitial_sound a h (1,20,10,17) _ (by decide) (by decide)⟩

def p1118 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1303,1309],pInitial_sound a h (1,20,11,14) _ (by decide) (by decide)⟩

def p1119 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1303,1313],pInitial_sound a h (1,20,11,16) _ (by decide) (by decide)⟩

def p1120 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1303,1315],pInitial_sound a h (1,20,11,17) _ (by decide) (by decide)⟩

def p1121 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1303,1323],pInitial_sound a h (1,20,11,21) _ (by decide) (by decide)⟩

def p1122 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1305,1309],pInitial_sound a h (1,20,12,14) _ (by decide) (by decide)⟩

def p1123 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1305,1313],pInitial_sound a h (1,20,12,16) _ (by decide) (by decide)⟩

def p1124 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1305,1315],pInitial_sound a h (1,20,12,17) _ (by decide) (by decide)⟩

def p1125 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1307,1309],pInitial_sound a h (1,20,13,14) _ (by decide) (by decide)⟩

def p1126 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1307,1313],pInitial_sound a h (1,20,13,16) _ (by decide) (by decide)⟩

def p1127 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1307,1315],pInitial_sound a h (1,20,13,17) _ (by decide) (by decide)⟩

def p1128 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1307,1323],pInitial_sound a h (1,20,13,21) _ (by decide) (by decide)⟩

def p1129 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1309,1311],pInitial_sound a h (1,20,14,15) _ (by decide) (by decide)⟩

def p1130 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1309,1317],pInitial_sound a h (1,20,14,18) _ (by decide) (by decide)⟩

def p1131 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1309,1323],pInitial_sound a h (1,20,14,21) _ (by decide) (by decide)⟩

def p1132 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1309,1325],pInitial_sound a h (1,20,14,22) _ (by decide) (by decide)⟩

def p1133 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1309,1327],pInitial_sound a h (1,20,14,23) _ (by decide) (by decide)⟩

def p1134 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1311,1313],pInitial_sound a h (1,20,15,16) _ (by decide) (by decide)⟩

def p1135 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1311,1315],pInitial_sound a h (1,20,15,17) _ (by decide) (by decide)⟩

def p1136 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1311,1323],pInitial_sound a h (1,20,15,21) _ (by decide) (by decide)⟩

def p1137 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1313,1317],pInitial_sound a h (1,20,16,18) _ (by decide) (by decide)⟩

def p1138 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1313,1323],pInitial_sound a h (1,20,16,21) _ (by decide) (by decide)⟩

def p1139 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1313,1325],pInitial_sound a h (1,20,16,22) _ (by decide) (by decide)⟩

def p1140 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1313,1327],pInitial_sound a h (1,20,16,23) _ (by decide) (by decide)⟩

def p1141 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1315,1317],pInitial_sound a h (1,20,17,18) _ (by decide) (by decide)⟩

def p1142 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1315,1323],pInitial_sound a h (1,20,17,21) _ (by decide) (by decide)⟩

def p1143 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1315,1325],pInitial_sound a h (1,20,17,22) _ (by decide) (by decide)⟩

def p1144 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1315,1327],pInitial_sound a h (1,20,17,23) _ (by decide) (by decide)⟩

def p1145 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1317,1323],pInitial_sound a h (1,20,18,21) _ (by decide) (by decide)⟩

def p1146 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1319,1323],pInitial_sound a h (1,20,19,21) _ (by decide) (by decide)⟩

def p1147 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1323,1327],pInitial_sound a h (1,20,21,23) _ (by decide) (by decide)⟩

def p1148 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1345,1351],pInitial_sound a h (1,21,0,3) _ (by decide) (by decide)⟩

def p1149 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1345,1355],pInitial_sound a h (1,21,0,5) _ (by decide) (by decide)⟩

def p1150 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1345,1357],pInitial_sound a h (1,21,0,6) _ (by decide) (by decide)⟩

def p1151 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1345,1359],pInitial_sound a h (1,21,0,7) _ (by decide) (by decide)⟩

def p1152 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1345,1373],pInitial_sound a h (1,21,0,14) _ (by decide) (by decide)⟩

def p1153 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1345,1377],pInitial_sound a h (1,21,0,16) _ (by decide) (by decide)⟩

def p1154 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1345,1381],pInitial_sound a h (1,21,0,18) _ (by decide) (by decide)⟩

def p1155 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1345,1385],pInitial_sound a h (1,21,0,20) _ (by decide) (by decide)⟩

def p1156 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1345,1389],pInitial_sound a h (1,21,0,22) _ (by decide) (by decide)⟩

def p1157 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1345,1391],pInitial_sound a h (1,21,0,23) _ (by decide) (by decide)⟩

def p1158 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1347,1351],pInitial_sound a h (1,21,1,3) _ (by decide) (by decide)⟩

def p1159 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1347,1355],pInitial_sound a h (1,21,1,5) _ (by decide) (by decide)⟩

def p1160 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1347,1357],pInitial_sound a h (1,21,1,6) _ (by decide) (by decide)⟩

def p1161 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1347,1359],pInitial_sound a h (1,21,1,7) _ (by decide) (by decide)⟩

def p1162 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1347,1377],pInitial_sound a h (1,21,1,16) _ (by decide) (by decide)⟩

def p1163 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1347,1381],pInitial_sound a h (1,21,1,18) _ (by decide) (by decide)⟩

def p1164 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1347,1385],pInitial_sound a h (1,21,1,20) _ (by decide) (by decide)⟩

def p1165 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1349,1351],pInitial_sound a h (1,21,2,3) _ (by decide) (by decide)⟩

def p1166 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1349,1355],pInitial_sound a h (1,21,2,5) _ (by decide) (by decide)⟩

def p1167 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1349,1357],pInitial_sound a h (1,21,2,6) _ (by decide) (by decide)⟩

def p1168 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1349,1359],pInitial_sound a h (1,21,2,7) _ (by decide) (by decide)⟩

def p1169 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1349,1373],pInitial_sound a h (1,21,2,14) _ (by decide) (by decide)⟩

def p1170 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1349,1377],pInitial_sound a h (1,21,2,16) _ (by decide) (by decide)⟩

def p1171 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1349,1381],pInitial_sound a h (1,21,2,18) _ (by decide) (by decide)⟩

def p1172 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1349,1385],pInitial_sound a h (1,21,2,20) _ (by decide) (by decide)⟩

def p1173 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1349,1389],pInitial_sound a h (1,21,2,22) _ (by decide) (by decide)⟩

def p1174 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1349,1391],pInitial_sound a h (1,21,2,23) _ (by decide) (by decide)⟩

def p1175 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1351,1353],pInitial_sound a h (1,21,3,4) _ (by decide) (by decide)⟩

def p1176 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1351,1357],pInitial_sound a h (1,21,3,6) _ (by decide) (by decide)⟩

def p1177 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1351,1365],pInitial_sound a h (1,21,3,10) _ (by decide) (by decide)⟩

def p1178 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1351,1367],pInitial_sound a h (1,21,3,11) _ (by decide) (by decide)⟩

def p1179 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1351,1369],pInitial_sound a h (1,21,3,12) _ (by decide) (by decide)⟩

def p1180 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1351,1373],pInitial_sound a h (1,21,3,14) _ (by decide) (by decide)⟩

def p1181 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1351,1375],pInitial_sound a h (1,21,3,15) _ (by decide) (by decide)⟩

def p1182 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1351,1383],pInitial_sound a h (1,21,3,19) _ (by decide) (by decide)⟩

def p1183 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1351,1389],pInitial_sound a h (1,21,3,22) _ (by decide) (by decide)⟩

def p1184 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1351,1391],pInitial_sound a h (1,21,3,23) _ (by decide) (by decide)⟩

def p1185 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1353,1355],pInitial_sound a h (1,21,4,5) _ (by decide) (by decide)⟩

def p1186 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1353,1357],pInitial_sound a h (1,21,4,6) _ (by decide) (by decide)⟩

def p1187 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1353,1359],pInitial_sound a h (1,21,4,7) _ (by decide) (by decide)⟩

def p1188 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1353,1373],pInitial_sound a h (1,21,4,14) _ (by decide) (by decide)⟩

def p1189 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1353,1377],pInitial_sound a h (1,21,4,16) _ (by decide) (by decide)⟩

def p1190 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1353,1381],pInitial_sound a h (1,21,4,18) _ (by decide) (by decide)⟩

def p1191 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1353,1385],pInitial_sound a h (1,21,4,20) _ (by decide) (by decide)⟩

def p1192 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1353,1389],pInitial_sound a h (1,21,4,22) _ (by decide) (by decide)⟩

def p1193 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1353,1391],pInitial_sound a h (1,21,4,23) _ (by decide) (by decide)⟩

def p1194 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1355,1357],pInitial_sound a h (1,21,5,6) _ (by decide) (by decide)⟩

def p1195 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1355,1365],pInitial_sound a h (1,21,5,10) _ (by decide) (by decide)⟩

def p1196 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1355,1367],pInitial_sound a h (1,21,5,11) _ (by decide) (by decide)⟩

def p1197 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1355,1369],pInitial_sound a h (1,21,5,12) _ (by decide) (by decide)⟩

def p1198 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1355,1373],pInitial_sound a h (1,21,5,14) _ (by decide) (by decide)⟩

def p1199 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1355,1375],pInitial_sound a h (1,21,5,15) _ (by decide) (by decide)⟩

def p1200 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1355,1383],pInitial_sound a h (1,21,5,19) _ (by decide) (by decide)⟩

def p1201 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1355,1389],pInitial_sound a h (1,21,5,22) _ (by decide) (by decide)⟩

def p1202 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1357,1359],pInitial_sound a h (1,21,6,7) _ (by decide) (by decide)⟩

def p1203 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1357,1365],pInitial_sound a h (1,21,6,10) _ (by decide) (by decide)⟩

def p1204 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1357,1367],pInitial_sound a h (1,21,6,11) _ (by decide) (by decide)⟩

def p1205 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1357,1369],pInitial_sound a h (1,21,6,12) _ (by decide) (by decide)⟩

def p1206 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1357,1371],pInitial_sound a h (1,21,6,13) _ (by decide) (by decide)⟩

def p1207 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1357,1373],pInitial_sound a h (1,21,6,14) _ (by decide) (by decide)⟩

def p1208 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1357,1375],pInitial_sound a h (1,21,6,15) _ (by decide) (by decide)⟩

def p1209 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1357,1377],pInitial_sound a h (1,21,6,16) _ (by decide) (by decide)⟩

def p1210 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1357,1381],pInitial_sound a h (1,21,6,18) _ (by decide) (by decide)⟩

def p1211 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1357,1383],pInitial_sound a h (1,21,6,19) _ (by decide) (by decide)⟩

def p1212 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1357,1385],pInitial_sound a h (1,21,6,20) _ (by decide) (by decide)⟩

def p1213 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1357,1389],pInitial_sound a h (1,21,6,22) _ (by decide) (by decide)⟩

def p1214 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1357,1391],pInitial_sound a h (1,21,6,23) _ (by decide) (by decide)⟩

def p1215 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1359,1365],pInitial_sound a h (1,21,7,10) _ (by decide) (by decide)⟩

def p1216 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1359,1367],pInitial_sound a h (1,21,7,11) _ (by decide) (by decide)⟩

def p1217 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1359,1369],pInitial_sound a h (1,21,7,12) _ (by decide) (by decide)⟩

def p1218 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1359,1373],pInitial_sound a h (1,21,7,14) _ (by decide) (by decide)⟩

def p1219 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1359,1375],pInitial_sound a h (1,21,7,15) _ (by decide) (by decide)⟩

def p1220 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1359,1383],pInitial_sound a h (1,21,7,19) _ (by decide) (by decide)⟩

def p1221 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1359,1389],pInitial_sound a h (1,21,7,22) _ (by decide) (by decide)⟩

def p1222 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1359,1391],pInitial_sound a h (1,21,7,23) _ (by decide) (by decide)⟩

def p1223 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1365,1377],pInitial_sound a h (1,21,10,16) _ (by decide) (by decide)⟩

def p1224 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1365,1381],pInitial_sound a h (1,21,10,18) _ (by decide) (by decide)⟩

def p1225 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1365,1385],pInitial_sound a h (1,21,10,20) _ (by decide) (by decide)⟩

def p1226 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1367,1373],pInitial_sound a h (1,21,11,14) _ (by decide) (by decide)⟩

def p1227 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1367,1377],pInitial_sound a h (1,21,11,16) _ (by decide) (by decide)⟩

def p1228 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1367,1381],pInitial_sound a h (1,21,11,18) _ (by decide) (by decide)⟩

def p1229 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1367,1385],pInitial_sound a h (1,21,11,20) _ (by decide) (by decide)⟩

def p1230 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1367,1389],pInitial_sound a h (1,21,11,22) _ (by decide) (by decide)⟩

def p1231 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1367,1391],pInitial_sound a h (1,21,11,23) _ (by decide) (by decide)⟩

def p1232 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1369,1377],pInitial_sound a h (1,21,12,16) _ (by decide) (by decide)⟩

def p1233 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1369,1381],pInitial_sound a h (1,21,12,18) _ (by decide) (by decide)⟩

def p1234 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1369,1385],pInitial_sound a h (1,21,12,20) _ (by decide) (by decide)⟩

def p1235 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1369,1391],pInitial_sound a h (1,21,12,23) _ (by decide) (by decide)⟩

def p1236 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1371,1373],pInitial_sound a h (1,21,13,14) _ (by decide) (by decide)⟩

def p1237 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1371,1389],pInitial_sound a h (1,21,13,22) _ (by decide) (by decide)⟩

def p1238 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1373,1375],pInitial_sound a h (1,21,14,15) _ (by decide) (by decide)⟩

def p1239 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1373,1377],pInitial_sound a h (1,21,14,16) _ (by decide) (by decide)⟩

def p1240 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1373,1379],pInitial_sound a h (1,21,14,17) _ (by decide) (by decide)⟩

def p1241 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1373,1381],pInitial_sound a h (1,21,14,18) _ (by decide) (by decide)⟩

def p1242 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1373,1383],pInitial_sound a h (1,21,14,19) _ (by decide) (by decide)⟩

def p1243 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1375,1377],pInitial_sound a h (1,21,15,16) _ (by decide) (by decide)⟩

def p1244 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1375,1381],pInitial_sound a h (1,21,15,18) _ (by decide) (by decide)⟩

def p1245 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1375,1385],pInitial_sound a h (1,21,15,20) _ (by decide) (by decide)⟩

def p1246 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1375,1389],pInitial_sound a h (1,21,15,22) _ (by decide) (by decide)⟩

def p1247 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1375,1391],pInitial_sound a h (1,21,15,23) _ (by decide) (by decide)⟩

def p1248 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1377,1383],pInitial_sound a h (1,21,16,19) _ (by decide) (by decide)⟩

def p1249 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1377,1389],pInitial_sound a h (1,21,16,22) _ (by decide) (by decide)⟩

def p1250 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1377,1391],pInitial_sound a h (1,21,16,23) _ (by decide) (by decide)⟩

def p1251 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1379,1389],pInitial_sound a h (1,21,17,22) _ (by decide) (by decide)⟩

def p1252 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1381,1383],pInitial_sound a h (1,21,18,19) _ (by decide) (by decide)⟩

def p1253 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1381,1389],pInitial_sound a h (1,21,18,22) _ (by decide) (by decide)⟩

def p1254 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1381,1391],pInitial_sound a h (1,21,18,23) _ (by decide) (by decide)⟩

def p1255 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1383,1385],pInitial_sound a h (1,21,19,20) _ (by decide) (by decide)⟩

def p1256 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1383,1389],pInitial_sound a h (1,21,19,22) _ (by decide) (by decide)⟩

def p1257 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1389,1391],pInitial_sound a h (1,21,22,23) _ (by decide) (by decide)⟩

def p1258 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1409,1411],pInitial_sound a h (1,22,0,1) _ (by decide) (by decide)⟩

def p1259 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1409,1415],pInitial_sound a h (1,22,0,3) _ (by decide) (by decide)⟩

def p1260 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1409,1419],pInitial_sound a h (1,22,0,5) _ (by decide) (by decide)⟩

def p1261 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1409,1423],pInitial_sound a h (1,22,0,7) _ (by decide) (by decide)⟩

def p1262 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1409,1437],pInitial_sound a h (1,22,0,14) _ (by decide) (by decide)⟩

def p1263 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1409,1441],pInitial_sound a h (1,22,0,16) _ (by decide) (by decide)⟩

def p1264 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1409,1443],pInitial_sound a h (1,22,0,17) _ (by decide) (by decide)⟩

def p1265 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1409,1447],pInitial_sound a h (1,22,0,19) _ (by decide) (by decide)⟩

def p1266 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1409,1449],pInitial_sound a h (1,22,0,20) _ (by decide) (by decide)⟩

def p1267 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1409,1451],pInitial_sound a h (1,22,0,21) _ (by decide) (by decide)⟩

def p1268 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1409,1455],pInitial_sound a h (1,22,0,23) _ (by decide) (by decide)⟩

def p1269 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1411,1413],pInitial_sound a h (1,22,1,2) _ (by decide) (by decide)⟩

def p1270 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1411,1415],pInitial_sound a h (1,22,1,3) _ (by decide) (by decide)⟩

def p1271 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1411,1419],pInitial_sound a h (1,22,1,5) _ (by decide) (by decide)⟩

def p1272 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1411,1423],pInitial_sound a h (1,22,1,7) _ (by decide) (by decide)⟩

def p1273 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1411,1431],pInitial_sound a h (1,22,1,11) _ (by decide) (by decide)⟩

def p1274 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1411,1433],pInitial_sound a h (1,22,1,12) _ (by decide) (by decide)⟩

def p1275 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1411,1435],pInitial_sound a h (1,22,1,13) _ (by decide) (by decide)⟩

def p1276 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1411,1437],pInitial_sound a h (1,22,1,14) _ (by decide) (by decide)⟩

def p1277 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1411,1441],pInitial_sound a h (1,22,1,16) _ (by decide) (by decide)⟩

def p1278 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1411,1443],pInitial_sound a h (1,22,1,17) _ (by decide) (by decide)⟩

def p1279 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1411,1447],pInitial_sound a h (1,22,1,19) _ (by decide) (by decide)⟩

def p1280 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1411,1449],pInitial_sound a h (1,22,1,20) _ (by decide) (by decide)⟩

def p1281 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1411,1451],pInitial_sound a h (1,22,1,21) _ (by decide) (by decide)⟩

def p1282 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1411,1455],pInitial_sound a h (1,22,1,23) _ (by decide) (by decide)⟩

def p1283 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1413,1419],pInitial_sound a h (1,22,2,5) _ (by decide) (by decide)⟩

def p1284 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1413,1423],pInitial_sound a h (1,22,2,7) _ (by decide) (by decide)⟩

def p1285 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1413,1437],pInitial_sound a h (1,22,2,14) _ (by decide) (by decide)⟩

def p1286 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1413,1449],pInitial_sound a h (1,22,2,20) _ (by decide) (by decide)⟩

def p1287 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1413,1451],pInitial_sound a h (1,22,2,21) _ (by decide) (by decide)⟩

def p1288 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1413,1455],pInitial_sound a h (1,22,2,23) _ (by decide) (by decide)⟩

def p1289 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1415,1431],pInitial_sound a h (1,22,3,11) _ (by decide) (by decide)⟩

def p1290 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1415,1437],pInitial_sound a h (1,22,3,14) _ (by decide) (by decide)⟩

def p1291 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1415,1447],pInitial_sound a h (1,22,3,19) _ (by decide) (by decide)⟩

def p1292 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1415,1449],pInitial_sound a h (1,22,3,20) _ (by decide) (by decide)⟩

def p1293 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1415,1451],pInitial_sound a h (1,22,3,21) _ (by decide) (by decide)⟩

def p1294 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1415,1455],pInitial_sound a h (1,22,3,23) _ (by decide) (by decide)⟩

def p1295 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1417,1419],pInitial_sound a h (1,22,4,5) _ (by decide) (by decide)⟩

def p1296 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1417,1423],pInitial_sound a h (1,22,4,7) _ (by decide) (by decide)⟩

def p1297 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1417,1449],pInitial_sound a h (1,22,4,20) _ (by decide) (by decide)⟩

def p1298 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1417,1451],pInitial_sound a h (1,22,4,21) _ (by decide) (by decide)⟩

def p1299 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1419,1421],pInitial_sound a h (1,22,5,6) _ (by decide) (by decide)⟩

def p1300 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1419,1431],pInitial_sound a h (1,22,5,11) _ (by decide) (by decide)⟩

def p1301 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1419,1433],pInitial_sound a h (1,22,5,12) _ (by decide) (by decide)⟩

def p1302 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1419,1435],pInitial_sound a h (1,22,5,13) _ (by decide) (by decide)⟩

def p1303 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1419,1437],pInitial_sound a h (1,22,5,14) _ (by decide) (by decide)⟩

def p1304 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1419,1439],pInitial_sound a h (1,22,5,15) _ (by decide) (by decide)⟩

def p1305 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1419,1443],pInitial_sound a h (1,22,5,17) _ (by decide) (by decide)⟩

def p1306 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1419,1445],pInitial_sound a h (1,22,5,18) _ (by decide) (by decide)⟩

def p1307 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1419,1447],pInitial_sound a h (1,22,5,19) _ (by decide) (by decide)⟩

def p1308 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1419,1451],pInitial_sound a h (1,22,5,21) _ (by decide) (by decide)⟩

def p1309 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1419,1455],pInitial_sound a h (1,22,5,23) _ (by decide) (by decide)⟩

def p1310 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1421,1423],pInitial_sound a h (1,22,6,7) _ (by decide) (by decide)⟩

def p1311 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1421,1449],pInitial_sound a h (1,22,6,20) _ (by decide) (by decide)⟩

def p1312 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1421,1451],pInitial_sound a h (1,22,6,21) _ (by decide) (by decide)⟩

def p1313 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1423,1431],pInitial_sound a h (1,22,7,11) _ (by decide) (by decide)⟩

def p1314 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1423,1433],pInitial_sound a h (1,22,7,12) _ (by decide) (by decide)⟩

def p1315 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1423,1435],pInitial_sound a h (1,22,7,13) _ (by decide) (by decide)⟩

def p1316 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1423,1437],pInitial_sound a h (1,22,7,14) _ (by decide) (by decide)⟩

def p1317 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1423,1439],pInitial_sound a h (1,22,7,15) _ (by decide) (by decide)⟩

def p1318 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1423,1443],pInitial_sound a h (1,22,7,17) _ (by decide) (by decide)⟩

def p1319 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1423,1445],pInitial_sound a h (1,22,7,18) _ (by decide) (by decide)⟩

def p1320 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1423,1447],pInitial_sound a h (1,22,7,19) _ (by decide) (by decide)⟩

def p1321 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1423,1455],pInitial_sound a h (1,22,7,23) _ (by decide) (by decide)⟩

def p1322 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1431,1433],pInitial_sound a h (1,22,11,12) _ (by decide) (by decide)⟩

def p1323 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1431,1437],pInitial_sound a h (1,22,11,14) _ (by decide) (by decide)⟩

def p1324 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1431,1441],pInitial_sound a h (1,22,11,16) _ (by decide) (by decide)⟩

def p1325 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1431,1443],pInitial_sound a h (1,22,11,17) _ (by decide) (by decide)⟩

def p1326 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1431,1447],pInitial_sound a h (1,22,11,19) _ (by decide) (by decide)⟩

def p1327 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1431,1449],pInitial_sound a h (1,22,11,20) _ (by decide) (by decide)⟩

def p1328 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1431,1451],pInitial_sound a h (1,22,11,21) _ (by decide) (by decide)⟩

def p1329 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1431,1455],pInitial_sound a h (1,22,11,23) _ (by decide) (by decide)⟩

def p1330 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1433,1437],pInitial_sound a h (1,22,12,14) _ (by decide) (by decide)⟩

def p1331 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1433,1449],pInitial_sound a h (1,22,12,20) _ (by decide) (by decide)⟩

def p1332 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1433,1451],pInitial_sound a h (1,22,12,21) _ (by decide) (by decide)⟩

def p1333 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1433,1455],pInitial_sound a h (1,22,12,23) _ (by decide) (by decide)⟩

def p1334 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1435,1437],pInitial_sound a h (1,22,13,14) _ (by decide) (by decide)⟩

def p1335 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1435,1449],pInitial_sound a h (1,22,13,20) _ (by decide) (by decide)⟩

def p1336 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1435,1451],pInitial_sound a h (1,22,13,21) _ (by decide) (by decide)⟩

def p1337 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1435,1455],pInitial_sound a h (1,22,13,23) _ (by decide) (by decide)⟩

def p1338 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1437,1439],pInitial_sound a h (1,22,14,15) _ (by decide) (by decide)⟩

def p1339 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1437,1443],pInitial_sound a h (1,22,14,17) _ (by decide) (by decide)⟩

def p1340 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1437,1445],pInitial_sound a h (1,22,14,18) _ (by decide) (by decide)⟩

def p1341 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1437,1447],pInitial_sound a h (1,22,14,19) _ (by decide) (by decide)⟩

def p1342 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1437,1449],pInitial_sound a h (1,22,14,20) _ (by decide) (by decide)⟩

def p1343 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1437,1451],pInitial_sound a h (1,22,14,21) _ (by decide) (by decide)⟩

def p1344 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1437,1455],pInitial_sound a h (1,22,14,23) _ (by decide) (by decide)⟩

def p1345 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1439,1449],pInitial_sound a h (1,22,15,20) _ (by decide) (by decide)⟩

def p1346 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1439,1451],pInitial_sound a h (1,22,15,21) _ (by decide) (by decide)⟩

def p1347 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1441,1455],pInitial_sound a h (1,22,16,23) _ (by decide) (by decide)⟩

def p1348 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1443,1449],pInitial_sound a h (1,22,17,20) _ (by decide) (by decide)⟩

def p1349 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1443,1451],pInitial_sound a h (1,22,17,21) _ (by decide) (by decide)⟩

def p1350 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1443,1455],pInitial_sound a h (1,22,17,23) _ (by decide) (by decide)⟩

def p1351 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1445,1449],pInitial_sound a h (1,22,18,20) _ (by decide) (by decide)⟩

def p1352 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1445,1451],pInitial_sound a h (1,22,18,21) _ (by decide) (by decide)⟩

def p1353 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1447,1449],pInitial_sound a h (1,22,19,20) _ (by decide) (by decide)⟩

def p1354 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1447,1451],pInitial_sound a h (1,22,19,21) _ (by decide) (by decide)⟩

def p1355 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1447,1455],pInitial_sound a h (1,22,19,23) _ (by decide) (by decide)⟩

def p1356 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1449,1455],pInitial_sound a h (1,22,20,23) _ (by decide) (by decide)⟩

def p1357 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1451,1455],pInitial_sound a h (1,22,21,23) _ (by decide) (by decide)⟩

def p1358 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1475,1479],pInitial_sound a h (1,23,1,3) _ (by decide) (by decide)⟩

def p1359 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1475,1483],pInitial_sound a h (1,23,1,5) _ (by decide) (by decide)⟩

def p1360 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1475,1485],pInitial_sound a h (1,23,1,6) _ (by decide) (by decide)⟩

def p1361 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1475,1487],pInitial_sound a h (1,23,1,7) _ (by decide) (by decide)⟩

def p1362 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1475,1489],pInitial_sound a h (1,23,1,8) _ (by decide) (by decide)⟩

def p1363 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1475,1491],pInitial_sound a h (1,23,1,9) _ (by decide) (by decide)⟩

def p1364 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1475,1499],pInitial_sound a h (1,23,1,13) _ (by decide) (by decide)⟩

def p1365 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1475,1505],pInitial_sound a h (1,23,1,16) _ (by decide) (by decide)⟩

def p1366 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1475,1507],pInitial_sound a h (1,23,1,17) _ (by decide) (by decide)⟩

def p1367 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1475,1509],pInitial_sound a h (1,23,1,18) _ (by decide) (by decide)⟩

def p1368 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1475,1513],pInitial_sound a h (1,23,1,20) _ (by decide) (by decide)⟩

def p1369 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1475,1515],pInitial_sound a h (1,23,1,21) _ (by decide) (by decide)⟩

def p1370 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1475,1517],pInitial_sound a h (1,23,1,22) _ (by decide) (by decide)⟩

def p1371 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1477,1479],pInitial_sound a h (1,23,2,3) _ (by decide) (by decide)⟩

def p1372 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1477,1481],pInitial_sound a h (1,23,2,4) _ (by decide) (by decide)⟩

def p1373 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1477,1483],pInitial_sound a h (1,23,2,5) _ (by decide) (by decide)⟩

def p1374 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1477,1485],pInitial_sound a h (1,23,2,6) _ (by decide) (by decide)⟩

def p1375 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1477,1487],pInitial_sound a h (1,23,2,7) _ (by decide) (by decide)⟩

def p1376 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1477,1489],pInitial_sound a h (1,23,2,8) _ (by decide) (by decide)⟩

def p1377 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1477,1491],pInitial_sound a h (1,23,2,9) _ (by decide) (by decide)⟩

def p1378 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1477,1495],pInitial_sound a h (1,23,2,11) _ (by decide) (by decide)⟩

def p1379 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1477,1497],pInitial_sound a h (1,23,2,12) _ (by decide) (by decide)⟩

def p1380 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1477,1499],pInitial_sound a h (1,23,2,13) _ (by decide) (by decide)⟩

def p1381 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1477,1501],pInitial_sound a h (1,23,2,14) _ (by decide) (by decide)⟩

def p1382 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1477,1503],pInitial_sound a h (1,23,2,15) _ (by decide) (by decide)⟩

def p1383 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1477,1505],pInitial_sound a h (1,23,2,16) _ (by decide) (by decide)⟩

def p1384 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1477,1507],pInitial_sound a h (1,23,2,17) _ (by decide) (by decide)⟩

def p1385 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1477,1509],pInitial_sound a h (1,23,2,18) _ (by decide) (by decide)⟩

def p1386 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1477,1511],pInitial_sound a h (1,23,2,19) _ (by decide) (by decide)⟩

def p1387 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1477,1513],pInitial_sound a h (1,23,2,20) _ (by decide) (by decide)⟩

def p1388 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1477,1515],pInitial_sound a h (1,23,2,21) _ (by decide) (by decide)⟩

def p1389 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1477,1517],pInitial_sound a h (1,23,2,22) _ (by decide) (by decide)⟩

def p1390 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1479,1481],pInitial_sound a h (1,23,3,4) _ (by decide) (by decide)⟩

def p1391 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1479,1485],pInitial_sound a h (1,23,3,6) _ (by decide) (by decide)⟩

def p1392 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1479,1489],pInitial_sound a h (1,23,3,8) _ (by decide) (by decide)⟩

def p1393 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1479,1495],pInitial_sound a h (1,23,3,11) _ (by decide) (by decide)⟩

def p1394 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1479,1497],pInitial_sound a h (1,23,3,12) _ (by decide) (by decide)⟩

def p1395 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1479,1501],pInitial_sound a h (1,23,3,14) _ (by decide) (by decide)⟩

def p1396 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1479,1503],pInitial_sound a h (1,23,3,15) _ (by decide) (by decide)⟩

def p1397 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1479,1511],pInitial_sound a h (1,23,3,19) _ (by decide) (by decide)⟩

def p1398 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1479,1517],pInitial_sound a h (1,23,3,22) _ (by decide) (by decide)⟩

def p1399 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1481,1483],pInitial_sound a h (1,23,4,5) _ (by decide) (by decide)⟩

def p1400 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1481,1485],pInitial_sound a h (1,23,4,6) _ (by decide) (by decide)⟩

def p1401 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1481,1487],pInitial_sound a h (1,23,4,7) _ (by decide) (by decide)⟩

def p1402 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1481,1489],pInitial_sound a h (1,23,4,8) _ (by decide) (by decide)⟩

def p1403 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1481,1491],pInitial_sound a h (1,23,4,9) _ (by decide) (by decide)⟩

def p1404 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1481,1495],pInitial_sound a h (1,23,4,11) _ (by decide) (by decide)⟩

def p1405 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1481,1497],pInitial_sound a h (1,23,4,12) _ (by decide) (by decide)⟩

def p1406 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1481,1499],pInitial_sound a h (1,23,4,13) _ (by decide) (by decide)⟩

def p1407 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1481,1505],pInitial_sound a h (1,23,4,16) _ (by decide) (by decide)⟩

def p1408 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1481,1507],pInitial_sound a h (1,23,4,17) _ (by decide) (by decide)⟩

def p1409 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1481,1509],pInitial_sound a h (1,23,4,18) _ (by decide) (by decide)⟩

def p1410 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1481,1513],pInitial_sound a h (1,23,4,20) _ (by decide) (by decide)⟩

def p1411 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1481,1515],pInitial_sound a h (1,23,4,21) _ (by decide) (by decide)⟩

def p1412 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1481,1517],pInitial_sound a h (1,23,4,22) _ (by decide) (by decide)⟩

def p1413 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1483,1485],pInitial_sound a h (1,23,5,6) _ (by decide) (by decide)⟩

def p1414 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1483,1489],pInitial_sound a h (1,23,5,8) _ (by decide) (by decide)⟩

def p1415 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1483,1495],pInitial_sound a h (1,23,5,11) _ (by decide) (by decide)⟩

def p1416 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1483,1497],pInitial_sound a h (1,23,5,12) _ (by decide) (by decide)⟩

def p1417 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1483,1501],pInitial_sound a h (1,23,5,14) _ (by decide) (by decide)⟩

def p1418 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1483,1503],pInitial_sound a h (1,23,5,15) _ (by decide) (by decide)⟩

def p1419 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1483,1507],pInitial_sound a h (1,23,5,17) _ (by decide) (by decide)⟩

def p1420 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1483,1511],pInitial_sound a h (1,23,5,19) _ (by decide) (by decide)⟩

def p1421 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1483,1517],pInitial_sound a h (1,23,5,22) _ (by decide) (by decide)⟩

def p1422 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1485,1487],pInitial_sound a h (1,23,6,7) _ (by decide) (by decide)⟩

def p1423 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1485,1489],pInitial_sound a h (1,23,6,8) _ (by decide) (by decide)⟩

def p1424 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1485,1491],pInitial_sound a h (1,23,6,9) _ (by decide) (by decide)⟩

def p1425 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1485,1495],pInitial_sound a h (1,23,6,11) _ (by decide) (by decide)⟩

def p1426 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1485,1497],pInitial_sound a h (1,23,6,12) _ (by decide) (by decide)⟩

def p1427 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1485,1499],pInitial_sound a h (1,23,6,13) _ (by decide) (by decide)⟩

def p1428 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1485,1501],pInitial_sound a h (1,23,6,14) _ (by decide) (by decide)⟩

def p1429 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1485,1503],pInitial_sound a h (1,23,6,15) _ (by decide) (by decide)⟩

def p1430 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1485,1505],pInitial_sound a h (1,23,6,16) _ (by decide) (by decide)⟩

def p1431 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1485,1507],pInitial_sound a h (1,23,6,17) _ (by decide) (by decide)⟩

def p1432 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1485,1509],pInitial_sound a h (1,23,6,18) _ (by decide) (by decide)⟩

def p1433 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1485,1511],pInitial_sound a h (1,23,6,19) _ (by decide) (by decide)⟩

def p1434 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1485,1513],pInitial_sound a h (1,23,6,20) _ (by decide) (by decide)⟩

def p1435 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1485,1515],pInitial_sound a h (1,23,6,21) _ (by decide) (by decide)⟩

def p1436 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1485,1517],pInitial_sound a h (1,23,6,22) _ (by decide) (by decide)⟩

def p1437 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1487,1489],pInitial_sound a h (1,23,7,8) _ (by decide) (by decide)⟩

def p1438 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1487,1495],pInitial_sound a h (1,23,7,11) _ (by decide) (by decide)⟩

def p1439 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1487,1497],pInitial_sound a h (1,23,7,12) _ (by decide) (by decide)⟩

def p1440 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1487,1501],pInitial_sound a h (1,23,7,14) _ (by decide) (by decide)⟩

def p1441 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1487,1503],pInitial_sound a h (1,23,7,15) _ (by decide) (by decide)⟩

def p1442 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1487,1511],pInitial_sound a h (1,23,7,19) _ (by decide) (by decide)⟩

def p1443 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1487,1517],pInitial_sound a h (1,23,7,22) _ (by decide) (by decide)⟩

def p1444 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1489,1491],pInitial_sound a h (1,23,8,9) _ (by decide) (by decide)⟩

def p1445 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1489,1495],pInitial_sound a h (1,23,8,11) _ (by decide) (by decide)⟩

def p1446 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1489,1497],pInitial_sound a h (1,23,8,12) _ (by decide) (by decide)⟩

def p1447 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1489,1499],pInitial_sound a h (1,23,8,13) _ (by decide) (by decide)⟩

def p1448 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1489,1501],pInitial_sound a h (1,23,8,14) _ (by decide) (by decide)⟩

def p1449 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1489,1503],pInitial_sound a h (1,23,8,15) _ (by decide) (by decide)⟩

def p1450 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1489,1507],pInitial_sound a h (1,23,8,17) _ (by decide) (by decide)⟩

def p1451 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1489,1511],pInitial_sound a h (1,23,8,19) _ (by decide) (by decide)⟩

def p1452 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1489,1513],pInitial_sound a h (1,23,8,20) _ (by decide) (by decide)⟩

def p1453 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1489,1515],pInitial_sound a h (1,23,8,21) _ (by decide) (by decide)⟩

def p1454 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1491,1495],pInitial_sound a h (1,23,9,11) _ (by decide) (by decide)⟩

def p1455 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1491,1501],pInitial_sound a h (1,23,9,14) _ (by decide) (by decide)⟩

def p1456 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1491,1503],pInitial_sound a h (1,23,9,15) _ (by decide) (by decide)⟩

def p1457 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1491,1511],pInitial_sound a h (1,23,9,19) _ (by decide) (by decide)⟩

def p1458 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1491,1517],pInitial_sound a h (1,23,9,22) _ (by decide) (by decide)⟩

def p1459 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1495,1497],pInitial_sound a h (1,23,11,12) _ (by decide) (by decide)⟩

def p1460 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1495,1499],pInitial_sound a h (1,23,11,13) _ (by decide) (by decide)⟩

def p1461 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1495,1503],pInitial_sound a h (1,23,11,15) _ (by decide) (by decide)⟩

def p1462 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1495,1505],pInitial_sound a h (1,23,11,16) _ (by decide) (by decide)⟩

def p1463 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1495,1507],pInitial_sound a h (1,23,11,17) _ (by decide) (by decide)⟩

def p1464 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1495,1509],pInitial_sound a h (1,23,11,18) _ (by decide) (by decide)⟩

def p1465 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1495,1511],pInitial_sound a h (1,23,11,19) _ (by decide) (by decide)⟩

def p1466 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1495,1513],pInitial_sound a h (1,23,11,20) _ (by decide) (by decide)⟩

def p1467 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1495,1515],pInitial_sound a h (1,23,11,21) _ (by decide) (by decide)⟩

def p1468 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1495,1517],pInitial_sound a h (1,23,11,22) _ (by decide) (by decide)⟩

def p1469 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1497,1499],pInitial_sound a h (1,23,12,13) _ (by decide) (by decide)⟩

def p1470 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1497,1503],pInitial_sound a h (1,23,12,15) _ (by decide) (by decide)⟩

def p1471 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1497,1505],pInitial_sound a h (1,23,12,16) _ (by decide) (by decide)⟩

def p1472 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1497,1507],pInitial_sound a h (1,23,12,17) _ (by decide) (by decide)⟩

def p1473 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1497,1509],pInitial_sound a h (1,23,12,18) _ (by decide) (by decide)⟩

def p1474 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1497,1511],pInitial_sound a h (1,23,12,19) _ (by decide) (by decide)⟩

def p1475 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1497,1513],pInitial_sound a h (1,23,12,20) _ (by decide) (by decide)⟩

def p1476 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1497,1517],pInitial_sound a h (1,23,12,22) _ (by decide) (by decide)⟩

def p1477 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1499,1501],pInitial_sound a h (1,23,13,14) _ (by decide) (by decide)⟩

def p1478 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1499,1503],pInitial_sound a h (1,23,13,15) _ (by decide) (by decide)⟩

def p1479 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1499,1507],pInitial_sound a h (1,23,13,17) _ (by decide) (by decide)⟩

def p1480 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1499,1511],pInitial_sound a h (1,23,13,19) _ (by decide) (by decide)⟩

def p1481 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1499,1517],pInitial_sound a h (1,23,13,22) _ (by decide) (by decide)⟩

def p1482 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1501,1505],pInitial_sound a h (1,23,14,16) _ (by decide) (by decide)⟩

def p1483 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1501,1507],pInitial_sound a h (1,23,14,17) _ (by decide) (by decide)⟩

def p1484 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1501,1509],pInitial_sound a h (1,23,14,18) _ (by decide) (by decide)⟩

def p1485 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1501,1513],pInitial_sound a h (1,23,14,20) _ (by decide) (by decide)⟩

def p1486 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1501,1515],pInitial_sound a h (1,23,14,21) _ (by decide) (by decide)⟩

def p1487 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1501,1517],pInitial_sound a h (1,23,14,22) _ (by decide) (by decide)⟩

def p1488 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1503,1505],pInitial_sound a h (1,23,15,16) _ (by decide) (by decide)⟩

def p1489 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1503,1507],pInitial_sound a h (1,23,15,17) _ (by decide) (by decide)⟩

def p1490 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1503,1509],pInitial_sound a h (1,23,15,18) _ (by decide) (by decide)⟩

def p1491 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1503,1513],pInitial_sound a h (1,23,15,20) _ (by decide) (by decide)⟩

def p1492 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1503,1515],pInitial_sound a h (1,23,15,21) _ (by decide) (by decide)⟩

def p1493 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1503,1517],pInitial_sound a h (1,23,15,22) _ (by decide) (by decide)⟩

def p1494 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1505,1511],pInitial_sound a h (1,23,16,19) _ (by decide) (by decide)⟩

def p1495 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1507,1511],pInitial_sound a h (1,23,17,19) _ (by decide) (by decide)⟩

def p1496 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1507,1517],pInitial_sound a h (1,23,17,22) _ (by decide) (by decide)⟩

def p1497 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1509,1511],pInitial_sound a h (1,23,18,19) _ (by decide) (by decide)⟩

def p1498 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1511,1513],pInitial_sound a h (1,23,19,20) _ (by decide) (by decide)⟩

def p1499 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1511,1515],pInitial_sound a h (1,23,19,21) _ (by decide) (by decide)⟩

def p1500 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1511,1517],pInitial_sound a h (1,23,19,22) _ (by decide) (by decide)⟩

def p1501 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1513,1517],pInitial_sound a h (1,23,20,22) _ (by decide) (by decide)⟩

def p1502 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1515,1517],pInitial_sound a h (1,23,21,22) _ (by decide) (by decide)⟩

def p1503 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[576,578,580,584,588,592,598,600,602,606,612,620],pInitial_sound a h (2,12893527,0,0) _ (by decide) (by decide)⟩

def p1504 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[576,578,580,584,588,592,598,600,604,606,614,620],pInitial_sound a h (2,13163863,0,0) _ (by decide) (by decide)⟩

def p1505 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[776,780,784,788,794,798,804,812],pInitial_sound a h (2,4498774,0,0) _ (by decide) (by decide)⟩

def p1506 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[776,780,784,788,796,798,806,812],pInitial_sound a h (2,4769110,0,0) _ (by decide) (by decide)⟩

def p1507 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[896,906,910,914,920,930,936,938,942],pInitial_sound a h (2,5107026,0,0) _ (by decide) (by decide)⟩

def p1508 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[896,906,910,914,918,922,926,928,934,936,938,942],pInitial_sound a h (2,4609362,0,0) _ (by decide) (by decide)⟩

def p1509 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1280,1282,1284,1288,1296,1298,1300,1302,1304,1306,1310,1316,1322,1324,1326],pInitial_sound a h (2,14991319,0,0) _ (by decide) (by decide)⟩

def p1510 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1344,1346,1348,1352,1356,1364,1366,1368,1372,1374,1382,1388,1390],pInitial_sound a h (2,13164375,0,0) _ (by decide) (by decide)⟩

def p1511 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1474,1476,1480,1484,1488,1494,1496,1500,1502,1510,1516],pInitial_sound a h (2,4775255,0,0) _ (by decide) (by decide)⟩

def p1512 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[136,138,140,142,144,146,148,160,162,164,166,168,170,172,174,644,662,664,666,668],pInitial_sound a h (2,30727,0,0) _ (by decide) (by decide)⟩

def p1513 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[128,138,142,146,152,162,168,170,174,776,780,784,788,790,794,796,800,804,806,812],pInitial_sound a h (2,5074262,0,0) _ (by decide) (by decide)⟩

def p1514 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[136,140,144,156,160,166,172,1408,1410,1412,1418,1422,1430,1432,1434,1442,1444,1448,1450,1454],pInitial_sound a h (2,11943591,0,0) _ (by decide) (by decide)⟩

def p1515 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[390,394,410,416,424,426,512,514,516,520,524,532,534,536,540,542,546,548,550,558],pInitial_sound a h (2,13557335,0,0) _ (by decide) (by decide)⟩

def p1516 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[390,394,404,412,416,424,428,644,648,652,658,662,664,666,670,674,676,678,682,686],pInitial_sound a h (2,11450967,0,0) _ (by decide) (by decide)⟩

def p1517 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[384,390,394,402,408,416,424,426,430,776,780,788,790,794,796,798,802,804,806,812],pInitial_sound a h (2,5172310,0,0) _ (by decide) (by decide)⟩

def p1518 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[386,394,402,404,412,424,426,428,430,896,904,908,918,920,922,926,928,930,932,934],pInitial_sound a h (2,15746978,0,0) _ (by decide) (by decide)⟩

def p1519 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[384,386,402,404,406,412,426,428,430,904,906,908,920,922,926,928,930,932,934,936],pInitial_sound a h (2,14700419,0,0) _ (by decide) (by decide)⟩

def p1520 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[386,394,404,412,424,428,896,904,908,914,918,920,922,926,928,930,932,934,938,942],pInitial_sound a h (2,5260706,0,0) _ (by decide) (by decide)⟩

def p1521 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[384,386,388,392,402,404,406,408,410,412,414,416,420,422,426,428,430,1222,1250,1256],pInitial_sound a h (2,15597463,0,0) _ (by decide) (by decide)⟩

def p1522 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[390,394,416,424,426,428,1408,1410,1412,1416,1420,1430,1432,1434,1436,1438,1442,1444,1446,1454],pInitial_sound a h (2,9371223,0,0) _ (by decide) (by decide)⟩

def p1523 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[448,452,454,456,460,466,470,474,478,480,482,484,486,494,896,904,908,912,914,918,922,926,928,930,932,934,938,942],pInitial_sound a h (2,5264546,0,0) _ (by decide) (by decide)⟩

def p1524 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[518,522,526,532,540,546,552,554,644,648,652,656,662,664,666,670,672,676,678,686],pInitial_sound a h (2,9288023,0,0) _ (by decide) (by decide)⟩

def p1525 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[512,518,522,526,536,544,552,554,558,776,780,784,788,790,794,796,798,802,804,806],pInitial_sound a h (2,978262,0,0) _ (by decide) (by decide)⟩

def p1526 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[514,522,526,532,540,552,554,896,904,908,912,918,920,922,926,928,930,932,934,942],pInitial_sound a h (2,7358114,0,0) _ (by decide) (by decide)⟩

def p1527 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[514,532,540,558,896,904,906,908,910,912,918,920,922,926,928,930,932,934,936,938],pInitial_sound a h (2,12600834,0,0) _ (by decide) (by decide)⟩

def p1528 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[576,580,582,584,588,592,598,602,606,608,610,612,614,620,896,904,908,912,916,918,922,926,928,930,932,934,940,942],pInitial_sound a h (2,3166882,0,0) _ (by decide) (by decide)⟩

def p1529 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[650,654,658,662,668,680,682,686,904,908,912,916,920,922,926,928,930,932,934,940],pInitial_sound a h (2,11553443,0,0) _ (by decide) (by decide)⟩

def p1530 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[650,654,658,664,668,680,682,686,904,908,912,916,918,922,926,928,930,932,934,940],pInitial_sound a h (2,11555491,0,0) _ (by decide) (by decide)⟩

def p1531 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[664,668,904,906,908,910,912,914,916,918,922,926,928,930,932,934,936,938,940,942],pInitial_sound a h (2,20483,0,0) _ (by decide) (by decide)⟩

def p1532 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[644,650,654,658,662,664,666,670,672,678,680,682,686,972,976,980,988,994,996,1004],pInitial_sound a h (2,12171943,0,0) _ (by decide) (by decide)⟩

def p1533 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[644,662,664,666,668,670,970,972,974,976,978,980,992,994,996,998,1000,1002,1004,1006],pInitial_sound a h (2,63495,0,0) _ (by decide) (by decide)⟩

def p1534 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[644,648,654,658,662,664,666,670,674,676,678,680,682,686,1222,1232,1236,1244,1248,1260],pInitial_sound a h (2,12499607,0,0) _ (by decide) (by decide)⟩

def p1535 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[644,648,652,656,662,664,666,670,676,684,686,1414,1418,1422,1436,1440,1442,1446,1448,1450],pInitial_sound a h (2,12892503,0,0) _ (by decide) (by decide)⟩

def p1536 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[644,648,652,656,662,664,666,668,670,672,676,684,1414,1418,1422,1442,1446,1448,1450,1454],pInitial_sound a h (2,4585815,0,0) _ (by decide) (by decide)⟩

def p1537 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[780,784,788,790,794,796,798,806,812,960,970,974,978,984,992,994,996,1000,1002,1006],pInitial_sound a h (2,4779334,0,0) _ (by decide) (by decide)⟩

def p1538 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[776,784,788,790,794,796,798,800,804,806,812,1216,1222,1230,1234,1240,1250,1256,1258,1262],pInitial_sound a h (2,5106966,0,0) _ (by decide) (by decide)⟩

def p1539 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[776,780,784,790,794,796,798,800,804,806,812,1408,1414,1418,1422,1432,1442,1448,1450,1454],pInitial_sound a h (2,5106006,0,0) _ (by decide) (by decide)⟩

def p1540 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[896,904,918,920,922,926,928,930,932,934,1218,1230,1232,1234,1236,1244,1256,1258,1260,1262],pInitial_sound a h (2,15747042,0,0) _ (by decide) (by decide)⟩

def p1541 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[904,918,922,926,928,930,932,934,1216,1218,1230,1232,1234,1236,1240,1244,1256,1258,1260,1262],pInitial_sound a h (2,15751139,0,0) _ (by decide) (by decide)⟩

def p1542 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[896,904,910,914,918,920,922,926,928,930,932,934,936,938,942,1218,1232,1236,1244,1260],pInitial_sound a h (2,4212066,0,0) _ (by decide) (by decide)⟩

def p1543 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[896,904,908,912,914,918,922,926,928,930,932,934,942,1344,1348,1350,1352,1356,1366,1370,1374,1376,1378,1380,1382,1390],pInitial_sound a h (2,7361698,0,0) _ (by decide) (by decide)⟩

def p1544 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[896,904,908,912,918,920,922,926,928,930,932,934,940,942,1410,1418,1422,1436,1448,1450],pInitial_sound a h (2,3163810,0,0) _ (by decide) (by decide)⟩

def p1545 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[904,906,908,910,912,920,922,926,928,930,932,934,936,938,940,1408,1410,1430,1436,1454],pInitial_sound a h (2,8408579,0,0) _ (by decide) (by decide)⟩

def p1546 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[896,904,908,912,916,920,922,926,928,930,932,934,940,1476,1478,1480,1484,1488,1496,1498,1502,1504,1506,1508,1510,1516],pInitial_sound a h (2,11553442,0,0) _ (by decide) (by decide)⟩

def p1547 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[896,904,908,912,916,918,922,926,928,930,932,934,940,1476,1478,1480,1484,1488,1494,1498,1502,1504,1506,1508,1510,1516],pInitial_sound a h (2,11555490,0,0) _ (by decide) (by decide)⟩

def p1548 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[972,976,988,992,998,1004,1408,1410,1412,1418,1422,1430,1432,1434,1438,1442,1444,1448,1450,1454],pInitial_sound a h (2,11976359,0,0) _ (by decide) (by decide)⟩

def p1549 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[386,394,404,406,410,412,416,422,424,426,512,516,518,520,524,536,542,546,548,558,896,904,908,914,920,926,930,932,940,942],pInitial_sound a h (2,3763618,0,0) _ (by decide) (by decide)⟩

def p1550 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[128,136,140,144,148,152,156,160,164,172,778,782,786,790,794,802,806,808,810,814,1478,1480,1484,1488,1496,1500,1502,1504,1508,1516],pInitial_sound a h (2,12200614,0,0) _ (by decide) (by decide)⟩

def p1551 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[384,388,390,394,404,408,410,416,420,424,428,896,906,910,912,916,920,922,928,932,936,940,1476,1478,1482,1486,1488,1496,1498,1504,1508,1512,1516],pInitial_sound a h (2,11192914,0,0) _ (by decide) (by decide)⟩

def p1552 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[776,782,786,796,798,802,804,806,808,810,814,1216,1222,1232,1236,1238,1240,1242,1248,1260,1478,1482,1484,1488,1494,1496,1498,1504,1516],pInitial_sound a h (2,12501654,0,0) _ (by decide) (by decide)⟩

def p1553 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[578,586,590,602,604,610,614,616,618,896,904,908,912,914,918,920,926,928,932,940,1344,1348,1350,1352,1356,1366,1368,1374,1376,1380,1388],pInitial_sound a h (2,12215458,0,0) _ (by decide) (by decide)⟩

def p1554 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[390,394,402,412,416,420,424,428,430,1350,1354,1358,1372,1376,1380,1384,1388,1390,1474,1476,1480,1484,1494,1496,1498,1502,1506,1510,1514],pInitial_sound a h (2,2800727,0,0) _ (by decide) (by decide)⟩

def p1555 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[384,390,394,404,408,410,418,424,428,776,780,786,790,796,798,800,804,806,810,814,1478,1482,1486,1488,1496,1498,1506,1512,1516],pInitial_sound a h (2,11389526,0,0) _ (by decide) (by decide)⟩

def p1556 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[776,780,784,790,794,796,798,804,806,812,814,1408,1414,1418,1422,1432,1440,1442,1448,1450,1478,1482,1486,1490,1496,1504,1506,1512,1514],pInitial_sound a h (2,13429078,0,0) _ (by decide) (by decide)⟩

def p1557 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[896,906,910,914,916,918,922,930,936,938,1408,1412,1414,1418,1422,1430,1434,1442,1448,1450,1476,1478,1482,1486,1490,1494,1498,1506,1512,1514],pInitial_sound a h (2,13488466,0,0) _ (by decide) (by decide)⟩

def p1558 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[450,458,468,472,476,482,484,488,492,896,904,908,910,914,918,922,926,928,934,942,1280,1284,1286,1288,1298,1302,1306,1310,1312,1318,1326],pInitial_sound a h (2,7755042,0,0) _ (by decide) (by decide)⟩

def p1559 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[450,458,468,472,474,476,486,488,492,896,904,908,910,914,918,926,928,930,932,942,1280,1284,1286,1288,1298,1302,1310,1312,1314,1316,1326],pInitial_sound a h (2,7894306,0,0) _ (by decide) (by decide)⟩

def p1560 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1222,1230,1244,1248,1250,1258,1286,1290,1308,1312,1314,1322,1344,1346,1348,1352,1364,1366,1368,1370,1374,1380,1382,1384,1388,1390],pInitial_sound a h (2,14466839,0,0) _ (by decide) (by decide)⟩

def p1561 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[778,782,786,790,794,796,798,800,804,808,810,814,960,972,976,980,984,994,998,1004,1478,1480,1484,1488,1496,1506,1510,1516],pInitial_sound a h (2,11922086,0,0) _ (by decide) (by decide)⟩

def p1562 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[778,782,786,794,796,798,802,804,808,810,814,960,972,976,980,982,984,992,998,1004,1478,1480,1484,1488,1494,1496,1504,1510,1516],pInitial_sound a h (2,11985574,0,0) _ (by decide) (by decide)⟩

def p1563 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[512,518,522,526,532,534,536,546,552,554,776,780,784,794,796,798,800,804,806,814,1478,1482,1486,1490,1494,1496,1506,1512,1514,1516],pInitial_sound a h (2,9298262,0,0) _ (by decide) (by decide)⟩

def p1564 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[1222,1232,1234,1248,1252,1260,1262,1350,1354,1356,1376,1380,1388,1390,1474,1476,1480,1486,1494,1496,1498,1500,1502,1506,1510,1512,1514],pInitial_sound a h (2,3865751,0,0) _ (by decide) (by decide)⟩

def p1565 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a :=
  ⟨[896,906,908,912,916,918,922,930,940,1216,1220,1222,1232,1236,1238,1242,1250,1260,1476,1478,1482,1484,1488,1494,1498,1506,1516],pInitial_sound a h (2,12440210,0,0) _ (by decide) (by decide)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1566 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[681,684,686,1414,1418,1422,1436,1440,1442,1446,1448,1450],?_⟩
  apply pRup_cert a _ [p545 h,p553 h,p574 h,p590 h,p606 h,p612 h,p617 h,p629 h,p636 h,p1535 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1567 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[687,970,972,974,976,978,980,992,994,996,998,1000,1002,1004,1006],?_⟩
  apply pRup_cert a _ [p547 h,p609 h,p615 h,p619 h,p628 h,p631 h,p1533 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1568 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[905,936,910,914,930,920,906],?_⟩
  apply pRup_cert a _ [p743 h,p768 h,p769 h,p1507 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1569 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[905],?_⟩
  apply pRup_cert a _ [p762 h,p763 h,p764 h,p765 h,p766 h,p767 h,p1568 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1570 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1451,1436,912,920,922,926,928,930,908,934,936,932,940,906,938,910],?_⟩
  apply pRup_cert a _ [p1267 h,p1281 h,p1328 h,p1357 h,p1569 h,p1545 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1571 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1455,1436,656,662,644,666,652,676,648,686,670,684,1414,1418,1422,664,1450],?_⟩
  apply pRup_cert a _ [p1347 h,p1350 h,p1355 h,p1356 h,p1535 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1572 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1447,1454,912,920,922,926,928,930,908,934,936,932,940,906,938,910,1436],?_⟩
  apply pRup_cert a _ [p1265 h,p1279 h,p1326 h,p1569 h,p1545 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1573 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1411,1450,656,662,644,666,668,652,672,676,648,670,684,1414,1418,1422,664,1454,1446],?_⟩
  apply pRup_cert a _ [p1278 h,p1280 h,p1536 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1574 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1443,1454,912,920,922,926,928,930,908,934,936,932,940,906,938,910,1436,1410],?_⟩
  apply pRup_cert a _ [p1264 h,p1325 h,p1569 h,p1545 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1575 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1436,1422,912,920,922,926,928,930,908,934,936,932,940,906,938,664,656,662,644,666,668,652,672,676,648,670,684,1414,1418,910,686],?_⟩
  apply pRup_cert a _ [p1569 h,p1570 h,p1571 h,p1572 h,p1573 h,p1574 h,p1536 h,p1266 h,p1327 h,p1545 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1576 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1422,1418,656,662,644,666,668,652,672,676,648,670,684,1414,664,912,920,922,926,928,930,908,934,936,932,940,906,938,910,686],?_⟩
  apply pRup_cert a _ [p1575 h,p1339 h,p1341 h,p1342 h,p1343 h,p1344 h,p1536 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1577 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1423,938,912,920,922,926,928,930,908,934,936,932,940,906,910],?_⟩
  apply pRup_cert a _ [p1261 h,p1272 h,p1313 h,p1316 h,p1321 h,p1569 h,p1545 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1578 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[653,932,686,680,668,682,940,908,912,916,920,922,926,930,928,662,934],?_⟩
  apply pRup_cert a _ [p556 h,p570 h,p571 h,p1569 h,p1529 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1579 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[657,932,686,680,668,682,940,908,912,916,920,922,926,930,928,662,934],?_⟩
  apply pRup_cert a _ [p557 h,p577 h,p588 h,p1569 h,p1529 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1580 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1409,664,656,662,1442,652,644,666,676,686,670,684,648,1422,1436,1450,1446],?_⟩
  apply pRup_cert a _ [p1259 h,p1260 h,p1263 h,p1266 h,p1535 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1581 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[651,1410,656,662,686,1436,910,912,920,922,926,928,930,908,934,936,932,940,906,938,1454,652],?_⟩
  apply pRup_cert a _ [p541 h,p548 h,p560 h,p561 h,p562 h,p563 h,p564 h,p566 h,p569 h,p1569 h,p1570 h,p1572 h,p1574 h,p1577 h,p1580 h,p1545 h,p1289 h,p1300 h,p1575 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1582 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[649,650,686,680,668,682,940,662,908,912,916,920,922,926,930,928,932,934],?_⟩
  apply pRup_cert a _ [p549 h,p550 h,p1569 h,p1529 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1583 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[677,650,686,680,668,682,940,662,908,912,916,920,922,926,930,928,932,934],?_⟩
  apply pRup_cert a _ [p585 h,p599 h,p1569 h,p1529 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1584 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[655,648,662,656,668,652,676,912,920,922,926,928,930,908,934,936,932,940,906,938,910,686,1454,1436,1410],?_⟩
  apply pRup_cert a _ [p542 h,p579 h,p580 h,p582 h,p583 h,p587 h,p1569 h,p1570 h,p1572 h,p1574 h,p1577 h,p1580 h,p1545 h,p1289 h,p1300 h,p1575 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1585 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1410,938,668,912,920,922,926,928,930,908,934,936,932,940,906,662,910,686,1454,1436,680,682,916],?_⟩
  apply pRup_cert a _ [p1569 h,p1570 h,p1572 h,p1574 h,p1577 h,p1578 h,p1579 h,p1581 h,p1582 h,p1583 h,p1584 h,p1529 h,p543 h,p594 h,p595 h,p597 h,p598 h,p602 h,p1580 h,p1545 h,p1289 h,p1300 h,p1575 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1586 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[659,648,662,1450,1411,668,652,676,656,1422,1454,1446],?_⟩
  apply pRup_cert a _ [p543 h,p594 h,p595 h,p597 h,p598 h,p602 h,p1270 h,p1271 h,p1573 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1587 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[648,654,1450,1411,668,676,1422,1454,1446,686,680,682,940,662,908,912,916,920,922,926,930,928,932,934],?_⟩
  apply pRup_cert a _ [p1270 h,p1271 h,p1276 h,p1277 h,p1278 h,p1280 h,p1569 h,p1578 h,p1579 h,p1586 h,p1529 h,p541 h,p560 h,p561 h,p563 h,p569 h,p1535 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1588 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[649,932,680,668,682,940,662,908,912,916,920,922,926,930,928,686,934],?_⟩
  apply pRup_cert a _ [p548 h,p1582 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1589 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[395,402,412,426,428,906,908,920,922,926,928,930,932,934,936],?_⟩
  apply pRup_cert a _ [p108 h,p118 h,p140 h,p141 h,p151 h,p1569 h,p1519 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1590 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[402,412,426,428,906,908,920,922,926,928,930,932,934,936,416,424,1408,1410,1412,1416,1420,1430,1432,1434,1436,1438,1442,1444,1446,1454],?_⟩
  apply pRup_cert a _ [p1569 h,p1589 h,p1522 h,p107 h,p117 h,p131 h,p132 h,p136 h,p1519 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1591 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[403,416,424,426,428,1408,1410,1412,1416,1420,1430,1432,1434,1436,1438,1442,1444,1446,1454],?_⟩
  apply pRup_cert a _ [p130 h,p139 h,p1522 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1592 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[416,424,426,428,1408,1410,1412,1416,1420,1430,1432,1434,1436,1438,1442,1444,1446,1454,906,908,920,922,926,928,930,932,934,936],?_⟩
  apply pRup_cert a _ [p1591 h,p1590 h,p133 h,p144 h,p1522 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1593 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[417,426,428,906,908,920,922,926,928,930,932,934,936],?_⟩
  apply pRup_cert a _ [p112 h,p121 h,p156 h,p163 h,p168 h,p181 h,p191 h,p1569 h,p1519 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1594 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[426,428,906,908,920,922,926,928,930,932,934,936,1408,1410,1412,1416,1420,1430,1432,1434,1436,1438,1442,1444,1446,1454],?_⟩
  apply pRup_cert a _ [p1569 h,p1593 h,p1592 h,p113 h,p123 h,p158 h,p164 h,p169 h,p183 h,p200 h,p1519 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1595 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[428,1412,648,652,658,662,664,666,670,674,676,678,682,686,906,908,920,922,926,928,930,932,934,936,1408,1410,644,1416,1420,1430,1432,1434,1436,1438,1442,1444,1446,1454],?_⟩
  apply pRup_cert a _ [p1594 h,p134 h,p149 h,p165 h,p184 h,p189 h,p198 h,p1516 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1596 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[518,516,406,410,412,416,422,424,426,386,404,394,520,524,546,548,558,896,908,914,920,926,930,932,940,942,526,522,540,552,554,644,648,652,656,662,664,666,670,672,676,678,686],?_⟩
  apply pRup_cert a _ [p1524 h,p1569 h,p320 h,p391 h,p392 h,p1549 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1597 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[519,540,522,526,552,554,896,908,912,918,920,922,926,928,930,932,934,942],?_⟩
  apply pRup_cert a _ [p327 h,p351 h,p1569 h,p1526 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1598 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[540,520,410,412,416,422,424,426,386,404,394,406,524,546,548,896,908,914,920,926,930,932,940,942,526,522,552,554,644,648,652,656,662,664,666,670,672,676,678,686,912,918,922,928,934],?_⟩
  apply pRup_cert a _ [p1597 h,p1524 h,p343 h,p398 h,p1596 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1599 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[520,522,406,410,412,416,422,424,426,386,404,524,546,548,896,908,914,920,926,930,932,940,942,526,394,552,554,644,648,652,656,662,664,666,670,672,676,678,686,912,918,922,928,934],?_⟩
  apply pRup_cert a _ [p1569 h,p1598 h,p321 h,p344 h,p354 h,p402 h,p407 h,p413 h,p1549 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1600 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[522,524,546,552,554,644,648,652,656,662,664,666,670,672,676,678,686,406,410,412,416,422,424,426,386,404,526,548,896,908,914,920,926,930,932,940,942,394,912,918,922,928,934],?_⟩
  apply pRup_cert a _ [p1599 h,p347 h,p363 h,p364 h,p1524 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1601 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[524,526,406,410,412,416,422,424,426,386,404,546,548,896,908,914,920,926,930,932,940,942,552,554,644,648,652,656,662,664,666,670,672,676,678,686,394,912,918,922,928,934],?_⟩
  apply pRup_cert a _ [p1569 h,p1600 h,p318 h,p341 h,p348 h,p361 h,p370 h,p372 h,p376 h,p1549 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1602 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[526,546,552,554,644,648,652,656,662,664,666,670,672,676,678,686,406,410,412,416,422,424,426,386,404,548,896,908,914,920,926,930,932,940,942,394,912,918,922,928,934],?_⟩
  apply pRup_cert a _ [p1601 h,p349 h,p367 h,p378 h,p379 h,p1524 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1603 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[546,548,406,410,412,416,422,424,426,386,404,394,896,908,914,920,926,930,932,940,942,552,554,644,648,652,656,662,664,666,670,672,676,678,686,912,918,922,928,934],?_⟩
  apply pRup_cert a _ [p1569 h,p1602 h,p319 h,p342 h,p350 h,p362 h,p377 h,p384 h,p386 h,p390 h,p1549 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1604 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[547,554,552,896,908,912,918,920,922,926,928,930,932,934,942],?_⟩
  apply pRup_cert a _ [p335 h,p373 h,p387 h,p394 h,p409 h,p1569 h,p1526 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1605 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[554,552,644,648,652,656,662,664,666,670,672,676,678,686,406,410,412,416,422,424,426,386,404,394,896,908,914,920,926,930,932,940,942,912,918,922,928,934],?_⟩
  apply pRup_cert a _ [p1604 h,p1603 h,p357 h,p374 h,p388 h,p395 h,p410 h,p1524 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1606 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[555,410,416,424,390,394,426],?_⟩
  apply pRup_cert a _ [p324 h,p338 h,p346 h,p366 h,p381 h,p397 h,p400 h,p405 h,p412 h,p415 h,p418 h,p421 h,p423 h,p425 h,p1515 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1607 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[429,896,648,652,656,662,664,666,670,672,676,678,686,644,908,914,920,926,930,932,940,942,912,918,922,928,934],?_⟩
  apply pRup_cert a _ [p125 h,p135 h,p150 h,p166 h,p170 h,p179 h,p185 h,p190 h,p197 h,p199 h,p201 h,p1569 h,p1606 h,p1605 h,p323 h,p345 h,p359 h,p365 h,p380 h,p404 h,p414 h,p417 h,p420 h,p424 h,p1549 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1608 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[391,394,428,424,426,896,908,918,920,922,926,928,930,932,934],?_⟩
  apply pRup_cert a _ [p117 h,p130 h,p131 h,p133 h,p136 h,p1569 h,p1518 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1609 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[553,540,416,424,410,394,426,390,546,548],?_⟩
  apply pRup_cert a _ [p323 h,p337 h,p345 h,p365 h,p380 h,p396 h,p399 h,p404 h,p414 h,p422 h,p424 h,p1515 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1610 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[535,532,546,540,552,554,644,648,652,656,662,664,666,670,672,676,678,686],?_⟩
  apply pRup_cert a _ [p352 h,p369 h,p383 h,p1524 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1611 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[523,520,416,424,410,394,426,540,532,534,524,390,546,548],?_⟩
  apply pRup_cert a _ [p318 h,p329 h,p341 h,p370 h,p372 h,p375 h,p376 h,p1515 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1612 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1442,1408,652,658,662,664,666,670,674,676,678,682,686,906,908,920,922,926,928,930,932,934,936,428,644,648,1446,1454,656,672,668,1414,684,1418,1422,1450],?_⟩
  apply pRup_cert a _ [p1536 h,p1573 h,p1286 h,p1297 h,p1311 h,p1327 h,p1331 h,p1335 h,p1342 h,p1345 h,p1351 h,p1595 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1613 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1443,1410,918,920,922,926,928,930,908,934,940,932,912,1418,1422,896,942,1450],?_⟩
  apply pRup_cert a _ [p1339 h,p1348 h,p1569 h,p1544 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1614 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1418,1414,658,662,664,666,670,674,676,678,682,686,906,908,920,922,926,928,930,932,934,936,644,648,1446,1454,656,672,668,652,684,1422,1450,918,940,912,914,910],?_⟩
  apply pRup_cert a _ [p1573 h,p1576 h,p759 h,p875 h,p1607 h,p1613 h,p1536 h,p1612 h,p1266 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1615 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1419,1454,664,666,670,672,676,678,686,644,908,914,920,926,930,932,940,912,918,922,928,934,658,674,682,906,936,1446,662,668,910,680,916],?_⟩
  apply pRup_cert a _ [p1260 h,p1271 h,p1283 h,p1295 h,p1299 h,p1300 h,p1301 h,p1302 h,p1303 h,p1304 h,p1305 h,p1306 h,p1578 h,p1579 h,p1588 h,p1585 h,p1595 h,p759 h,p875 h,p1607 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1616 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1454,1450,664,666,670,672,676,678,686,644,908,914,920,926,930,932,940,912,918,922,928,934,658,674,682,906,936,1446,668,910,680,916,684,1422,662],?_⟩
  apply pRup_cert a _ [p1568 h,p1578 h,p1579 h,p1588 h,p1615 h,p1614 h,p1259 h,p1270 h,p1289 h,p1290 h,p1292 h,p1545 h,p759 h,p875 h,p1544 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1617 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1450,1446,644,666,676,686,670,684,1422,664,672,678,908,914,920,926,930,932,940,912,918,922,928,934,658,674,682,906,936,662,668,910,680,916],?_⟩
  apply pRup_cert a _ [p1578 h,p1579 h,p1588 h,p1616 h,p1294 h,p1309 h,p1344 h,p1571 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1618 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1446,1422,664,666,670,672,676,678,686,644,908,914,920,926,930,932,940,912,918,922,928,934,658,674,682,906,936,910,684,662,668,680,916],?_⟩
  apply pRup_cert a _ [p1578 h,p1579 h,p1588 h,p1617 h,p1267 h,p1281 h,p1287 h,p1293 h,p1298 h,p1308 h,p1312 h,p1328 h,p1332 h,p1336 h,p1343 h,p1346 h,p1349 h,p1352 h,p1357 h,p1576 h,p1595 h,p759 h,p875 h,p1607 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1619 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1422,664,918,920,922,926,928,930,908,934,940,932,936,906,910,912,666,670,672,676,678,686,644,914,658,674,682,684,662,668,680,916],?_⟩
  apply pRup_cert a _ [p1568 h,p1578 h,p1579 h,p1588 h,p1618 h,p1279 h,p1291 h,p1307 h,p1341 h,p1353 h,p1354 h,p1576 h,p759 h,p875 h,p1544 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1620 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[658,650,686,908,914,920,926,930,932,940,912,918,922,928,934,682,906,936,910,668,680,916,662],?_⟩
  apply pRup_cert a _ [p1568 h,p1578 h,p1579 h,p1582 h,p1583 h,p1529 h,p542 h,p579 h,p580 h,p582 h,p583 h,p584 h,p586 h,p587 h,p1619 h,p1261 h,p1272 h,p1284 h,p1296 h,p1310 h,p1313 h,p1314 h,p1315 h,p1316 h,p1317 h,p1318 h,p1319 h,p1320 h,p1321 h,p1577 h,p1595 h,p759 h,p875 h,p1607 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1621 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1351],?_⟩
  apply pRup_cert a _ [p1148 h,p1158 h,p1165 h,p1175 h,p1176 h,p1177 h,p1178 h,p1179 h,p1180 h,p1181 h,p1182 h,p1183 h,p1184 h,p1510 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1622 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1359],?_⟩
  apply pRup_cert a _ [p1151 h,p1161 h,p1168 h,p1187 h,p1202 h,p1215 h,p1216 h,p1217 h,p1218 h,p1219 h,p1220 h,p1221 h,p1222 h,p1510 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1623 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[553,410,424,416,394,426,390],?_⟩
  apply pRup_cert a _ [p411 h,p417 h,p420 h,p1609 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1624 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[657,686,932,940,908,912,916,920,922,926,930,928,662,934],?_⟩
  apply pRup_cert a _ [p589 h,p590 h,p591 h,p1579 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1625 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[681,682,394,416,424,390,412,428,404,662,686],?_⟩
  apply pRup_cert a _ [p545 h,p553 h,p574 h,p601 h,p612 h,p617 h,p629 h,p635 h,p636 h,p639 h,p1516 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1626 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1413,1436,918,920,922,926,928,930,908,934,940,932,896,942,912,1410,1422],?_⟩
  apply pRup_cert a _ [p1283 h,p1286 h,p1287 h,p1569 h,p1544 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1627 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1437,652,656,662,664,672,668,676,648,644,670,666,684],?_⟩
  apply pRup_cert a _ [p1290 h,p1303 h,p1316 h,p1339 h,p1341 h,p1342 h,p1343 h,p1344 h,p1536 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1628 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1455,1422,918,920,922,926,928,930,908,934,940,932,896,942,1436,912,1450],?_⟩
  apply pRup_cert a _ [p1282 h,p1309 h,p1356 h,p1569 h,p1544 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1629 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[663,934,908,912,916,918,922,926,930,928,932,940],?_⟩
  apply pRup_cert a _ [p559 h,p578 h,p593 h,p603 h,p604 h,p606 h,p607 h,p609 h,p1569 h,p1530 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1630 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[684,1418,912,920,922,926,928,930,908,934,936,932,940,906,1410,1454,1436,938,662,652,644,668,672,1422,676,648,670,666,656,664,910,686,1450,1446],?_⟩
  apply pRup_cert a _ [p1569 h,p1574 h,p1575 h,p1580 h,p1289 h,p1545 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1631 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[685,686,914,920,926,930,932,940,912,918,922,928,934,908,906,936,910,668,650,916],?_⟩
  apply pRup_cert a _ [p602 h,p608 h,p641 h,p642 h,p1620 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1632 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[686,672,912,920,922,926,928,930,908,934,936,932,940,906,1410,1454,1436,938,652,644,668,910,1422,676,648,670,666,664,1450,1446,914,918,916],?_⟩
  apply pRup_cert a _ [p1568 h,p1574 h,p1629 h,p1624 h,p1581 h,p1631 h,p1580 h,p1630 h,p1545 h,p1300 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1633 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1431,672,1442,662,664,652,668,1422,676,648,644,670,666,1446,1450,1454,656,684],?_⟩
  apply pRup_cert a _ [p1289 h,p1300 h,p1327 h,p1536 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1634 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[672,652,664,1446,668,1422,676,648,644,670,666,1450,1454,910,912,920,922,926,928,930,908,934,936,932,940,906,1410,1436,938,914,918,916],?_⟩
  apply pRup_cert a _ [p1568 h,p1574 h,p1629 h,p1632 h,p592 h,p643 h,p1633 h,p1545 h,p1259 h,p1260 h,p1266 h,p1536 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1635 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[673,668,914,920,926,930,932,940,912,918,922,928,934,908,906,936,910,916],?_⟩
  apply pRup_cert a _ [p564 h,p598 h,p605 h,p632 h,p633 h,p634 h,p1620 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1636 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[683,686,920,922,926,928,930,908,934,936,932,940,906,1410,1454,1436,938,912,668,910,1422,664,1450,1446,914,918,916],?_⟩
  apply pRup_cert a _ [p546 h,p554 h,p575 h,p618 h,p630 h,p633 h,p637 h,p1632 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1637 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1411,1450,1478,910,916,918,930,922,936,1476,896,938,914,1422,906,1482,1486,1490,1494,1498,1506,1512,1514],?_⟩
  apply pRup_cert a _ [p1258 h,p1269 h,p1270 h,p1271 h,p1273 h,p1275 h,p1278 h,p1280 h,p1557 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1638 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1451,934,920,922,926,928,930,908,912,936,932,940,906,938,910],?_⟩
  apply pRup_cert a _ [p1343 h,p1570 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1639 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1455,1436,1478,910,916,918,930,922,936,1476,896,938,1482,1486,1490,1494,1498,1506,1512,1514,920,926,928,908,934,940,932,906,912],?_⟩
  apply pRup_cert a _ [p1268 h,p1288 h,p1294 h,p1309 h,p1321 h,p1329 h,p1337 h,p1350 h,p1356 h,p1357 h,p1557 h,p1628 h,p827 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1640 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[665,686,1411,668,1450,1422,1446,1454,940,662,908,912,916,920,922,926,930,928,932,934],?_⟩
  apply pRup_cert a _ [p551 h,p579 h,p611 h,p612 h,p613 h,p1587 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1641 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[676,682,394,416,424,390,412,662,686,404,428,1411,668,1450,1422,1446,1454,940,908,912,916,920,922,926,930,928,932,934],?_⟩
  apply pRup_cert a _ [p1270 h,p1271 h,p1276 h,p1277 h,p1278 h,p1280 h,p1624 h,p1625 h,p1640 h,p1578 h,p1588 h,p1587 h,p542 h,p580 h,p582 h,p587 h,p1535 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1642 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[682,686,668,940,662,908,912,916,920,922,926,930,928,932,934,394,416,424,390,412,404,428,1411,1450,1422,1446,1454],?_⟩
  apply pRup_cert a _ [p1625 h,p1641 h,p566 h,p1583 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1643 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[686,668,1446,662,1422,1450,1454,940,908,912,916,920,922,926,930,928,932,934,394,416,424,390,412,404,428,1411],?_⟩
  apply pRup_cert a _ [p1270 h,p1271 h,p1276 h,p1277 h,p1278 h,p1280 h,p1624 h,p1640 h,p1642 h,p546 h,p554 h,p575 h,p618 h,p630 h,p637 h,p642 h,p1535 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1644 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[668,1446,662,1422,1450,1454,940,908,912,916,920,922,926,930,928,932,934,394,416,424,390,412,404,428,1411],?_⟩
  apply pRup_cert a _ [p1270 h,p1271 h,p1278 h,p1280 h,p1643 h,p547 h,p555 h,p576 h,p592 h,p615 h,p619 h,p631 h,p634 h,p638 h,p643 h,p1536 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1645 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[669,662,394,416,424,390,412,428,686,404],?_⟩
  apply pRup_cert a _ [p544 h,p552 h,p573 h,p596 h,p610 h,p616 h,p620 h,p622 h,p623 h,p624 h,p626 h,p1516 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1646 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[667,662,668,686,940,908,912,916,920,922,926,930,928,932,934],?_⟩
  apply pRup_cert a _ [p561 h,p580 h,p595 h,p617 h,p618 h,p1569 h,p1529 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1647 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[645,682,668,686,662,680,940,908,912,916,920,922,926,930,928,932,934],?_⟩
  apply pRup_cert a _ [p541 h,p542 h,p543 h,p1569 h,p1529 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1648 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[682,664,940,908,912,916,920,922,926,930,928,932,934,970,994,662,996,972,974,976,978,980,992,998,1000,1002,1004,1006,394,416,424,390,412,428,404],?_⟩
  apply pRup_cert a _ [p1567 h,p1569 h,p1625 h,p1645 h,p1646 h,p1647 h,p1533 h,p563 h,p582 h,p597 h,p1529 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1649 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[664,662,970,994,996,972,974,976,978,980,992,998,1000,1002,1004,1006,940,908,912,916,920,922,926,930,928,932,934,394,416,424,390,412,428,404],?_⟩
  apply pRup_cert a _ [p1567 h,p1648 h,p1645 h,p546 h,p618 h,p630 h,p1533 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1650 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[935,910,906,930,920,936,896],?_⟩
  apply pRup_cert a _ [p823 h,p869 h,p870 h,p1507 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1651 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[911,920,412,424,428,896,908,404,918,394,922,928,930,932,386],?_⟩
  apply pRup_cert a _ [p763 h,p794 h,p799 h,p803 h,p805 h,p807 h,p1520 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1652 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[921],?_⟩
  apply pRup_cert a _ [p751 h,p776 h,p797 h,p817 h,p833 h,p838 h,p839 h,p840 h,p842 h,p843 h,p844 h,p846 h,p1508 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1653 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[665,686,668,662,940,908,912,916,922,926,930,928,932,934],?_⟩
  apply pRup_cert a _ [p560 h,p579 h,p594 h,p612 h,p613 h,p1569 h,p1652 h,p1529 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1654 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[651,658,394,416,424,390,412,662,686,404,666,664,682,644,648,428,652],?_⟩
  apply pRup_cert a _ [p563 h,p565 h,p566 h,p567 h,p1516 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1655 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[658,682,394,416,424,390,412,662,686,404,428,668,940,908,912,916,922,926,930,928,932,934],?_⟩
  apply pRup_cert a _ [p1569 h,p1625 h,p1652 h,p1653 h,p1578 h,p1588 h,p1646 h,p1647 h,p1654 h,p1529 h,p1583 h,p582 h,p584 h,p586 h,p1516 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1656 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1418,1410,426,416,424,394,1436,390,428,942,918,922,926,928,930,908,934,940,932,896,912,1422,1450],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1544 h,p1613 h,p1626 h,p1628 h,p1266 h,p1297 h,p1311 h,p1327 h,p1331 h,p1335 h,p1345 h,p1351 h,p1353 h,p1522 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1657 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1410,1422,426,416,424,394,1436,390,942,918,922,926,928,930,908,934,940,932,896,912,428,1450],?_⟩
  apply pRup_cert a _ [p1652 h,p1656 h,p1626 h,p1628 h,p1260 h,p1295 h,p1299 h,p1300 h,p1301 h,p1302 h,p1304 h,p1305 h,p1306 h,p1307 h,p1522 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1658 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1423,426,428,416,424,394,390],?_⟩
  apply pRup_cert a _ [p1261 h,p1272 h,p1284 h,p1296 h,p1310 h,p1313 h,p1314 h,p1315 h,p1316 h,p1317 h,p1318 h,p1319 h,p1320 h,p1321 h,p1522 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1659 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1436,1454,426,416,424,394,390,428,1410,918,922,926,928,930,908,934,942,932,896,940,912],?_⟩
  apply pRup_cert a _ [p1652 h,p1658 h,p1626 h,p1657 h,p1267 h,p1298 h,p1312 h,p1328 h,p1332 h,p1336 h,p1346 h,p1349 h,p1352 h,p1354 h,p1522 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1660 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[682,686,1437,668,650,662,940,908,912,916,922,926,930,928,932,934,394,416,424,390,412,404,428],?_⟩
  apply pRup_cert a _ [p1290 h,p1303 h,p1316 h,p1339 h,p1341 h,p1342 h,p1343 h,p1344 h,p1625 h,p1652 h,p1653 h,p1655 h,p1578 h,p1579 h,p1582 h,p1583 h,p1646 h,p1647 h,p597 h,p598 h,p602 h,p1536 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1661 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[686,650,1437,668,662,940,908,912,916,922,926,930,928,932,934,394,416,424,390,412,404,428],?_⟩
  apply pRup_cert a _ [p1290 h,p1303 h,p1316 h,p1339 h,p1341 h,p1342 h,p1343 h,p1344 h,p1652 h,p1653 h,p1660 h,p1624 h,p1646 h,p546 h,p554 h,p575 h,p630 h,p633 h,p637 h,p642 h,p1536 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1662 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[687,1437],?_⟩
  apply pRup_cert a _ [p547 h,p555 h,p576 h,p592 h,p609 h,p615 h,p619 h,p628 h,p631 h,p634 h,p638 h,p643 h,p1627 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1663 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1437,416,394,424,390,412,662,404,428,940,908,912,916,922,926,930,928,932,934],?_⟩
  apply pRup_cert a _ [p1652 h,p1662 h,p1645 h,p1646 h,p1653 h,p1661 h,p541 h,p548 h,p556 h,p558 h,p568 h,p1654 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1664 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1451,426,416,424,394,390,428,1436,918,922,926,928,930,908,934,942,932,896,940,912],?_⟩
  apply pRup_cert a _ [p1281 h,p1357 h,p1659 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1665 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[669,1436,1422,1440,1448,1450,1418,1442,1446,1414],?_⟩
  apply pRup_cert a _ [p544 h,p552 h,p573 h,p589 h,p604 h,p610 h,p616 h,p620 h,p623 h,p627 h,p628 h,p1535 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1666 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[685,676,668,686,648,1450,1422,1454,1411,940,662,908,912,916,922,926,930,928,932,934],?_⟩
  apply pRup_cert a _ [p587 h,p641 h,p642 h,p1279 h,p1652 h,p1587 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1667 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[676,652,686,648,1450,1422,1454,940,662,908,912,916,922,926,930,928,932,934,1436,1411,644],?_⟩
  apply pRup_cert a _ [p1270 h,p1271 h,p1277 h,p1278 h,p1279 h,p1280 h,p1569 h,p1652 h,p1665 h,p1624 h,p1640 h,p1646 h,p1666 h,p1586 h,p1535 h,p1566 h,p563 h,p582 h,p630 h,p1529 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1668 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[677,686,668,940,662,908,912,916,922,926,930,928,932,934],?_⟩
  apply pRup_cert a _ [p566 h,p636 h,p637 h,p1652 h,p1583 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1669 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[682,680,1450,1422,1454,940,662,908,912,916,922,926,930,928,932,934,1436,1411,686],?_⟩
  apply pRup_cert a _ [p1270 h,p1271 h,p1277 h,p1278 h,p1279 h,p1280 h,p1652 h,p1665 h,p1578 h,p1588 h,p1647 h,p1668 h,p1667 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1670 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[683,686,1450,1422,1454,940,662,908,912,916,922,926,930,928,932,934,1436,1411],?_⟩
  apply pRup_cert a _ [p546 h,p554 h,p575 h,p637 h,p1667 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1671 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[686,1436,1422,1450,1454,940,662,908,912,916,922,926,930,928,932,934,1411],?_⟩
  apply pRup_cert a _ [p1270 h,p1271 h,p1277 h,p1278 h,p1279 h,p1280 h,p1670 h,p1669 h,p641 h,p1566 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1672 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1436,426,908,912,916,922,926,930,928,932,934,918,942,896,940,416,424,394,390,428],?_⟩
  apply pRup_cert a _ [p1629 h,p1652 h,p1658 h,p1664 h,p1628 h,p1657 h,p1270 h,p1271 h,p1277 h,p1278 h,p1279 h,p1280 h,p1671 h,p1665 h,p547 h,p555 h,p576 h,p592 h,p615 h,p619 h,p631 h,p634 h,p638 h,p643 h,p1536 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1673 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[673,680,686,668,682,662,940,908,912,916,922,926,930,928,932,934],?_⟩
  apply pRup_cert a _ [p564 h,p583 h,p598 h,p1569 h,p1652 h,p1529 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1674 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[680,644,668,682,940,908,912,916,922,926,930,928,932,934,1437,648,652,662,684],?_⟩
  apply pRup_cert a _ [p1290 h,p1303 h,p1316 h,p1339 h,p1341 h,p1342 h,p1343 h,p1344 h,p1569 h,p1652 h,p1662 h,p1579 h,p1646 h,p1653 h,p1668 h,p1673 h,p1536 h,p563 h,p582 h,p597 h,p1529 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1675 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[644,684,668,1422,648,652,662,682,940,908,912,916,922,926,930,928,932,934,1437],?_⟩
  apply pRup_cert a _ [p1290 h,p1303 h,p1339 h,p1341 h,p1342 h,p1343 h,p1344 h,p1652 h,p1662 h,p1674 h,p1624 h,p1646 h,p1653 h,p1668 h,p629 h,p632 h,p1536 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1676 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[645,682,686,662,668,940,908,912,916,922,926,930,928,932,934],?_⟩
  apply pRup_cert a _ [p545 h,p1652 h,p1647 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1677 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[682,652,940,908,912,916,918,922,926,930,928,932,934,1422,648,668,1437],?_⟩
  apply pRup_cert a _ [p1569 h,p1629 h,p1652 h,p1662 h,p1676 h,p1675 h,p569 h,p587 h,p602 h,p641 h,p1529 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1678 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[652,648,1422,668,940,908,912,916,918,922,926,930,928,932,934,1437],?_⟩
  apply pRup_cert a _ [p1290 h,p1303 h,p1339 h,p1341 h,p1342 h,p1343 h,p1344 h,p1629 h,p1652 h,p1662 h,p1677 h,p1624 h,p1646 h,p1653 h,p1668 h,p546 h,p630 h,p633 h,p642 h,p1536 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1679 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[653,668,932,686,940,908,912,916,922,926,930,928,662,934],?_⟩
  apply pRup_cert a _ [p574 h,p575 h,p1652 h,p1578 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1680 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[668,1422,908,912,916,922,926,930,928,932,934,940,918,1437],?_⟩
  apply pRup_cert a _ [p1569 h,p1629 h,p1652 h,p1662 h,p1679 h,p1678 h,p548 h,p549 h,p550 h,p553 h,p554 h,p1529 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1681 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1367,1390,428,424,394,416,390,420,430,1498,1496,412,1372,1388,402,1480,1484,1494,1476,1474,1502,1506,1510,1514],?_⟩
  apply pRup_cert a _ [p1178 h,p1196 h,p1216 h,p1227 h,p1228 h,p1229 h,p1554 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1682 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1381],?_⟩
  apply pRup_cert a _ [p1154 h,p1163 h,p1171 h,p1190 h,p1210 h,p1224 h,p1228 h,p1233 h,p1241 h,p1244 h,p1252 h,p1253 h,p1254 h,p1510 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1683 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[783],?_⟩
  apply pRup_cert a _ [p646 h,p663 h,p679 h,p680 h,p681 h,p682 h,p683 h,p684 h,p1505 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1684 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[519,532,416,424,410,394,426,540,390,534,546,548],?_⟩
  apply pRup_cert a _ [p317 h,p327 h,p340 h,p347 h,p349 h,p353 h,p355 h,p358 h,p360 h,p1515 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1685 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[532,522,416,424,410,394,426,540,546,548,390,644,648,652,656,662,664,666,670,672,676,678,686],?_⟩
  apply pRup_cert a _ [p1606 h,p1609 h,p1610 h,p1684 h,p1524 h,p319 h,p331 h,p342 h,p362 h,p377 h,p384 h,p386 h,p389 h,p390 h,p1515 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1686 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[541,552,776,780,554,784,788,794,798,804],?_⟩
  apply pRup_cert a _ [p321 h,p354 h,p371 h,p385 h,p402 h,p408 h,p413 h,p1505 h,p717 h,p725 h,p735 h,p739 h,p1525 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1687 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[546,522,518,532,644,648,652,656,662,664,666,670,672,676,678,686,776,784,788,794,798,804,416,424,410,394,426,780,390],?_⟩
  apply pRup_cert a _ [p1606 h,p1623 h,p1686 h,p1524 h,p1685 h,p388 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1688 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[522,532,776,518,784,788,794,798,804,780,644,648,652,656,662,664,666,670,672,676,678,686,416,424,410,394,426,390],?_⟩
  apply pRup_cert a _ [p1505 h,p1606 h,p1623 h,p1687 h,p717 h,p725 h,p735 h,p739 h,p322 h,p387 h,p403 h,p416 h,p419 h,p1525 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1689 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[532,518,424,410,394,426,390,776,416,784,788,794,798,804,780,644,648,652,656,662,664,666,670,672,676,678,686],?_⟩
  apply pRup_cert a _ [p1606 h,p1623 h,p1688 h,p1686 h,p361 h,p367 h,p369 h,p373 h,p374 h,p1611 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1690 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[518,410,776,784,788,794,798,804,424,780,394,426,390,416,644,648,652,656,662,664,666,670,672,676,678,686],?_⟩
  apply pRup_cert a _ [p1505 h,p1606 h,p1623 h,p1689 h,p717 h,p725 h,p735 h,p739 h,p320 h,p368 h,p382 h,p391 h,p393 h,p398 h,p1525 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1691 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[405,390,424,394,416,776,784,788,794,798,804,780,644,648,652,656,662,664,666,670,672,676,678,686],?_⟩
  apply pRup_cert a _ [p162 h,p165 h,p1606 h,p1623 h,p1690 h,p1686 h,p351 h,p352 h,p356 h,p357 h,p1684 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1692 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[390,416,424,394,776,780,784,788,794,798,804,644,648,652,656,662,664,666,670,672,676,678,686,1437,428,940,908,912,916,922,926,930,928,932,934],?_⟩
  apply pRup_cert a _ [p1691 h,p1663 h,p176 h,p184 h,p1606 h,p1623 h,p1690 h,p1686 h,p351 h,p352 h,p356 h,p357 h,p1684 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1693 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[391,394,908,922,926,928,930,932,934,424,428,918],?_⟩
  apply pRup_cert a _ [p107 h,p117 h,p130 h,p131 h,p132 h,p133 h,p134 h,p136 h,p1569 h,p1652 h,p1518 h,p744 h,p758 h,p1519 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1694 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[394,424,908,922,926,928,930,932,934,428,918,776,780,784,788,794,798,804,644,648,652,656,662,664,666,670,672,676,678,686,1437,940,912,916],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1693 h,p1692 h,p112 h,p121 h,p156 h,p163 h,p168 h,p181 h,p189 h,p191 h,p1518 h,p744 h,p758 h,p1519 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1695 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[897,404,428,406,384,426,402,386,412,908,922,926,928,930,932,934,430],?_⟩
  apply pRup_cert a _ [p743 h,p744 h,p751 h,p758 h,p1519 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1696 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1475,1502,916,922,926,928,930,908,934,940,932,896,1484,1496,1480,1478,1488,1476,1498,1506,912,1510,1516],?_⟩
  apply pRup_cert a _ [p1365 h,p1367 h,p1569 h,p1652 h,p1546 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1697 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1502,1494,916,922,926,928,930,908,934,940,932,896,1484,1496,1480,1478,1488,1476,1498,1506,1510,1516,912],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1696 h,p1511 h,p1482 h,p1484 h,p1546 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1698 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1250,1222,908,912,916,918,930,922,940,906,1488,1498,1236,1232,896,1260,1482,1484,1478,1494,1476,1506,1516,404,428,384,402,406,408,410,430,414,416,420,422,388,426,386,392,412],?_⟩
  apply pRup_cert a _ [p1521 h,p975 h,p985 h,p1029 h,p1040 h,p1565 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1699 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1251,1260,928,930,926,934,918,932,1232,1236,922],?_⟩
  apply pRup_cert a _ [p973 h,p982 h,p1003 h,p1019 h,p1034 h,p1044 h,p1052 h,p1053 h,p1055 h,p1569 h,p1541 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1700 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1261,404,428,384,402,406,408,410,430,414,416,420,422,388,426,386,392,412],?_⟩
  apply pRup_cert a _ [p994 h,p1054 h,p1059 h,p1521 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1701 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1222,1250,680,662,682,658,666,674,676,678,648,654,664,644,670,404,428,384,402,406,408,410,430,414,416,420,422,388,426,386,392,412,686],?_⟩
  apply pRup_cert a _ [p1521 h,p1700 h,p1010 h,p1026 h,p1046 h,p1049 h,p1534 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1702 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1223,896,918,928,930,926,934,932,922,1260],?_⟩
  apply pRup_cert a _ [p966 h,p979 h,p986 h,p987 h,p988 h,p989 h,p990 h,p991 h,p992 h,p993 h,p995 h,p1569 h,p1541 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1703 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[395,428,930,926,934,918,932,922,680,662,682,658,666,674,676,678,648,654,664,644,670,928,686,908],?_⟩
  apply pRup_cert a _ [p108 h,p118 h,p127 h,p137 h,p139 h,p140 h,p141 h,p142 h,p143 h,p144 h,p145 h,p146 h,p147 h,p148 h,p149 h,p151 h,p1695 h,p1700 h,p1702 h,p1701 h,p1009 h,p1024 h,p1699 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1704 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[428,788,930,926,934,918,932,922,680,662,682,658,666,674,676,678,648,654,664,644,670,686,908,776,780,784,928,794,798,804,652,656,672,1437,940,912,916],?_⟩
  apply pRup_cert a _ [p1703 h,p1694 h,p113 h,p123 h,p128 h,p138 h,p158 h,p164 h,p169 h,p172 h,p177 h,p183 h,p187 h,p188 h,p194 h,p196 h,p198 h,p200 h,p1695 h,p1700 h,p1702 h,p1701 h,p1009 h,p1024 h,p1699 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1705 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[788,784,776,794,798,804,780,644,648,652,656,662,664,666,670,672,676,678,686,930,926,934,918,932,922,680,682,658,674,654,908,928,1437,940,912,916],?_⟩
  apply pRup_cert a _ [p1704 h,p135 h,p150 h,p179 h,p190 h,p199 h,p201 h,p1606 h,p1623 h,p1690 h,p1686 h,p351 h,p352 h,p356 h,p357 h,p1684 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1706 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[784,776,780,794,798,804,644,648,652,656,662,664,666,670,672,676,678,686,930,926,934,918,932,922,680,682,658,674,654,908,928,1437,940,912,916],?_⟩
  apply pRup_cert a _ [p1262 h,p1290 h,p1303 h,p1316 h,p1330 h,p1339 h,p1342 h,p1343 h,p1344 h,p1705 h,p702 h,p704 h,p706 h,p709 h,p712 h,p1539 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1707 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1251,1260,930,926,934,918,932,928,922],?_⟩
  apply pRup_cert a _ [p1009 h,p1024 h,p1699 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1708 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[429,426,776,812,780,788,790,794,796,798,802,804,806],?_⟩
  apply pRup_cert a _ [p115 h,p135 h,p150 h,p160 h,p174 h,p190 h,p199 h,p203 h,p1517 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1709 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[424,408,776,812,416,402,426,430,780,394,788,790,794,796,798,802,804,806,384,908,922,926,928,930,932,934,918],?_⟩
  apply pRup_cert a _ [p1517 h,p1708 h,p1693 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1710 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[408,384,662,682,658,666,674,676,678,648,654,664,644,670,1222,1250,402,680,430,416,426,686,776,812,780,788,790,794,796,798,802,804,806,908,922,926,928,930,932,934,918],?_⟩
  apply pRup_cert a _ [p1708 h,p1703 h,p1709 h,p123 h,p128 h,p138 h,p164 h,p169 h,p177 h,p183 h,p187 h,p194 h,p196 h,p1701 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1711 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[409,402,394,428,430,896,426,908,918,922,926,928,930,932,934],?_⟩
  apply pRup_cert a _ [p119 h,p161 h,p171 h,p172 h,p1569 h,p1652 h,p1518 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1712 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[402,430,896,426,908,918,922,926,928,930,932,934,662,682,658,666,674,676,678,648,654,664,644,670,1222,1250,680,416,686,776,812,780,788,790,794,796,798,802,804,806],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1708 h,p1703 h,p1711 h,p1710 h,p106 h,p110 h,p111 h,p113 h,p1518 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1713 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[403,669,662],?_⟩
  apply pRup_cert a _ [p130 h,p139 h,p152 h,p155 h,p156 h,p158 h,p160 h,p628 h,p1645 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1714 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[784,780,416,410,426,424,390,776,394,788,794,798,804,644,648,652,656,662,664,666,670,672,676,678,686],?_⟩
  apply pRup_cert a _ [p1606 h,p1623 h,p1690 h,p1686 h,p351 h,p352 h,p356 h,p357 h,p1684 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1715 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[780,776,424,402,416,384,426,430,408,394,788,794,798,804,390,410,644,648,652,656,662,664,666,670,672,676,678,686],?_⟩
  apply pRup_cert a _ [p1714 h,p687 h,p689 h,p692 h,p694 h,p697 h,p1517 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1716 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[519,410,416,394,426,424,390],?_⟩
  apply pRup_cert a _ [p351 h,p352 h,p354 h,p356 h,p357 h,p1684 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1717 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[896,532,908,912,918,922,926,928,930,932,934,540,554,547,552],?_⟩
  apply pRup_cert a _ [p335 h,p373 h,p387 h,p419 h,p1569 h,p1652 h,p1526 h,p786 h,p807 h,p873 h,p875 h,p1527 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1718 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1249,1256,790,794,796,798,800,804,806,812,788,1222,1250,776,784],?_⟩
  apply pRup_cert a _ [p972 h,p1002 h,p1018 h,p1033 h,p1050 h,p1051 h,p1538 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1719 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1256,1236,790,794,796,798,800,804,806,812,788,1222,1250,784,686,680,662,682,658,666,674,676,678,648,654,664,1232,776,644,670,1260],?_⟩
  apply pRup_cert a _ [p1718 h,p1534 h,p971 h,p1001 h,p1017 h,p1032 h,p1047 h,p1048 h,p1538 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1720 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1236,1232,680,662,682,658,666,674,676,678,648,654,1222,664,686,644,670,1260,790,794,796,798,800,804,806,812,788,1250,784,776],?_⟩
  apply pRup_cert a _ [p1719 h,p1046 h,p1049 h,p1534 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1721 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1237,1222,790,794,796,798,800,804,806,812,788,776,1250,784],?_⟩
  apply pRup_cert a _ [p970 h,p997 h,p1013 h,p1022 h,p1026 h,p1027 h,p1028 h,p1538 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1722 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1241,1222,662,682,658,666,674,676,678,648,654,680,664,686,644,670,790,794,796,798,800,804,806,812,788,1250,784,776],?_⟩
  apply pRup_cert a _ [p1008 h,p1022 h,p1038 h,p1720 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1723 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1233,1256,790,794,796,798,800,804,806,812,788,1222,1240,776,1250,784],?_⟩
  apply pRup_cert a _ [p968 h,p996 h,p1007 h,p1011 h,p1012 h,p1538 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1724 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1256,1222,790,794,796,798,800,804,806,812,788,776,1250,784,680,662,682,658,666,674,676,678,648,654,664,686,644,670],?_⟩
  apply pRup_cert a _ [p1721 h,p1722 h,p1723 h,p1719 h,p977 h,p1006 h,p1021 h,p1061 h,p1062 h,p1538 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1725 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1222,1250,662,682,658,666,674,676,678,648,654,664,686,644,670,790,794,796,798,800,804,806,812,788,680,784,776],?_⟩
  apply pRup_cert a _ [p1721 h,p1724 h,p1010 h,p1059 h,p1720 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1726 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1223,918,928,930,926,934,922,932],?_⟩
  apply pRup_cert a _ [p966 h,p979 h,p986 h,p987 h,p988 h,p989 h,p990 h,p991 h,p992 h,p993 h,p994 h,p995 h,p1569 h,p1541 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1727 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[431,390,394,428,662,416,424,669],?_⟩
  apply pRup_cert a _ [p167 h,p186 h,p628 h,p1645 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1728 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[813,788,416,776,408,394,424,794,798,804,390,662,428,669],?_⟩
  apply pRup_cert a _ [p544 h,p552 h,p573 h,p589 h,p596 h,p610 h,p616 h,p620 h,p621 h,p622 h,p623 h,p624 h,p626 h,p628 h,p677 h,p697 h,p1691 h,p1516 h,p176 h,p184 h,p1714 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1729 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1455,656,662,686,666,652,676,648,644,670,684,664],?_⟩
  apply pRup_cert a _ [p1294 h,p1309 h,p1321 h,p1344 h,p1357 h,p1571 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1730 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[917],?_⟩
  apply pRup_cert a _ [p749 h,p774 h,p795 h,p815 h,p828 h,p829 h,p830 h,p831 h,p832 h,p1507 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1731 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[653,932,934,940,908,912,922,926,930,928],?_⟩
  apply pRup_cert a _ [p572 h,p573 h,p576 h,p1730 h,p1679 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1732 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1431,922,896,942,926,928,930,908,934,940,932,1436,912,918,1450,1422,1410],?_⟩
  apply pRup_cert a _ [p1300 h,p1327 h,p1569 h,p1652 h,p1544 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1733 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[938,936,896,930,1436,942,910,906,686,662],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1730 h,p1507 h,p1650 h,p788 h,p808 h,p816 h,p818 h,p819 h,p820 h,p822 h,p826 h,p1570 h,p1577 h,p1628 h,p1671 h,p1732 h,p1545 h,p1260 h,p1266 h,p1544 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1734 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[685,936,926,930,932,940,912,918,922,928,934,908,906,914,910],?_⟩
  apply pRup_cert a _ [p569 h,p587 h,p602 h,p614 h,p627 h,p641 h,p642 h,p643 h,p1569 h,p1730 h,p1530 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1735 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1005,992,790,794,796,798,806,812,788,780,784],?_⟩
  apply pRup_cert a _ [p890 h,p898 h,p913 h,p927 h,p943 h,p956 h,p958 h,p962 h,p963 h,p964 h,p1537 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1736 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[979,984,1478,796,802,798,808,804,786,794,1488,998,1004,810,992,960,778,814,1484,1480,1494,1496,1504,1510,1516],?_⟩
  apply pRup_cert a _ [p900 h,p914 h,p922 h,p923 h,p1683 h,p1562 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1737 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[981,978,790,794,796,798,806,812,788,994,960,780,984,992,784,996],?_⟩
  apply pRup_cert a _ [p894 h,p909 h,p932 h,p933 h,p934 h,p1537 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1738 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1007,980,814,794,796,798,800,804,808,810,786,998,1004,790,984,778,960,994,1478,1480,1484,1488,1496,1506,1510,1516],?_⟩
  apply pRup_cert a _ [p907 h,p921 h,p1683 h,p1561 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1739 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[973,978,790,794,796,798,806,812,788,994,960,780,984,992,784,996,1006],?_⟩
  apply pRup_cert a _ [p892 h,p899 h,p905 h,p906 h,p1537 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1740 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[984,960,790,794,796,798,806,812,788,994,780,992,784,996,814,800,804,808,810,786,998,778,1478,1480,1484,1488,1496,1506,1510,1516,802,1494,1504],?_⟩
  apply pRup_cert a _ [p1683 h,p1735 h,p1736 h,p1737 h,p1738 h,p1739 h,p1561 h,p893 h,p908 h,p919 h,p920 h,p1537 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1741 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[985,996,664,404,1004,994,662,992,998,940,908,912,922,926,930,928,932,934,394,416,424,390,412,428],?_⟩
  apply pRup_cert a _ [p895 h,p901 h,p910 h,p915 h,p924 h,p928 h,p941 h,p942 h,p944 h,p1652 h,p1730 h,p1649 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1742 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[996,994,664,404,662,992,998,940,908,912,922,926,930,928,932,934,394,416,424,390,412,428,790,794,796,798,806,812,788,780,784,814,800,804,808,810,786,778,1478,1480,1484,1488,1496,1506,1510,1516,802,1494,1504],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1735 h,p1741 h,p1740 h,p877 h,p878 h,p879 h,p880 h,p881 h,p882 h,p888 h,p889 h,p891 h,p1649 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1743 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[994,992,814,794,796,798,800,804,808,810,786,998,778,1478,1480,1484,1488,1496,1506,1510,1516,664,404,662,790,940,908,912,922,926,930,928,932,934,394,416,424,390,412,428,806,812,788,780,784,802,1494,1504],?_⟩
  apply pRup_cert a _ [p1683 h,p1735 h,p1742 h,p886 h,p904 h,p918 h,p931 h,p939 h,p1561 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1744 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[992,998,1478,796,802,798,808,804,786,794,1488,810,778,814,1484,1480,1494,1496,1504,1510,1516,800,1506,664,404,662,790,940,908,912,922,926,930,928,932,934,394,416,424,390,412,428,806,812,788,780,784],?_⟩
  apply pRup_cert a _ [p1683 h,p1735 h,p1743 h,p885 h,p903 h,p917 h,p930 h,p935 h,p938 h,p1562 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1745 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[998,1480,814,794,796,798,800,804,808,810,786,778,1478,790,1484,1488,1496,1506,1510,1516,802,1494,1504,664,404,662,940,908,912,922,926,930,928,932,934,394,416,424,390,412,428,806,812,788,780,784],?_⟩
  apply pRup_cert a _ [p1683 h,p1744 h,p884 h,p902 h,p916 h,p929 h,p937 h,p951 h,p954 h,p1561 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1746 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[999,790,780,794,796,798,806,812,788,784],?_⟩
  apply pRup_cert a _ [p887 h,p897 h,p912 h,p926 h,p940 h,p953 h,p955 h,p957 h,p959 h,p960 h,p961 h,p1537 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1747 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[679,650,686,668,940,662,908,912,922,926,930,928,932,934],?_⟩
  apply pRup_cert a _ [p586 h,p600 h,p639 h,p640 h,p1569 h,p1652 h,p1730 h,p1529 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1748 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1481,1504,420,394,390,424,416,408,410,388,896,906,936,912,910,922,928,932,940,384,404,1488,1496,428,1478,1516],?_⟩
  apply pRup_cert a _ [p1372 h,p1399 h,p1401 h,p1406 h,p1409 h,p1410 h,p1652 h,p1730 h,p1551 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1749 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1511,1512,420,394,390,424,416,408,410,388,896,906,936,912,910,922,928,932,940,384,404,1488,428,1496,1504,1478,1516],?_⟩
  apply pRup_cert a _ [p1386 h,p1420 h,p1442 h,p1480 h,p1497 h,p1652 h,p1730 h,p1551 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1750 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1508,1498,918,922,926,928,930,908,940,932,896,1504,1488,1476,912,1478,1516,428,420,394,390,424,416,408,410,388,906,936,910,384,404,1512,1482,1496],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1748 h,p1749 h,p1551 h,p1361 h,p1422 h,p1438 h,p1440 h,p1441 h,p1511 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1751 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1495,1504,922,926,928,930,908,940,932,896,918,1488,1508,912,1478,1516,428,420,394,390,424,416,408,410,388,906,936,910,384,404,1512,1496],?_⟩
  apply pRup_cert a _ [p1378 h,p1415 h,p1460 h,p1750 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1752 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1507,1504,922,926,928,930,908,940,932,896,918,1488,1508,912,1478,1516,428,420,394,390,424,416,408,410,388,906,936,910,384,404,1512,1476,1496],?_⟩
  apply pRup_cert a _ [p1419 h,p1479 h,p1750 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1753 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1505,1496,926,928,930,908,934,940,932,896,1478,1488,922,1516,912],?_⟩
  apply pRup_cert a _ [p1365 h,p1383 h,p1407 h,p1430 h,p1462 h,p1482 h,p1488 h,p1494 h,p1511 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1754 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1498,1512,926,928,930,908,940,932,896,1480,1510,1494,1478,1488,1496,1484,1506,1476,1516,912,918,1508,428,420,394,390,424,416,408,410,388,906,936,910,384,404,922],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1650 h,p1697 h,p1753 h,p1418 h,p1750 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1755 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[425,934,936,906,908,922,926,928,930,932],?_⟩
  apply pRup_cert a _ [p113 h,p123 h,p158 h,p164 h,p169 h,p183 h,p198 h,p199 h,p200 h,p1569 h,p1652 h,p1519 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1756 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[395,936,934,906,908,922,926,928,930,932],?_⟩
  apply pRup_cert a _ [p139 h,p144 h,p149 h,p150 h,p1652 h,p1589 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1757 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[428,426,906,908,922,926,928,930,932,934,936,942,918,896,1436,940,912],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1755 h,p1756 h,p1593 h,p1608 h,p1672 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1758 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1508,1512,928,930,908,940,932,896,428,420,408,1488,1496,1478,1476,1516,912,918,1498,926,416,410,388,906,936,910,384,404,922],?_⟩
  apply pRup_cert a _ [p1652 h,p1650 h,p1753 h,p1755 h,p1756 h,p1693 h,p1748 h,p1749 h,p1750 h,p1751 h,p1752 h,p1413 h,p1754 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1759 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1512,1498,926,928,930,908,940,932,896,922,1478,1488,1496,1476,1516,912,428,420,408,918,416,410,388,906,936,910,384,404],?_⟩
  apply pRup_cert a _ [p1758 h,p1367 h,p1409 h,p1432 h,p1464 h,p1484 h,p1490 h,p1497 h,p1511 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1760 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1377],?_⟩
  apply pRup_cert a _ [p1153 h,p1162 h,p1170 h,p1189 h,p1209 h,p1223 h,p1227 h,p1232 h,p1239 h,p1243 h,p1248 h,p1249 h,p1250 h,p1510 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1761 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1253,1262,928,930,926,934,918,932,1232,922,1234,1260],?_⟩
  apply pRup_cert a _ [p974 h,p983 h,p1004 h,p1025 h,p1035 h,p1045 h,p1056 h,p1057 h,p1569 h,p1541 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1762 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1262,1234,928,930,926,934,918,932,1232,922,1260,1354,1474,1356,1388,1390,1476,1480,1486,1494,1496,1498,1500,1502,1506,1510,1512,1514],?_⟩
  apply pRup_cert a _ [p1569 h,p1621 h,p1682 h,p1726 h,p1760 h,p1761 h,p1564 h,p972 h,p981 h,p1002 h,p1023 h,p1033 h,p1043 h,p1049 h,p1050 h,p1541 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1763 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[427,1384,394,424,416,390,1502,428,420,1474,1372,1388,1390,1354,1498,1484,1494,1476,1496,1480,1506,1510,1514],?_⟩
  apply pRup_cert a _ [p159 h,p184 h,p202 h,p1621 h,p1622 h,p1682 h,p1760 h,p1554 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1764 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[686,668,938,664,936,1422,910,912,922,926,928,930,908,934,1454,932,940,906,1410,1436,672,914,918],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1731 h,p1570 h,p1572 h,p1629 h,p1636 h,p1646 h,p1668 h,p1585 h,p1676 h,p553 h,p629 h,p1632 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1765 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[668,664,938,936,1422,910,912,922,926,928,930,908,934,1454,932,940,906,1410,1436,672,914,918],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1731 h,p1764 h,p1570 h,p1572 h,p547 h,p555 h,p619 h,p631 h,p638 h,p1634 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1766 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[665,662,940,908,912,922,926,930,928,932,934],?_⟩
  apply pRup_cert a _ [p610 h,p615 h,p1730 h,p1653 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1767 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1454,938,940,908,912,922,926,930,928,932,934,1436,936,668,910,686,906,914,918],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1570 h,p1577 h,p1629 h,p1635 h,p1653 h,p1671 h,p1764 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1768 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[649,680,686,668,940,662,908,912,922,926,930,928,932,934],?_⟩
  apply pRup_cert a _ [p548 h,p549 h,p550 h,p554 h,p1569 h,p1652 h,p1730 h,p1529 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1769 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[938,644,908,926,930,932,940,912,918,922,928,668,906,686,910,936,1436,896],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1730 h,p1650 h,p1570 h,p1577 h,p1629 h,p1731 h,p1624 h,p1646 h,p1653 h,p1668 h,p1733 h,p827 h,p1734 h,p1767 h,p1294 h,p1309 h,p1347 h,p1350 h,p1355 h,p1356 h,p1566 h,p1768 h,p1535 h,p563 h,p582 h,p597 h,p630 h,p1529 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1770 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1455,942,922,926,928,930,908,934,896,932,1436,940,918,912],?_⟩
  apply pRup_cert a _ [p1321 h,p1357 h,p1652 h,p1628 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1771 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1372,1356,918,922,914,928,930,908,926,932,896,934,942,912,1390,394,424,427,428,1502,1474,1388,1354,1498,1484,1494,1476,1496,1480,1506,1510,1514],?_⟩
  apply pRup_cert a _ [p134 h,p159 h,p184 h,p189 h,p195 h,p202 h,p1763 h,p1681 h,p1155 h,p1164 h,p1172 h,p1191 h,p1225 h,p1234 h,p1245 h,p1255 h,p1510 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1772 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1356,1484,918,922,914,928,930,908,926,932,896,934,942,1390,394,424,427,428,1502,1474,1388,1354,1498,912,1494,1476,1496,1480,1506,1510,1514],?_⟩
  apply pRup_cert a _ [p1569 h,p1621 h,p1682 h,p1760 h,p1771 h,p1152 h,p1169 h,p1188 h,p1226 h,p1236 h,p1238 h,p1240 h,p1242 h,p1543 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1773 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1484,1354,424,427,428,1502,1474,1388,1390,394,1498,1494,1476,1496,1480,1506,1510,1514,918,922,914,928,930,908,926,932,896,934,942,912],?_⟩
  apply pRup_cert a _ [p134 h,p159 h,p184 h,p189 h,p195 h,p202 h,p1621 h,p1622 h,p1682 h,p1760 h,p1772 h,p1207 h,p1212 h,p1554 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1774 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1485,1486,390,408,410,416,420,424,388,896,906,936,912,910,922,928,932,940,384,404,1512,394,428],?_⟩
  apply pRup_cert a _ [p1374 h,p1391 h,p1413 h,p1423 h,p1426 h,p1427 h,p1430 h,p1432 h,p1436 h,p1652 h,p1730 h,p1551 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1775 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1355,1390,918,922,914,928,930,908,926,932,896,934,942,912],?_⟩
  apply pRup_cert a _ [p1149 h,p1159 h,p1166 h,p1185 h,p1194 h,p1195 h,p1196 h,p1197 h,p1198 h,p1199 h,p1200 h,p1201 h,p1510 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1776 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1484,1390,926,928,930,908,934,940,932,896,1502,1496,1480,1476,1498,1506,912,1510,424,427,428,1388,922,394,1494,1514,918,914,942],?_⟩
  apply pRup_cert a _ [p1730 h,p1775 h,p1773 h,p1358 h,p1362 h,p1370 h,p1696 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1777 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1390,1484,918,922,914,928,930,908,926,932,896,934,942,940,1502,1496,1480,1476,1498,1506,1510,424,427,428,912,394,1494,1514],?_⟩
  apply pRup_cert a _ [p1569 h,p1621 h,p1682 h,p1760 h,p1776 h,p1156 h,p1173 h,p1192 h,p1213 h,p1230 h,p1237 h,p1246 h,p1251 h,p1256 h,p1543 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1778 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[599,614,602,610,1344,616,618,896,908,912,914,918,926,928,932,940,586,1348,1352,1356,1366,1368,1374,1388],?_⟩
  apply pRup_cert a _ [p443 h,p493 h,p506 h,p1569 h,p1621 h,p1652 h,p1682 h,p1760 h,p1553 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1779 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[614,576,602,610,616,618,896,908,912,914,918,926,928,932,940,586,1348,1352,1356,1366,1368,1374,1388,592,1344,588,580,582,606,608,612,620,922,930,934,942],?_⟩
  apply pRup_cert a _ [p1569 h,p1621 h,p1652 h,p1682 h,p1730 h,p1760 h,p1778 h,p1528 h,p439 h,p465 h,p468 h,p1553 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1780 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[576,588,580,592,602,606,612,620,610,616,618,896,908,912,914,918,926,928,932,940,586,1348,1352,1356,1366,1368,1374,1388,1344,582,608,922,930,934,942],?_⟩
  apply pRup_cert a _ [p1779 h,p449 h,p472 h,p510 h,p518 h,p1503 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1781 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[577,586,602,610,616,618,896,908,912,914,918,926,928,932,940,1344,1348,1352,1356,1366,1368,1374,1388],?_⟩
  apply pRup_cert a _ [p426 h,p429 h,p431 h,p434 h,p1569 h,p1621 h,p1652 h,p1682 h,p1760 h,p1553 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1782 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[603],?_⟩
  apply pRup_cert a _ [p430 h,p444 h,p455 h,p467 h,p485 h,p498 h,p505 h,p513 h,p521 h,p522 h,p523 h,p525 h,p1504 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1783 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[586,618,578,592,580,606,620,614,1344,604,610,616,896,908,912,914,918,926,928,932,940,576,1348,1352,1356,1366,1368,1374,1388],?_⟩
  apply pRup_cert a _ [p1569 h,p1621 h,p1652 h,p1682 h,p1760 h,p1782 h,p1553 h,p1778 h,p465 h,p484 h,p494 h,p1504 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1784 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[587,580,578,592,576,606,620],?_⟩
  apply pRup_cert a _ [p464 h,p476 h,p478 h,p479 h,p480 h,p482 h,p1503 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1785 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1475,1502,926,928,930,908,934,940,932,896,922,1496,1480,1484,1476,1498,1506,912,1510],?_⟩
  apply pRup_cert a _ [p1358 h,p1362 h,p1370 h,p1730 h,p1696 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1786 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[668,1478,938,910,912,922,926,928,930,908,934,932,940,906,914,918,1476,896,936,1482,1486,1490,1494,1498,1506,1512,1514],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1577 h,p1638 h,p1629 h,p1635 h,p1680 h,p1637 h,p1766 h,p1639 h,p1765 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1787 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1436,648,686,662,670,656,666,684,644,676,936,912,922,926,928,930,908,934,910,932,940,906,938,1410],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1731 h,p1766 h,p1570 h,p1577 h,p1729 h,p1572 h,p1574 h,p1580 h,p1545 h,p1289 h,p1300 h,p1324 h,p1327 h,p1535 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1788 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1478,1516,936,896,918,930,922,910,1476,906,914,1494,1498,1506,1514,912,926,928,908,934,932,940,1510,1502,1484,938,1480,1496],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1734 h,p1577 h,p1638 h,p1629 h,p1697 h,p1414 h,p1437 h,p1444 h,p1452 h,p1637 h,p1786 h,p544 h,p552 h,p589 h,p616 h,p620 h,p623 h,p628 h,p1787 h,p1262 h,p1285 h,p1290 h,p1303 h,p1323 h,p1334 h,p1339 h,p1342 h,p1557 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1789 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1516,1502,1480,1510,1484,1494,1476,1496,936,896,918,930,922,910,906,914,1498,1506,1514,912,926,928,908,934,932,940,938],?_⟩
  apply pRup_cert a _ [p1785 h,p1788 h,p1392 h,p1395 h,p1511 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1790 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1517,1514,936,896,918,930,922,910,1476,906,914,1494,1498,1506,938,912,926,928,908,934,932,940],?_⟩
  apply pRup_cert a _ [p1398 h,p1421 h,p1443 h,p1458 h,p1501 h,p1652 h,p1730 h,p1734 h,p1786 h,p1577 h,p1638 h,p1629 h,p544 h,p552 h,p589 h,p616 h,p620 h,p623 h,p628 h,p1637 h,p1787 h,p1262 h,p1285 h,p1290 h,p1303 h,p1323 h,p1334 h,p1339 h,p1342 h,p1557 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1791 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1514,1496,936,896,918,930,922,910,1476,906,914,1494,1498,1506,912,926,928,908,934,932,940,1480,1510,1484,938],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1734 h,p1790 h,p1577 h,p1638 h,p1629 h,p1789 h,p1396 h,p1418 h,p1441 h,p1456 h,p1491 h,p1637 h,p1786 h,p544 h,p552 h,p589 h,p616 h,p620 h,p623 h,p628 h,p1787 h,p1262 h,p1285 h,p1290 h,p1303 h,p1323 h,p1334 h,p1339 h,p1342 h,p1557 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1792 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1496,1510,926,928,930,908,934,940,932,896,1498,922,1494,1484,1480,1506,1476,912,936,918,910,906,914,938],?_⟩
  apply pRup_cert a _ [p1791 h,p1369 h,p1453 h,p1486 h,p1492 h,p1502 h,p1511 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1793 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1510,1480,918,922,926,928,930,908,934,940,932,896,1498,1484,1476,1494,912,1506,936,910,906,914,938],?_⟩
  apply pRup_cert a _ [p1569 h,p1730 h,p1792 h,p1394 h,p1446 h,p1470 h,p1471 h,p1473 h,p1476 h,p1547 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1794 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1511,1506,936,896,918,930,922,910,1476,906,914,1494,1498,938,912,926,928,908,934,932,940],?_⟩
  apply pRup_cert a _ [p1397 h,p1420 h,p1442 h,p1457 h,p1498 h,p1499 h,p1652 h,p1730 h,p1734 h,p1786 h,p1577 h,p1638 h,p1629 h,p544 h,p552 h,p589 h,p616 h,p620 h,p623 h,p628 h,p1637 h,p1787 h,p1262 h,p1285 h,p1290 h,p1303 h,p1323 h,p1334 h,p1339 h,p1342 h,p1557 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1795 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1506,1498,936,896,918,930,922,910,1476,906,914,1494,938,912,926,928,908,934,932,940,1484],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1734 h,p1794 h,p1577 h,p1638 h,p1629 h,p1793 h,p1390 h,p1399 h,p1401 h,p1403 h,p1410 h,p1411 h,p1637 h,p1786 h,p544 h,p552 h,p589 h,p616 h,p620 h,p623 h,p628 h,p1787 h,p1262 h,p1285 h,p1290 h,p1303 h,p1323 h,p1334 h,p1339 h,p1342 h,p1557 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1796 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1507],?_⟩
  apply pRup_cert a _ [p1366 h,p1384 h,p1408 h,p1431 h,p1450 h,p1463 h,p1472 h,p1483 h,p1489 h,p1495 h,p1496 h,p1511 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1797 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[584,612,942,576,598,580,606,592,588,934,620,896,908,912,918,926,928,922,932,930,940,578],?_⟩
  apply pRup_cert a _ [p1569 h,p1730 h,p1782 h,p1503 h,p463 h,p515 h,p516 h,p518 h,p1528 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1798 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[617,612,592,588,580,606,576,620],?_⟩
  apply pRup_cert a _ [p450 h,p473 h,p511 h,p519 h,p524 h,p1503 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1799 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[585,586,1368,1348,578,616,896,908,912,914,918,926,928,932,940,1352,1356,1366,1344,1374,1388],?_⟩
  apply pRup_cert a _ [p427 h,p452 h,p466 h,p468 h,p469 h,p470 h,p472 h,p474 h,p475 h,p1783 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1800 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[578,612,896,908,912,914,918,926,928,932,940,1348,1352,1356,1366,1368,1374,1388,942,576,1344,580,606,592,588,934,620,922,930],?_⟩
  apply pRup_cert a _ [p1782 h,p1784 h,p1798 h,p1799 h,p1797 h,p462 h,p507 h,p508 h,p512 h,p1780 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1801 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[612,588,942,576,580,606,592,934,620,896,908,912,918,926,928,922,932,930,940,914,1348,1352,1356,1366,1368,1374,1388,1344],?_⟩
  apply pRup_cert a _ [p1569 h,p1730 h,p1782 h,p1800 h,p438 h,p439 h,p443 h,p446 h,p447 h,p449 h,p1528 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1802 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[613,1348,1368,896,908,912,914,918,926,928,932,940,1352,1356,1366,1344,1374,1388],?_⟩
  apply pRup_cert a _ [p433 h,p448 h,p458 h,p471 h,p488 h,p501 h,p509 h,p517 h,p527 h,p530 h,p535 h,p537 h,p1504 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1803 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[593,618,1368,586,578,610,616,896,908,912,914,918,926,928,932,940,1348,614,1352,1356,1366,1344,1374,1388],?_⟩
  apply pRup_cert a _ [p492 h,p498 h,p499 h,p1569 h,p1621 h,p1652 h,p1682 h,p1760 h,p1553 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1804 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[591,618,584,598,1348,1368,614,616,586,610,896,908,912,914,918,926,928,932,940,578,1352,1356,1366,1344,1374,1388],?_⟩
  apply pRup_cert a _ [p429 h,p454 h,p484 h,p492 h,p494 h,p495 h,p496 h,p497 h,p1504 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1805 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[618,598,584,578,1348,1368,614,616,586,610,896,908,912,914,918,926,928,932,940,1352,1356,1366,1344,1374,1388],?_⟩
  apply pRup_cert a _ [p1569 h,p1621 h,p1652 h,p1682 h,p1760 h,p1782 h,p1802 h,p1803 h,p1804 h,p1781 h,p1553 h,p456 h,p486 h,p514 h,p526 h,p528 h,p1503 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1806 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[598,616,584,614,1348,1368,578,586,610,896,908,912,914,918,926,928,932,940,1352,1356,1366,1344,1374,1388],?_⟩
  apply pRup_cert a _ [p1782 h,p1802 h,p1805 h,p436 h,p461 h,p491 h,p504 h,p520 h,p533 h,p540 h,p1503 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1807 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[616,586,1344,610,614,896,908,912,914,918,926,928,932,940,1348,1352,1356,1366,1368,1374,1388,584,578],?_⟩
  apply pRup_cert a _ [p1782 h,p1806 h,p512 h,p1778 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1808 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[617],?_⟩
  apply pRup_cert a _ [p435 h,p450 h,p460 h,p473 h,p490 h,p503 h,p511 h,p519 h,p524 h,p532 h,p536 h,p539 h,p1503 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1809 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[586,610,614,896,908,912,914,918,926,928,932,940,1348,1352,1356,1366,1368,1374,1388,1344,578],?_⟩
  apply pRup_cert a _ [p1808 h,p1799 h,p1807 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1810 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[587],?_⟩
  apply pRup_cert a _ [p428 h,p440 h,p453 h,p477 h,p481 h,p483 h,p1784 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1811 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[614,914,584,592,896,908,912,578,918,926,928,932,940,1348,1352,1356,1366,1368,1374,1388,1344],?_⟩
  apply pRup_cert a _ [p1782 h,p1802 h,p1808 h,p1810 h,p1807 h,p432 h,p457 h,p487 h,p508 h,p516 h,p529 h,p534 h,p1503 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1812 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[615],?_⟩
  apply pRup_cert a _ [p434 h,p449 h,p459 h,p472 h,p489 h,p502 h,p510 h,p518 h,p523 h,p531 h,p535 h,p538 h,p1503 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1813 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1498,1494,938,896,918,930,922,936,1476,906,914,910,912,926,928,908,934,932,940],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1734 h,p1796 h,p1577 h,p1638 h,p1629 h,p1795 h,p1391 h,p1413 h,p1422 h,p1424 h,p1434 h,p1435 h,p1637 h,p1786 h,p544 h,p552 h,p589 h,p616 h,p620 h,p623 h,p628 h,p1787 h,p1262 h,p1285 h,p1290 h,p1303 h,p1323 h,p1334 h,p1339 h,p1342 h,p1557 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1814 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1494,1476,938,896,918,930,922,936,906,914,910,912,926,928,908,934,932,940],?_⟩
  apply pRup_cert a _ [p1813 h,p1364 h,p1406 h,p1427 h,p1447 h,p1469 h,p1477 h,p1478 h,p1480 h,p1481 h,p1511 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1815 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1476,934,926,928,922,908,930,940,932,912,896,938,918,936,906,914,910],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1730 h,p1796 h,p1814 h,p1393 h,p1404 h,p1425 h,p1445 h,p1459 h,p1460 h,p1461 h,p1462 h,p1464 h,p1465 h,p1468 h,p1546 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1816 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[977,992,1504,1488,798,794,796,790,998,812,780,784,806,788,1516,1478,1480,996,1496,1510,1494,1484],?_⟩
  apply pRup_cert a _ [p880 h,p893 h,p908 h,p914 h,p915 h,p917 h,p919 h,p920 h,p921 h,p1537 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1817 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[789,784,798,794,644,648,666,670,672,676,678,930,926,934,918,932,922,680,682,658,674,654,908,928,780,940,912,1437],?_⟩
  apply pRup_cert a _ [p649 h,p702 h,p704 h,p706 h,p708 h,p709 h,p712 h,p1262 h,p1290 h,p1303 h,p1316 h,p1330 h,p1339 h,p1342 h,p1343 h,p1344 h,p1539 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1818 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[813,794,408,394,424,416,798,390,662,428,669],?_⟩
  apply pRup_cert a _ [p660 h,p712 h,p738 h,p1728 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1819 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[993,686,662,658,670,666,644,672,678,680,650,664,682,654],?_⟩
  apply pRup_cert a _ [p902 h,p916 h,p929 h,p945 h,p951 h,p952 h,p954 h,p1532 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1820 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[167,128,152,148,144,1488,160,164,172,778,786,790,794,802,806,808,810,814,1478,1480,1484,1496,1500,1502,1504,1508,1516],?_⟩
  apply pRup_cert a _ [p22 h,p40 h,p85 h,p1683 h,p1550 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1821 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[141,128,142,170,162,146,152,776,780,784,788,790,794,796,800,804,806,812],?_⟩
  apply pRup_cert a _ [p26 h,p41 h,p43 h,p1513 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1822 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[169,166,1448,160,144,172,1408,1410,1412,1418,1422,1430,1432,1434,1442,1444,140,1450,1454],?_⟩
  apply pRup_cert a _ [p23 h,p86 h,p1514 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1823 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[137,128,142,170,162,146,152,776,168,780,784,788,790,794,796,800,804,806,812],?_⟩
  apply pRup_cert a _ [p16 h,p25 h,p1513 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1824 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[128,160,142,170,162,146,152,780,784,788,790,794,796,800,804,806,812,1448,776,144,172,1408,1410,1412,1418,1422,1430,1432,1434,1442,1444,1450,1454,148,1488,164,778,786,802,808,810,814,1478,1480,1484,1496,1500,1502,1504,1508,1516],?_⟩
  apply pRup_cert a _ [p1820 h,p1821 h,p1822 h,p1823 h,p1514 h,p30 h,p88 h,p1513 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1825 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[160,146,144,172,1408,1410,1412,1418,1422,1430,1432,1434,1442,1444,1450,1454,142,170,162,1448,152,780,784,788,790,794,796,800,804,806,812,776,148,1488,164,778,786,802,808,810,814,1478,1480,1484,1496,1500,1502,1504,1508,1516],?_⟩
  apply pRup_cert a _ [p1824 h,p0 h,p2 h,p7 h,p11 h,p1514 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1826 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[146,144,142,170,162,152,780,784,788,790,794,796,800,804,806,812,776,172,1408,1410,1412,1418,1422,1430,1432,1434,1442,1444,1450,1454,1448,148,1488,164,778,786,802,808,810,814,1478,1480,1484,1496,1500,1502,1504,1508,1516],?_⟩
  apply pRup_cert a _ [p1825 h,p8 h,p31 h,p90 h,p92 h,p1513 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1827 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[144,170,152,148,164,172,778,786,790,794,802,806,808,810,814,1478,1480,1484,1496,1500,1502,1504,1508,1516,142,1488,162,780,784,788,796,800,804,812,776,1408,1410,1412,1418,1422,1430,1432,1434,1442,1444,1450,1454,1448],?_⟩
  apply pRup_cert a _ [p1683 h,p1826 h,p5 h,p18 h,p36 h,p61 h,p62 h,p1550 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1828 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[170,172,142,162,152,780,784,788,790,794,796,800,804,806,812,148,164,776,778,786,802,808,810,814,1478,1480,1484,1496,1500,1502,1504,1508,1516,1488,1408,1410,1412,1418,1422,1430,1432,1434,1442,1444,1450,1454,1448],?_⟩
  apply pRup_cert a _ [p1827 h,p4 h,p27 h,p52 h,p56 h,p58 h,p1513 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1829 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[172,162,152,148,164,778,786,790,794,802,806,808,810,814,1478,1480,1484,1496,1500,1502,1504,1508,1516,142,1488,780,784,788,796,800,804,812,776,1408,1410,1412,1418,1422,1430,1432,1434,1442,1444,1450,1454,1448],?_⟩
  apply pRup_cert a _ [p1683 h,p1828 h,p13 h,p24 h,p42 h,p57 h,p87 h,p91 h,p1550 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1830 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[162,148,142,152,780,784,788,790,794,796,800,804,806,812,776,164,778,786,802,808,810,814,1478,1480,1484,1496,1500,1502,1504,1508,1516,1488,1408,1410,1412,1418,1422,1430,1432,1434,1442,1444,1450,1454,1448],?_⟩
  apply pRup_cert a _ [p1829 h,p14 h,p34 h,p65 h,p103 h,p104 h,p105 h,p1513 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1831 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[163,1448,1408,1410,1412,1418,1422,1430,1432,1434,1442,1444,1450,1454],?_⟩
  apply pRup_cert a _ [p21 h,p39 h,p55 h,p84 h,p89 h,p94 h,p95 h,p1514 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1832 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[165,170,142,776,162,152,128,780,784,788,790,794,796,800,804,806,812],?_⟩
  apply pRup_cert a _ [p32 h,p63 h,p96 h,p99 h,p1513 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1833 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[170,142,776,152,128,780,784,788,790,794,796,800,804,806,812,172,778,786,802,808,810,814,1478,1480,1484,1496,1500,1502,1504,1508,1516,1488,1408,1410,1412,1418,1422,1430,1432,1434,1442,1444,1450,1454,1448],?_⟩
  apply pRup_cert a _ [p1831 h,p1832 h,p1828 h,p19 h,p37 h,p53 h,p67 h,p68 h,p70 h,p1514 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1834 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[142,152,780,784,788,790,794,796,800,804,806,812,776,778,786,802,808,810,814,1478,1480,1484,1496,1500,1502,1504,1508,1516,1488,1408,1410,1412,1418,1422,1430,1432,1434,1442,1444,1450,1454,1448,128,172],?_⟩
  apply pRup_cert a _ [p1831 h,p1833 h,p72 h,p97 h,p1829 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1835 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[152,128,172,144,1488,778,786,790,794,802,806,808,810,814,1478,1480,1484,1496,1500,1502,1504,1508,1516,780,784,788,796,800,804,812,776,1408,1410,1412,1418,1422,1430,1432,1434,1442,1444,1450,1454,1448],?_⟩
  apply pRup_cert a _ [p1834 h,p17 h,p35 h,p47 h,p48 h,p50 h,p1514 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1836 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[153,1448,1454,1450,1408,1410,1412,1418,1422,1430,1432,1434,1442,1444],?_⟩
  apply pRup_cert a _ [p20 h,p38 h,p54 h,p75 h,p76 h,p79 h,p82 h,p1514 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1837 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[143,778,1488,172,786,790,794,802,806,808,810,814,1478,1480,1484,1496,1500,1502,1504,1508,1516,780,784,788,796,800,804,812,776,1408,1410,1412,1418,1422,1430,1432,1434,1442,1444,1450,1454,1448],?_⟩
  apply pRup_cert a _ [p3 h,p44 h,p46 h,p1835 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1838 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[804,776,784,780,790,794,806,164,1478,1480,1484,1496,1500,1502,1504,1508,1516,1488,1422,1450,172,1437,930,926,934,918,932,922,908,928,940,912],?_⟩
  apply pRup_cert a _ [p1262 h,p1276 h,p1285 h,p1303 h,p1323 h,p1330 h,p1334 h,p1339 h,p1340 h,p1342 h,p1344 h,p1652 h,p1662 h,p1730 h,p1731 h,p1831 h,p1836 h,p1629 h,p1680 h,p1624 h,p1766 h,p544 h,p552 h,p581 h,p596 h,p616 h,p620 h,p621 h,p622 h,p623 h,p624 h,p625 h,p626 h,p1706 h,p662 h,p700 h,p705 h,p723 h,p726 h,p727 h,p730 h,p731 h,p732 h,p733 h,p1837 h,p1829 h,p1834 h,p6 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1839 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1251,934,930,926,928,918,932,922],?_⟩
  apply pRup_cert a _ [p1054 h,p1707 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1840 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1437,806,796,804,794,790,788,812,776,784,798,800,918,912,908,926,922,928,932,930,940,934,1422],?_⟩
  apply pRup_cert a _ [p1662 h,p1726 h,p1730 h,p1839 h,p1629 h,p1680 h,p1766 h,p544 h,p552 h,p581 h,p596 h,p616 h,p620 h,p622 h,p623 h,p624 h,p625 h,p626 h,p1725 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1841 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[669,686,1250,806,664,662,1222,796,804,794,790,788,812,776,784,798,800],?_⟩
  apply pRup_cert a _ [p544 h,p552 h,p581 h,p596 h,p616 h,p620 h,p622 h,p623 h,p624 h,p625 h,p626 h,p1725 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1842 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[686,806,908,912,922,926,930,928,932,934,938,918,906,910,936,896,940,796,804,794,790,788,812,776,784,798,800],?_⟩
  apply pRup_cert a _ [p1652 h,p1726 h,p1730 h,p1839 h,p1577 h,p1629 h,p1840 h,p1766 h,p1841 h,p1769 h,p546 h,p1676 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1843 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[129,668,666,664,644,662],?_⟩
  apply pRup_cert a _ [p0 h,p1 h,p2 h,p3 h,p4 h,p5 h,p6 h,p8 h,p9 h,p10 h,p11 h,p12 h,p13 h,p14 h,p15 h,p1512 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1844 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[139,140,128,172,148,144,164,136,160,778,786,790,794,802,806,808,810,814,1478,1480,1484,1488,1496,1500,1502,1504,1508,1516],?_⟩
  apply pRup_cert a _ [p29 h,p30 h,p1683 h,p1550 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1845 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[152,140,148,160,162,164,144,142,172,136,644,662,664,666,668,1488,778,786,790,794,802,806,808,810,814,1478,1480,1484,1496,1500,1502,1504,1508,1516],?_⟩
  apply pRup_cert a _ [p1683 h,p1843 h,p1550 h,p1820 h,p1844 h,p61 h,p86 h,p87 h,p88 h,p1512 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1846 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[140,160,148,142,162,164,144,172,136,644,662,664,666,668,1488,778,786,790,794,802,806,808,810,814,1478,1480,1484,1496,1500,1502,1504,1508,1516],?_⟩
  apply pRup_cert a _ [p1843 h,p1845 h,p1844 h,p60 h,p79 h,p80 h,p81 h,p83 h,p1512 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1847 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1231,1240,776,796,1482,804,814,808,810,786,806,1222,798,802,1236,1232,1248,1260,1478,1216,1484,1488,1494,1496,1498,1504,1516],?_⟩
  apply pRup_cert a _ [p998 h,p1000 h,p1683 h,p1552 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1848 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1240,1216,776,796,1482,804,814,808,810,786,806,1222,798,802,1232,1260,1478,1484,1488,1494,1496,1498,1504,1516,794,812,790,788,784,800,1256,1262,1250,1234],?_⟩
  apply pRup_cert a _ [p1683 h,p1718 h,p1721 h,p1847 h,p1538 h,p1030 h,p1041 h,p1552 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1849 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1241,1244,918,928,930,926,934,932,1262,1232,896,1236,1256,922,1260,1234],?_⟩
  apply pRup_cert a _ [p980 h,p999 h,p1037 h,p1569 h,p1652 h,p1540 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1850 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1244,1234,918,928,930,926,934,932,1262,1232,896,1256,1260,922,776,796,1482,804,814,808,810,786,806,798,802,1478,1484,1488,1494,1496,1498,1504,1516,794,812,790,788,784,800],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1702 h,p1707 h,p1721 h,p1849 h,p1848 h,p965 h,p967 h,p976 h,p1540 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1851 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1234,1262,796,1482,804,814,808,810,786,806,798,802,1232,1260,1478,1484,1488,1494,1496,1498,1504,1516,794,812,790,788,784,800,1256,776,918,928,930,926,934,932,896,922],?_⟩
  apply pRup_cert a _ [p1702 h,p1707 h,p1850 h,p971 h,p1032 h,p1848 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1852 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1235,1248,776,796,1482,804,814,808,810,786,806,1222,798,802,1236,1232,1478,1260,1484,1488,1494,1496,1498,1504,1516],?_⟩
  apply pRup_cert a _ [p969 h,p1014 h,p1015 h,p1016 h,p1683 h,p1552 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1853 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1256,1232,776,796,1482,804,814,808,810,786,806,798,802,1478,1260,1484,1488,1494,1496,1498,1504,1516,794,812,790,788,784,800,918,928,930,926,934,932,896,922],?_⟩
  apply pRup_cert a _ [p1683 h,p1702 h,p1707 h,p1718 h,p1721 h,p1852 h,p1851 h,p978 h,p1031 h,p1039 h,p1042 h,p1552 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1854 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1232,1260,776,796,1482,804,814,808,810,786,806,798,802,1478,1484,1488,1494,1496,1498,1504,1516,794,812,790,788,784,800,918,928,930,926,934,932,896,922],?_⟩
  apply pRup_cert a _ [p1683 h,p1702 h,p1707 h,p1853 h,p1721 h,p975 h,p1029 h,p1036 h,p1040 h,p1049 h,p1552 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1855 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1233,796,794,790,798,800,804,806,812,788,1222,776,1250,784],?_⟩
  apply pRup_cert a _ [p1008 h,p1010 h,p1723 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1856 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[781,790,794,776,784,1482,1478,1484,1488,1494,1496,1498,1504,1516,918,928,930,926,934,932,896,922],?_⟩
  apply pRup_cert a _ [p665 h,p666 h,p669 h,p670 h,p671 h,p672 h,p673 h,p674 h,p675 h,p676 h,p677 h,p678 h,p1726 h,p1839 h,p1855 h,p1854 h,p977 h,p1006 h,p1021 h,p1038 h,p1059 h,p1061 h,p1062 h,p1538 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1857 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[419,404,896,424,394,426,428,908,918,922,926,928,930,932,934],?_⟩
  apply pRup_cert a _ [p122 h,p157 h,p182 h,p193 h,p1569 h,p1652 h,p1518 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1858 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[404,410,896,424,394,426,908,918,922,926,928,930,932,934,780,1478,1482,798,786,776,790,796,408,800,804,806,810,814,428,1486,1488,1496,1498,1512,1516],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1693 h,p1796 h,p1857 h,p1555 h,p106 h,p109 h,p111 h,p116 h,p1518 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1859 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[533,554,780,776,798,788,784,552,518,790,794,796,804,806],?_⟩
  apply pRup_cert a _ [p320 h,p368 h,p382 h,p391 h,p393 h,p398 h,p1505 h,p1525 h,p735 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1860 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[515,552,776,518,532,546,554,780,784,794,796,798,800,804,806,814,1478,1482,1486,1490,1494,1496,1512,1514,1516],?_⟩
  apply pRup_cert a _ [p316 h,p329 h,p331 h,p332 h,p333 h,p1796 h,p1563 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1861 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[410,426,780,784,794,796,798,804,806,1478,1482,1486,1490,1494,1496,1512,1514,1516,896,906,936,938,908,910,912,918,922,926,928,930,932,934,788,790,416,776,390],?_⟩
  apply pRup_cert a _ [p1505 h,p1569 h,p1652 h,p1755 h,p1756 h,p1796 h,p734 h,p742 h,p1606 h,p1623 h,p1716 h,p1686 h,p1859 h,p1717 h,p1860 h,p1527 h,p325 h,p376 h,p390 h,p401 h,p406 h,p1563 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1862 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[426,416,896,908,918,922,926,928,930,932,934,780,784,794,796,798,804,806,1478,1482,1486,1490,1494,1496,1512,1514,1516,906,936,938,910,912,788,790,428,776],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1755 h,p1756 h,p1608 h,p1861 h,p120 h,p154 h,p162 h,p176 h,p180 h,p1518 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1863 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[427,428,1478,1482,394,798,424,786,780,390,776,790,796,800,804,806,810,814,1486,1488,1496,1498,1512,1516],?_⟩
  apply pRup_cert a _ [p114 h,p165 h,p173 h,p178 h,p192 h,p1796 h,p1555 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1864 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[428,788,908,918,922,926,928,930,932,934,780,784,794,796,798,804,806,1478,1482,1486,1490,1494,1496,1512,1514,1516,906,936,938,910,912,896,790,776,1488,1498],?_⟩
  apply pRup_cert a _ [p1505 h,p1652 h,p1755 h,p1756 h,p701 h,p734 h,p741 h,p742 h,p1693 h,p1863 h,p1593 h,p1862 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1865 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[788,796,784,794,780,798,804,806,1478,1482,1486,1490,1494,1496,1512,1514,1516,896,906,936,938,908,910,912,918,922,926,928,930,932,934,790,776,1488,1498],?_⟩
  apply pRup_cert a _ [p1864 h,p135 h,p179 h,p190 h,p201 h,p1861 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1866 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1455,796,804,806,794,780,812,784,790,814,798,776,1422,1450,1478,1482,1486,1490,1496,1504,1512,1514],?_⟩
  apply pRup_cert a _ [p1268 h,p1294 h,p1309 h,p1333 h,p1347 h,p1350 h,p1356 h,p1796 h,p1556 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1867 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1415,1408,912,922,926,928,930,908,934,910,932,940,906,938,1454,936],?_⟩
  apply pRup_cert a _ [p1270 h,p1289 h,p1290 h,p1569 h,p1652 h,p1545 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1868 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1410,1436,804,806,794,796,812,784,790,814,798,776,1408,1478,1482,1486,1490,1496,1504,1512,1514,912,922,926,928,930,908,934,936,932,940,906,938,910,780],?_⟩
  apply pRup_cert a _ [p1505 h,p1569 h,p1652 h,p706 h,p1570 h,p1577 h,p1866 h,p1545 h,p1574 h,p1867 h,p1300 h,p1322 h,p1327 h,p1539 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1869 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1411,1408,804,806,794,796,812,784,790,814,798,776,780,1422,1414,1450,1478,1482,1486,1490,1496,1504,1512,1514],?_⟩
  apply pRup_cert a _ [p1271 h,p1274 h,p1277 h,p1278 h,p1280 h,p1796 h,p1556 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1870 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1408,796,804,806,794,780,812,784,790,814,798,776,1478,1482,1486,1490,1496,1504,1512,1514,912,922,926,928,930,908,934,936,932,940,906,938,910],?_⟩
  apply pRup_cert a _ [p1505 h,p1652 h,p706 h,p1577 h,p1638 h,p1866 h,p1867 h,p1869 h,p1868 h,p1303 h,p1330 h,p1339 h,p1342 h,p1539 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1871 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[796,798,938,910,912,922,926,928,930,908,934,932,940,906,914,918,804,806,794,784,790,936,776,896],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1815 h,p1577 h,p1638 h,p1629 h,p1371 h,p1373 h,p1374 h,p1375 h,p1376 h,p1377 h,p1378 h,p1379 h,p1380 h,p1383 h,p1387 h,p1388 h,p1389 h,p1766 h,p1856 h,p1865 h,p712 h,p713 h,p1866 h,p1870 h,p1258 h,p1259 h,p1260 h,p1262 h,p1263 h,p1264 h,p1265 h,p1266 h,p1665 h,p1635 h,p1765 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1872 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1409,936,938,910,912,922,926,928,930,908,934,932,940,906,914,918],?_⟩
  apply pRup_cert a _ [p1258 h,p1259 h,p1260 h,p1261 h,p1262 h,p1263 h,p1264 h,p1265 h,p1266 h,p1267 h,p1268 h,p1652 h,p1730 h,p1665 h,p1629 h,p1635 h,p1766 h,p1765 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1873 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[668,1454,938,910,912,922,926,928,930,908,934,936,932,940,906,1410,914,918],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1577 h,p1629 h,p1635 h,p1680 h,p1766 h,p1765 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1874 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[172,1454,784,806,790,794,812,800,804,796,1408,776,778,786,802,808,810,814,1478,1480,1484,1496,1500,1502,1504,1508,1516,1488,1410,1422,1450,780,788,930,926,934,918,932,922,908,928,940,912,1437],?_⟩
  apply pRup_cert a _ [p1285 h,p1303 h,p1323 h,p1330 h,p1334 h,p1339 h,p1340 h,p1342 h,p1838 h,p1836 h,p1837 h,p10 h,p1834 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1875 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1454,780,776,812,788,784,790,794,796,800,804,806,778,786,802,808,810,814,1478,1480,1484,1496,1500,1502,1504,1508,1516,1488,1410,930,926,934,918,932,922,908,928,940,912,936,910,906,938,914],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1734 h,p1872 h,p1873 h,p1577 h,p1638 h,p1629 h,p544 h,p552 h,p589 h,p616 h,p620 h,p623 h,p628 h,p1787 h,p1285 h,p1303 h,p1323 h,p1330 h,p1334 h,p1339 h,p1340 h,p1342 h,p1874 h,p1831 h,p1836 h,p51 h,p73 h,p98 h,p1830 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1876 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[173,162,780,812,788,128,152,784,776,790,794,796,800,804,806,142],?_⟩
  apply pRup_cert a _ [p34 h,p65 h,p103 h,p104 h,p105 h,p1513 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1877 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[168,146,128,778,786,790,794,802,806,808,810,814,1478,1480,1484,152,1496,1500,1502,1504,1508,1516,142,162,170,776,1488,780,784,788,796,800,804,812,138],?_⟩
  apply pRup_cert a _ [p1513 h,p1683 h,p1821 h,p1823 h,p1832 h,p1876 h,p58 h,p74 h,p88 h,p92 h,p1550 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1878 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[146,170,128,778,786,790,794,802,806,808,810,814,1478,1480,1484,152,1496,1500,1502,1504,1508,1516,142,162,1488,776,780,784,788,796,800,804,812,138],?_⟩
  apply pRup_cert a _ [p1683 h,p1821 h,p1832 h,p1876 h,p1877 h,p23 h,p56 h,p71 h,p86 h,p90 h,p1550 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1879 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[170,138,128,778,786,790,794,802,806,808,810,814,1478,1480,1484,152,1496,1500,1502,1504,1508,1516,142,162,776,780,784,788,796,800,804,812,1488],?_⟩
  apply pRup_cert a _ [p1683 h,p1832 h,p1876 h,p1878 h,p18 h,p36 h,p52 h,p59 h,p61 h,p62 h,p1550 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1880 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[171,172,128,1488,778,786,790,794,802,806,808,810,814,1478,1480,1484,152,1496,1500,1502,1504,1508,1516],?_⟩
  apply pRup_cert a _ [p24 h,p42 h,p57 h,p72 h,p87 h,p91 h,p97 h,p1683 h,p1550 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1881 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[162,142,778,786,790,794,802,806,808,810,814,1478,1480,1484,1488,1496,1500,1502,1504,1508,1516,152,128,776,780,784,788,796,800,804,812],?_⟩
  apply pRup_cert a _ [p1876 h,p1880 h,p1832 h,p1879 h,p16 h,p26 h,p27 h,p28 h,p31 h,p1844 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1882 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[163,778,1516,1488,786,790,794,802,806,808,810,814,1478,1480,1484,1508,1496,1500,1502,1504],?_⟩
  apply pRup_cert a _ [p9 h,p21 h,p39 h,p55 h,p69 h,p77 h,p84 h,p89 h,p93 h,p95 h,p1683 h,p1550 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1883 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[128,164,1488,778,786,790,794,802,806,808,810,814,1478,1480,1484,152,1496,1500,1502,1504,1508,1516,776,780,784,788,796,800,804,812],?_⟩
  apply pRup_cert a _ [p1683 h,p1882 h,p1881 h,p17 h,p35 h,p44 h,p45 h,p47 h,p48 h,p51 h,p1550 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1884 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[645,668,662,940,908,912,922,926,930,928,932,934],?_⟩
  apply pRup_cert a _ [p546 h,p547 h,p1730 h,p1676 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1885 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[152,778,1488,786,790,794,802,806,808,810,814,1478,1480,1484,128,1496,1500,1502,1504,1508,1516,776,780,784,788,796,800,804,812],?_⟩
  apply pRup_cert a _ [p1882 h,p1883 h,p1881 h,p49 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1886 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[668,686,926,908,932,940,912,930,922,928,918,906,938,910,936,896,934],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1577 h,p1629 h,p1680 h,p1884 h,p1769 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1887 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[807,644,1437,648,666,670,672,676,678,686,930,926,934,918,932,922,680,682,658,674,654,908,928,940,912],?_⟩
  apply pRup_cert a _ [p657 h,p674 h,p694 h,p709 h,p720 h,p729 h,p736 h,p739 h,p1505 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1888 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[427,814,1516,1504,1488,798,794,796,786,778,812,790,1484,1478,808,1496,1480,804,802,1510,1494,662,940,908,912,922,926,930,928,932,934,394,424,810,800,806,788,780,784],?_⟩
  apply pRup_cert a _ [p134 h,p165 h,p184 h,p189 h,p201 h,p1746 h,p1766 h,p1796 h,p1745 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1889 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[993,794,1488,1516,796,798,790,804,808,810,786,1496,814,800,1478,778,1484,1480,1510],?_⟩
  apply pRup_cert a _ [p884 h,p902 h,p916 h,p929 h,p937 h,p951 h,p953 h,p954 h,p1683 h,p1796 h,p1561 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1890 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[961,980,998,992,976,687,994,972,1004],?_⟩
  apply pRup_cert a _ [p547 h,p609 h,p615 h,p619 h,p628 h,p631 h,p877 h,p879 h,p881 h,p886 h,p888 h,p889 h,p891 h,p1533 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1891 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[980,994,998,976,687,972,1004,1516,1488,794,796,798,790,804,808,810,786,814,800,778,1480,1510,1484,1478,1496],?_⟩
  apply pRup_cert a _ [p547 h,p609 h,p615 h,p619 h,p628 h,p631 h,p1683 h,p1796 h,p1889 h,p1890 h,p1561 h,p895 h,p910 h,p924 h,p939 h,p941 h,p942 h,p944 h,p1533 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1892 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[994,972,794,796,798,806,812,788,780,784,976,687,790,1516,1488,804,808,810,786,814,800,778,1480,1510,1484,1478,1496],?_⟩
  apply pRup_cert a _ [p1746 h,p1889 h,p1735 h,p1891 h,p882 h,p922 h,p928 h,p931 h,p1737 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1893 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[972,976,1488,1502,1480,1496,1510,1494,1500,798,796,802,808,804,786,794,810,1484,1516,778,814,1504,806,812,788,780,784,687,790,800,1478],?_⟩
  apply pRup_cert a _ [p1683 h,p1746 h,p1889 h,p1892 h,p1735 h,p885 h,p930 h,p935 h,p938 h,p1562 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1894 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[973,790,794,796,798,806,812,788,780,784],?_⟩
  apply pRup_cert a _ [p878 h,p900 h,p901 h,p902 h,p903 h,p904 h,p907 h,p1739 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1895 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[777,687,1488,1516,1478,1480,1496,1510,1494,1484,1502,1500,1504],?_⟩
  apply pRup_cert a _ [p644 h,p645 h,p647 h,p648 h,p649 h,p650 h,p651 h,p652 h,p653 h,p654 h,p655 h,p656 h,p657 h,p658 h,p659 h,p660 h,p661 h,p1746 h,p1894 h,p1889 h,p1893 h,p918 h,p1816 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1896 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[806,784,798,796,776,938,910,912,922,926,928,930,908,934,932,940,906,914,918,794,936,790,896],?_⟩
  apply pRup_cert a _ [p1871 h,p673 h,p708 h,p738 h,p1506 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1897 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[784,790,794,798,796,938,910,912,922,926,928,930,908,934,932,940,906,914,918,936,776,896],?_⟩
  apply pRup_cert a _ [p1896 h,p674 h,p709 h,p736 h,p739 h,p1505 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1898 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[413,426,424,798,802,812,788,780,394,776,416,794,796,790,804,806,908,922,926,928,930,932,934,918],?_⟩
  apply pRup_cert a _ [p111 h,p133 h,p155 h,p171 h,p186 h,p1517 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1899 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[402,430,896,424,394,426,908,918,922,926,928,930,932,934,776,798,802,812,780,788,416,794,796,790,804,806],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1708 h,p1898 h,p1608 h,p1711 h,p1517 h,p106 h,p110 h,p1518 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1900 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[403,426,424,394,776,908,918,922,926,928,930,932,934,780,1478,1482,798,786,896,790,796,428,800,804,806,810,814,1486,1488,1496,1498,1512,1516],?_⟩
  apply pRup_cert a _ [p152 h,p153 h,p154 h,p1858 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1901 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[426,780,776,908,918,922,926,928,930,932,934,896,1478,1482,798,786,790,796,800,804,806,810,814,1486,1488,1496,1498,1512,1516,802,812,788,794,936,906],?_⟩
  apply pRup_cert a _ [p1652 h,p1708 h,p1755 h,p1756 h,p1593 h,p1900 h,p1899 h,p167 h,p175 h,p180 h,p1858 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1902 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[790,796,798,776,908,918,922,926,928,930,932,934,896,794,936,906,938,910,912,940,914],?_⟩
  apply pRup_cert a _ [p1755 h,p1756 h,p1815 h,p1897 h,p1371 h,p1373 h,p1375 h,p1376 h,p1379 h,p1380 h,p1387 h,p1389 h,p664 h,p685 h,p686 h,p691 h,p692 h,p693 h,p694 h,p696 h,p697 h,p698 h,p1901 h,p134 h,p201 h,p1863 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1903 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[791],?_⟩
  apply pRup_cert a _ [p650 h,p667 h,p687 h,p702 h,p714 h,p715 h,p716 h,p717 h,p1505 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1904 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1487],?_⟩
  apply pRup_cert a _ [p1361 h,p1375 h,p1401 h,p1422 h,p1437 h,p1438 h,p1439 h,p1440 h,p1441 h,p1442 h,p1443 h,p1511 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1905 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1513],?_⟩
  apply pRup_cert a _ [p1368 h,p1387 h,p1410 h,p1434 h,p1452 h,p1466 h,p1475 h,p1485 h,p1491 h,p1498 h,p1501 h,p1511 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1906 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1483],?_⟩
  apply pRup_cert a _ [p1359 h,p1373 h,p1399 h,p1413 h,p1414 h,p1415 h,p1416 h,p1417 h,p1418 h,p1420 h,p1421 h,p1511 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1907 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[935],?_⟩
  apply pRup_cert a _ [p757 h,p782 h,p803 h,p842 h,p860 h,p868 h,p1650 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1908 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[923],?_⟩
  apply pRup_cert a _ [p752 h,p777 h,p798 h,p818 h,p838 h,p847 h,p848 h,p849 h,p850 h,p1507 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1909 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[795],?_⟩
  apply pRup_cert a _ [p651 h,p668 h,p688 h,p703 h,p718 h,p719 h,p720 h,p722 h,p1506 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1910 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[914,938,798,776,796,930,896,918,936,910,906],?_⟩
  apply pRup_cert a _ [p1652 h,p1903 h,p1907 h,p1908 h,p1909 h,p1507 h,p792 h,p814 h,p854 h,p858 h,p867 h,p876 h,p1902 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1911 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[915,394,1478,798,780,424,776,796,806,1488,1496,428,1498,1516,896,930,936,812,788,918,906],?_⟩
  apply pRup_cert a _ [p788 h,p818 h,p819 h,p820 h,p822 h,p823 h,p1506 h,p1903 h,p1904 h,p1905 h,p1906 h,p1909 h,p1693 h,p685 h,p691 h,p692 h,p693 h,p696 h,p698 h,p1863 h,p1901 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1912 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[394,424,1478,798,780,776,796,806,1488,1496,428,1498,1516,896,930,936,812,788,918,906,910],?_⟩
  apply pRup_cert a _ [p1506 h,p1903 h,p1904 h,p1905 h,p1906 h,p1907 h,p1908 h,p1909 h,p1911 h,p685 h,p691 h,p692 h,p693 h,p696 h,p698 h,p1910 h,p791 h,p853 h,p857 h,p866 h,p1693 h,p1901 h,p1863 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1913 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[939,395],?_⟩
  apply pRup_cert a _ [p108 h,p118 h,p139 h,p140 h,p141 h,p144 h,p149 h,p150 h,p151 h,p768 h,p784 h,p791 h,p844 h,p849 h,p853 h,p857 h,p862 h,p866 h,p869 h,p871 h,p1519 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1914 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[395,918,906,930,798,776,796,896,936,910],?_⟩
  apply pRup_cert a _ [p108 h,p118 h,p139 h,p140 h,p141 h,p144 h,p149 h,p150 h,p151 h,p1569 h,p1652 h,p1907 h,p1908 h,p1913 h,p1910 h,p788 h,p819 h,p820 h,p822 h,p1519 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1915 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1479],?_⟩
  apply pRup_cert a _ [p1358 h,p1371 h,p1390 h,p1391 h,p1392 h,p1393 h,p1394 h,p1395 h,p1396 h,p1397 h,p1398 h,p1511 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1916 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1499],?_⟩
  apply pRup_cert a _ [p1364 h,p1380 h,p1406 h,p1427 h,p1447 h,p1460 h,p1469 h,p1477 h,p1478 h,p1480 h,p1481 h,p1511 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1917 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[812,788,798,426,780,796,776,806,394,915,1488,1496,424,1516,930,936,906],?_⟩
  apply pRup_cert a _ [p748 h,p816 h,p1506 h,p1903 h,p1909 h,p1915 h,p1916 h,p692 h,p693 h,p1911 h,p1708 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1918 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1409,942,926,928,930,908,940,932,896,912,918,1450,1422],?_⟩
  apply pRup_cert a _ [p1258 h,p1260 h,p1262 h,p1266 h,p1569 h,p1652 h,p1907 h,p1908 h,p1544 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1919 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1503,806,812,798,776,780,1408,796,804,784,1496,1504,814,912,926,928,930,908,936,932,940,906,938,910],?_⟩
  apply pRup_cert a _ [p1396 h,p1418 h,p1441 h,p1456 h,p1491 h,p1492 h,p1903 h,p1907 h,p1908 h,p1909 h,p1870 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1920 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1491,1502,926,930,1516,932,908,928,940,896,1488,1496,912],?_⟩
  apply pRup_cert a _ [p1363 h,p1377 h,p1403 h,p1424 h,p1454 h,p1455 h,p1457 h,p1511 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1921 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[806,780,930,1516,932,908,928,1488,1496,812,798,776,926,796,936,906,938,426,915],?_⟩
  apply pRup_cert a _ [p748 h,p794 h,p808 h,p815 h,p816 h,p817 h,p818 h,p823 h,p826 h,p827 h,p1796 h,p1903 h,p1904 h,p1905 h,p1906 h,p1909 h,p1915 h,p1916 h,p1914 h,p1755 h,p1577 h,p1638 h,p1753 h,p1917 h,p1918 h,p686 h,p708 h,p713 h,p1919 h,p1920 h,p1870 h,p1388 h,p1411 h,p1435 h,p1467 h,p1499 h,p1697 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1922 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[780,426,798,812,930,1516,932,908,928,1488,1496,926,796,936,906,938,776,915],?_⟩
  apply pRup_cert a _ [p1909 h,p1921 h,p694 h,p709 h,p736 h,p1505 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1923 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1410,1436,912,926,928,930,908,910,932,940,906,938,936,896,942,918],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1907 h,p1908 h,p1570 h,p1577 h,p1770 h,p1732 h,p1918 h,p1545 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1924 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[781,796,926,928,930,908,910,932,940,906,938,936,896,942,918,798,776,912,812],?_⟩
  apply pRup_cert a _ [p664 h,p666 h,p667 h,p668 h,p671 h,p673 h,p674 h,p1652 h,p1730 h,p1907 h,p1908 h,p1577 h,p1629 h,p1638 h,p1731 h,p1842 h,p1840 h,p1766 h,p1918 h,p547 h,p555 h,p592 h,p619 h,p628 h,p631 h,p634 h,p638 h,p643 h,p1628 h,p1923 h,p1572 h,p1867 h,p1271 h,p1573 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1925 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[427,940,908,912,926,930,928,932,910,906,938,936,896,942,918],?_⟩
  apply pRup_cert a _ [p134 h,p149 h,p165 h,p184 h,p189 h,p198 h,p201 h,p1652 h,p1730 h,p1907 h,p1908 h,p1577 h,p1629 h,p1638 h,p1663 h,p1628 h,p1733 h,p1923 h,p1572 h,p628 h,p1644 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1926 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1436,912,926,928,930,908,910,932,940,906,938,936,896,942,918],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1907 h,p1908 h,p1923 h,p1570 h,p1577 h,p1629 h,p1731 h,p1770 h,p1270 h,p1271 h,p1277 h,p1278 h,p1279 h,p1280 h,p1733 h,p1766 h,p1665 h,p547 h,p555 h,p592 h,p619 h,p631 h,p634 h,p638 h,p643 h,p1536 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1927 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[796,776,930,1516,932,908,928,1488,1496,926,798,936,906,938,812,915],?_⟩
  apply pRup_cert a _ [p748 h,p794 h,p808 h,p816 h,p826 h,p827 h,p1924 h,p1925 h,p1922 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1928 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[776,798,788,930,926,932,908,928,1516,1488,1496,936,906,938,812,915],?_⟩
  apply pRup_cert a _ [p1909 h,p1927 h,p669 h,p689 h,p724 h,p1505 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1929 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[977,798,788,796,806,784,812,780],?_⟩
  apply pRup_cert a _ [p880 h,p893 h,p908 h,p914 h,p915 h,p916 h,p917 h,p918 h,p919 h,p920 h,p921 h,p1903 h,p1909 h,p1537 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1930 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[798,788,812,930,926,932,908,928,1516,1488,1496,936,906,938,915],?_⟩
  apply pRup_cert a _ [p748 h,p794 h,p808 h,p815 h,p816 h,p817 h,p818 h,p823 h,p826 h,p827 h,p1903 h,p1909 h,p1928 h,p1577 h,p1629 h,p1638 h,p1926 h,p645 h,p647 h,p652 h,p657 h,p1766 h,p1918 h,p1276 h,p1285 h,p1303 h,p1323 h,p1330 h,p1334 h,p1338 h,p1339 h,p1340 h,p1342 h,p1344 h,p1662 h,p1680 h,p1746 h,p1894 h,p1929 h,p544 h,p562 h,p581 h,p596 h,p616 h,p620 h,p621 h,p624 h,p625 h,p626 h,p1819 h,p1735 h,p1548 h,p883 h,p896 h,p911 h,p925 h,p936 h,p946 h,p947 h,p948 h,p949 h,p950 h,p1537 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1931 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[129,1412,1448,1410,1454,1418,1422,1430,1432,1434,1442,1444,1408,1450],?_⟩
  apply pRup_cert a _ [p0 h,p2 h,p4 h,p7 h,p8 h,p11 h,p14 h,p1514 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1932 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[166,160,812,780,788,784,796,800,804,806,1412,1448,172,140,144,776,1410,1454,1418,1422,1430,1432,1434,1442,1444,1408,1450,136],?_⟩
  apply pRup_cert a _ [p1514 h,p1822 h,p1831 h,p1836 h,p1903 h,p1909 h,p1931 h,p30 h,p47 h,p61 h,p87 h,p88 h,p1513 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1933 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[167,776,806,812,804,780,788,800,784,796],?_⟩
  apply pRup_cert a _ [p11 h,p33 h,p50 h,p64 h,p79 h,p94 h,p100 h,p101 h,p102 h,p1903 h,p1909 h,p1513 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1934 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[146,138,1448,172,1410,1454,1418,1422,1430,1432,1434,1442,1444,1408,1450,776,812,780,168,170,1412,788,784,796,800,804,806,142],?_⟩
  apply pRup_cert a _ [p1831 h,p1836 h,p1903 h,p1909 h,p1931 h,p1933 h,p1513 h,p1821 h,p1823 h,p58 h,p92 h,p1932 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1935 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[147,1412,1448,1450,1408,1410,1454,1418,1422,1430,1432,1434,1442,1444],?_⟩
  apply pRup_cert a _ [p18 h,p36 h,p52 h,p61 h,p62 h,p64 h,p65 h,p1514 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1936 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[161,172,1410,1454,1418,1422,1430,1432,1434,1442,1444,1408,1450,776,812,780,1448,1412,788,784,796,800,804,806],?_⟩
  apply pRup_cert a _ [p31 h,p48 h,p62 h,p90 h,p91 h,p1934 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1937 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[172,776,1410,1454,1418,1422,1430,1432,1434,1442,1444,1408,1450,1448,812,780,1412,788,784,796,800,804,806,166,140,136],?_⟩
  apply pRup_cert a _ [p1935 h,p1936 h,p1932 h,p27 h,p44 h,p56 h,p57 h,p1934 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1938 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[776,796,812,780,166,140,136,930,1516,932,908,928,1488,1496,926,936,906,938,915],?_⟩
  apply pRup_cert a _ [p748 h,p794 h,p808 h,p816 h,p817 h,p818 h,p823 h,p826 h,p827 h,p1903 h,p1909 h,p1927 h,p1577 h,p1638 h,p1926 h,p690 h,p705 h,p726 h,p728 h,p729 h,p1918 h,p1276 h,p1285 h,p1303 h,p1323 h,p1330 h,p1334 h,p1339 h,p1340 h,p1342 h,p1344 h,p1831 h,p1836 h,p1931 h,p1937 h,p51 h,p1876 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1939 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[777,812,930,926,932,908,928,1516,1488,1496,936,906,938,915],?_⟩
  apply pRup_cert a _ [p649 h,p653 h,p1930 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1940 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[781,910,928,930,908,926,932,940,906,938,936,896,942,918,912],?_⟩
  apply pRup_cert a _ [p645 h,p669 h,p670 h,p677 h,p1924 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1941 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[798,812,1516,932,908,928,1488,1496,926,776,936,906,938,930,915],?_⟩
  apply pRup_cert a _ [p1927 h,p1928 h,p704 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1942 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[137,812,806,804,800,776,780,784,788,796],?_⟩
  apply pRup_cert a _ [p0 h,p16 h,p17 h,p18 h,p20 h,p21 h,p23 h,p24 h,p25 h,p1903 h,p1909 h,p1513 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1943 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[812,776,926,932,908,928,1516,1488,1496,936,906,938,915,930],?_⟩
  apply pRup_cert a _ [p748 h,p794 h,p808 h,p816 h,p817 h,p818 h,p823 h,p826 h,p827 h,p1903 h,p1909 h,p1941 h,p1577 h,p1638 h,p1926 h,p1940 h,p690 h,p705 h,p723 h,p726 h,p728 h,p729 h,p1918 h,p1276 h,p1285 h,p1303 h,p1323 h,p1330 h,p1334 h,p1339 h,p1340 h,p1342 h,p1344 h,p1933 h,p1942 h,p1831 h,p1836 h,p1931 h,p1935 h,p1938 h,p35 h,p42 h,p1821 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1944 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[776,915,926,932,908,928,1516,1488,1496,936,906,938,930],?_⟩
  apply pRup_cert a _ [p748 h,p794 h,p808 h,p815 h,p816 h,p817 h,p818 h,p823 h,p826 h,p827 h,p1909 h,p1943 h,p1577 h,p1629 h,p1731 h,p1926 h,p1940 h,p697 h,p712 h,p732 h,p738 h,p1766 h,p1662 h,p1680 h,p1624 h,p544 h,p552 h,p581 h,p596 h,p616 h,p620 h,p621 h,p622 h,p623 h,p624 h,p625 h,p626 h,p1705 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1945 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[915,908,926,932,930,928,1516,1488,1496,936,906,938],?_⟩
  apply pRup_cert a _ [p1944 h,p660 h,p1939 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1946 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1437,918,798,796,806,784,812,780,788,912,908,926,928,932,930,940],?_⟩
  apply pRup_cert a _ [p1262 h,p1276 h,p1285 h,p1303 h,p1316 h,p1323 h,p1330 h,p1334 h,p1338 h,p1339 h,p1340 h,p1342 h,p1343 h,p1344 h,p1662 h,p1730 h,p1903 h,p1907 h,p1908 h,p1909 h,p1929 h,p1629 h,p1680 h,p1746 h,p1894 h,p1766 h,p544 h,p562 h,p581 h,p596 h,p616 h,p620 h,p621 h,p624 h,p625 h,p626 h,p1819 h,p1735 h,p1548 h,p883 h,p896 h,p911 h,p925 h,p936 h,p946 h,p947 h,p948 h,p949 h,p950 h,p1537 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1947 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[651,942,686,666,670,914,672,644,908,896,926,930,932,940,678,912,918,928,1436,658,1430,1420,682,906,936,1410,1446,1442,1408,1432,1434,1438,1412,1444,1416,1454],?_⟩
  apply pRup_cert a _ [p548 h,p556 h,p557 h,p559 h,p560 h,p565 h,p566 h,p1652 h,p1907 h,p1908 h,p1595 h,p1607 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1948 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1430,1418,686,666,670,672,644,908,926,930,932,940,678,912,918,928,1436,658,682,906,936,1408,1454,680,654,1422,914,1450,938],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1730 h,p1907 h,p1908 h,p1629 h,p1731 h,p1624 h,p1669 h,p1766 h,p1545 h,p746 h,p807 h,p1544 h,p1613 h,p1626 h,p1297 h,p1311 h,p1331 h,p1335 h,p1345 h,p1351 h,p1353 h,p1947 h,p1529 h,p552 h,p622 h,p623 h,p1595 h,p1607 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1949 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1418,1408,686,670,1422,1450,666,644,680,940,908,912,926,930,928,932,658,682,654,672,678,918,906,936,1436,1454,914,938],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1730 h,p1907 h,p1908 h,p1948 h,p1629 h,p1731 h,p1289 h,p1324 h,p1325 h,p1326 h,p1327 h,p1624 h,p1766 h,p1665 h,p1529 h,p1588 h,p1668 h,p569 h,p1535 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1950 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1408,1450,686,666,670,672,644,908,926,930,932,940,678,912,918,928,1436,658,682,906,936,1454,680,654,938,1422,914],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1730 h,p1907 h,p1908 h,p1949 h,p1629 h,p1731 h,p1271 h,p1283 h,p1295 h,p1299 h,p1300 h,p1301 h,p1302 h,p1304 h,p1305 h,p1306 h,p1307 h,p1624 h,p1766 h,p1545 h,p746 h,p807 h,p1947 h,p1529 h,p552 h,p622 h,p623 h,p1595 h,p1607 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1951 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1450,1422,928,930,908,940,932,912,918,926,936,914,938,906,686,666,670,672,644,678,1436,658,682,1454,680,654],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1907 h,p1908 h,p1950 h,p1258 h,p1260 h,p1266 h,p1872 h,p746 h,p807 h,p1544 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1952 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1451,1454,686,666,670,672,644,908,926,930,932,940,678,912,918,928,1436,658,682,906,936,914,680,654,938],?_⟩
  apply pRup_cert a _ [p1267 h,p1281 h,p1287 h,p1298 h,p1312 h,p1328 h,p1332 h,p1336 h,p1346 h,p1349 h,p1352 h,p1354 h,p1569 h,p1652 h,p1730 h,p1907 h,p1908 h,p1545 h,p1629 h,p1731 h,p746 h,p807 h,p1624 h,p1766 h,p1947 h,p1529 h,p552 h,p622 h,p623 h,p1595 h,p1607 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1953 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1454,654,686,666,670,672,644,908,926,930,932,940,678,912,918,928,1436,658,682,906,936,680,914,938],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1730 h,p1907 h,p1908 h,p1952 h,p1629 h,p1731 h,p1951 h,p1624 h,p1766 h,p1261 h,p1272 h,p1284 h,p1296 h,p1310 h,p1313 h,p1314 h,p1315 h,p1317 h,p1318 h,p1319 h,p1320 h,p1577 h,p746 h,p807 h,p1947 h,p1529 h,p552 h,p622 h,p623 h,p1595 h,p1607 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1954 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[654,678,666,670,644,680,940,908,912,926,930,928,932,658,682,1436,672,686,918,906,936,914,938],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1730 h,p1907 h,p1908 h,p1953 h,p1629 h,p1731 h,p1294 h,p1309 h,p1321 h,p1347 h,p1350 h,p1355 h,p1356 h,p1357 h,p1624 h,p1766 h,p1665 h,p1529 h,p1588 h,p1668 h,p569 h,p1535 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1955 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[679,686,940,662,908,912,926,930,928,932],?_⟩
  apply pRup_cert a _ [p567 h,p586 h,p600 h,p624 h,p639 h,p640 h,p1569 h,p1652 h,p1730 h,p1907 h,p1908 h,p1529 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1956 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[911,428,908,918,928,930,932,1436,926,906,936,940,912],?_⟩
  apply pRup_cert a _ [p746 h,p763 h,p794 h,p797 h,p798 h,p803 h,p805 h,p807 h,p1755 h,p1756 h,p1757 h,p124 h,p165 h,p184 h,p1520 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1957 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[910,668,914,906,908,938,912,918,926,930,928,932,936,940,686],?_⟩
  apply pRup_cert a _ [p1569 h,p1730 h,p1907 h,p1908 h,p1629 h,p1886 h,p1653 h,p761 h,p1531 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1958 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[673,668,686,662,940,908,912,926,930,928,932],?_⟩
  apply pRup_cert a _ [p564 h,p583 h,p598 h,p632 h,p633 h,p1569 h,p1652 h,p1730 h,p1907 h,p1908 h,p1529 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1959 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[680,682,668,686,940,650,908,912,918,926,930,928,932,914,942,429,896],?_⟩
  apply pRup_cert a _ [p125 h,p135 h,p150 h,p166 h,p170 h,p179 h,p185 h,p190 h,p197 h,p199 h,p201 h,p1569 h,p1652 h,p1730 h,p1907 h,p1908 h,p1606 h,p1623 h,p1629 h,p1731 h,p1579 h,p1582 h,p1583 h,p1646 h,p1647 h,p1653 h,p1673 h,p1747 h,p1605 h,p582 h,p597 h,p1529 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1960 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[681,666,686,914,942,676,429,672,644,908,896,926,930,932,940,912,918,928],?_⟩
  apply pRup_cert a _ [p553 h,p574 h,p590 h,p606 h,p612 h,p629 h,p639 h,p1652 h,p1907 h,p1908 h,p1607 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1961 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[668,650,686,908,926,930,932,940,912,918,928,914,1436,906,936,938],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1907 h,p1908 h,p1957 h,p1629 h,p1731 h,p1755 h,p1756 h,p746 h,p807 h,p1956 h,p1624 h,p1646 h,p1653 h,p1668 h,p1747 h,p1884 h,p1958 h,p125 h,p135 h,p166 h,p170 h,p179 h,p185 h,p190 h,p197 h,p201 h,p1960 h,p1606 h,p1623 h,p1768 h,p1959 h,p1605 h,p630 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1962 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[669,686,908,912,926,930,928,932,1436,940,918,906,936,914,938],?_⟩
  apply pRup_cert a _ [p544 h,p581 h,p596 h,p616 h,p620 h,p621 h,p624 h,p625 h,p626 h,p1954 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1963 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[686,918,908,926,930,932,940,912,914,928,1436,906,936,938],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1907 h,p1908 h,p1962 h,p1629 h,p1731 h,p1957 h,p1961 h,p1624 h,p1646 h,p1653 h,p1668 h,p1884 h,p1955 h,p1958 h,p746 h,p807 h,p1956 h,p548 h,p563 h,p1607 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1964 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[533,942,426,410,394,416,422,424,412,386,404,406,546,518,896,908,914,926,930,932,940],?_⟩
  apply pRup_cert a _ [p320 h,p343 h,p363 h,p378 h,p391 h,p392 h,p395 h,p398 h,p1569 h,p1652 h,p1549 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1965 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[549,942,896,552,554,532,908,912,918,926,928,930,932],?_⟩
  apply pRup_cert a _ [p336 h,p374 h,p388 h,p410 h,p1569 h,p1652 h,p1907 h,p1908 h,p1526 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1966 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[523,416,424,410,394,426,390],?_⟩
  apply pRup_cert a _ [p361 h,p367 h,p368 h,p369 h,p371 h,p373 h,p374 h,p1611 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1967 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[527,524,426,410,942,416,422,424,412,386,404,406,546,518,548,520,394,896,908,914,926,930,932,940],?_⟩
  apply pRup_cert a _ [p319 h,p342 h,p384 h,p386 h,p390 h,p1569 h,p1652 h,p1549 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1968 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[524,520,426,410,942,416,422,424,412,386,404,406,518,394,896,908,914,926,930,932,940,522,552,554,912,918,928,540],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1907 h,p1908 h,p1604 h,p1964 h,p1965 h,p1967 h,p1526 h,p316 h,p326 h,p333 h,p334 h,p339 h,p1549 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1969 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[525,540,896,552,554,532,942,908,912,918,926,928,930,932,522],?_⟩
  apply pRup_cert a _ [p330 h,p377 h,p1569 h,p1652 h,p1907 h,p1908 h,p1526 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1970 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[540,942,896,552,554,522,908,912,918,926,928,930,932,426,410,416,422,424,412,386,404,406,518,394,914,940],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1907 h,p1908 h,p1604 h,p1964 h,p1969 h,p1968 h,p328 h,p362 h,p1526 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1971 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[942,896,426,410,416,422,424,412,386,404,406,518,394,908,914,926,930,932,940,552,554,522,912,918,928],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1907 h,p1908 h,p1970 h,p1604 h,p321 h,p344 h,p364 h,p379 h,p402 h,p407 h,p410 h,p413 h,p1549 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1972 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[896,426,1516,777,1496,938,908,930,932,928,912,926,918,936,906,940,1488,410,416,422,412,386,404,406,518,552,554,522],?_⟩
  apply pRup_cert a _ [p644 h,p645 h,p647 h,p648 h,p649 h,p650 h,p651 h,p652 h,p653 h,p654 h,p655 h,p656 h,p657 h,p658 h,p659 h,p660 h,p661 h,p1907 h,p1908 h,p1915 h,p1945 h,p1894 h,p1929 h,p1946 h,p1755 h,p1756 h,p1753 h,p1963 h,p1971 h,p807 h,p1815 h,p1372 h,p1374 h,p1378 h,p1381 h,p1382 h,p1386 h,p1893 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1973 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[897,668,914,906,908,938,912,918,926,930,928,932,936,940],?_⟩
  apply pRup_cert a _ [p743 h,p746 h,p749 h,p752 h,p757 h,p761 h,p1957 h,p1531 h,p615 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1974 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[429,918,777,1496,938,908,930,932,928,912,926,1516,936,906,940,1488],?_⟩
  apply pRup_cert a _ [p125 h,p135 h,p150 h,p166 h,p170 h,p179 h,p185 h,p190 h,p197 h,p199 h,p201 h,p645 h,p647 h,p649 h,p652 h,p653 h,p657 h,p660 h,p1945 h,p1606 h,p1623 h,p1716 h,p1966 h,p1946 h,p1972 h,p1963 h,p1973 h,p628 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1975 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[918,940,1516,777,1496,938,908,930,932,928,912,926,936,906,1488],?_⟩
  apply pRup_cert a _ [p644 h,p645 h,p647 h,p648 h,p649 h,p650 h,p651 h,p652 h,p653 h,p654 h,p655 h,p656 h,p657 h,p658 h,p659 h,p660 h,p661 h,p1907 h,p1908 h,p1915 h,p1945 h,p1974 h,p1894 h,p1929 h,p1946 h,p1956 h,p1963 h,p628 h,p1973 h,p1753 h,p1815 h,p1372 h,p1374 h,p1378 h,p1381 h,p1382 h,p1386 h,p1893 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1976 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[919],?_⟩
  apply pRup_cert a _ [p750 h,p775 h,p796 h,p816 h,p833 h,p834 h,p835 h,p836 h,p837 h,p1507 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1977 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[805,798,428,776,394,1488,1496,424,780,1516,896,930,936,788,812,906,910],?_⟩
  apply pRup_cert a _ [p693 h,p724 h,p736 h,p1506 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1978 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[798,780,776,424,394,427,390,1488,1496,428,1516,788,812,896,930,936,906,910],?_⟩
  apply pRup_cert a _ [p1909 h,p1915 h,p1916 h,p1976 h,p1977 h,p1505 h,p689 h,p694 h,p1912 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1979 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[780,788,1488,1502,776,128,1500,1496,1484,1480,1504,1508,1516,687,812,424,394,427,390,428,896,930,936,906,910],?_⟩
  apply pRup_cert a _ [p547 h,p609 h,p615 h,p619 h,p628 h,p1903 h,p1909 h,p1915 h,p1978 h,p662 h,p690 h,p700 h,p723 h,p726 h,p727 h,p728 h,p729 h,p730 h,p731 h,p733 h,p1942 h,p1882 h,p1885 h,p38 h,p46 h,p54 h,p66 h,p76 h,p78 h,p82 h,p1846 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1980 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[781,776,1484,1488,1494,1496,1504,1516,928,930,926,932,896],?_⟩
  apply pRup_cert a _ [p664 h,p667 h,p668 h,p1906 h,p1907 h,p1908 h,p1915 h,p1916 h,p1976 h,p1856 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1981 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[789,427,428,424,394,1496,1516,390,1488],?_⟩
  apply pRup_cert a _ [p114 h,p165 h,p173 h,p178 h,p192 h,p649 h,p666 h,p699 h,p702 h,p704 h,p705 h,p706 h,p708 h,p709 h,p711 h,p713 h,p1796 h,p1904 h,p1905 h,p1906 h,p1915 h,p1916 h,p1555 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1982 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[687,428,1496,1488,1516,1502,1500,1484,1480,1504,1508,896,930,936,906,910,1494,928,926,932,942,908,940,912,1510],?_⟩
  apply pRup_cert a _ [p547 h,p609 h,p615 h,p619 h,p628 h,p1662 h,p1796 h,p1903 h,p1904 h,p1905 h,p1906 h,p1907 h,p1908 h,p1915 h,p1916 h,p1976 h,p1843 h,p1755 h,p1756 h,p1895 h,p1757 h,p1693 h,p1980 h,p114 h,p165 h,p173 h,p178 h,p192 h,p1981 h,p1979 h,p701 h,p725 h,p732 h,p734 h,p738 h,p739 h,p741 h,p742 h,p1555 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1983 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[813,427,428,424,394,1516,390,1488,1496],?_⟩
  apply pRup_cert a _ [p114 h,p165 h,p173 h,p178 h,p192 h,p660 h,p677 h,p701 h,p717 h,p725 h,p732 h,p734 h,p738 h,p739 h,p741 h,p742 h,p1796 h,p1904 h,p1905 h,p1906 h,p1915 h,p1916 h,p1555 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1984 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[427,776,1480,1484,1496,1500,1502,1504,1508,1516,1488,780,428,896,930,936,906,910,686,940,908,912,926,928,932],?_⟩
  apply pRup_cert a _ [p134 h,p149 h,p165 h,p184 h,p189 h,p198 h,p1652 h,p1730 h,p1903 h,p1907 h,p1908 h,p1909 h,p1915 h,p1976 h,p1981 h,p1983 h,p1629 h,p1978 h,p1645 h,p1766 h,p662 h,p690 h,p700 h,p723 h,p726 h,p727 h,p728 h,p729 h,p730 h,p731 h,p733 h,p1646 h,p1884 h,p1942 h,p1882 h,p1843 h,p1885 h,p38 h,p46 h,p54 h,p66 h,p76 h,p78 h,p82 h,p1846 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1985 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[799,128,1502,1516,1488,152,1508,1500,1496,1484,1480,1504],?_⟩
  apply pRup_cert a _ [p653 h,p662 h,p670 h,p690 h,p700 h,p705 h,p715 h,p719 h,p723 h,p726 h,p727 h,p728 h,p729 h,p730 h,p731 h,p732 h,p733 h,p1915 h,p1885 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1986 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[788,1437,776,780,686,930,926,932,908,928,940,912,798,428,1488,1496,1516,896,936,812,906,910],?_⟩
  apply pRup_cert a _ [p1316 h,p1730 h,p1907 h,p1908 h,p1909 h,p1915 h,p1916 h,p1976 h,p1755 h,p1756 h,p1629 h,p1680 h,p1977 h,p1955 h,p544 h,p552 h,p581 h,p596 h,p616 h,p620 h,p621 h,p622 h,p623 h,p625 h,p626 h,p1505 h,p1887 h,p689 h,p1912 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1987 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[776,686,926,932,908,928,940,912,930,428,1488,1496,1516,896,936,906,910,1502,1508,1500,1484,1480,1504,942,1494],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1907 h,p1908 h,p1909 h,p1976 h,p1980 h,p1755 h,p1756 h,p1629 h,p1984 h,p1693 h,p1955 h,p1593 h,p1757 h,p1658 h,p1262 h,p1276 h,p1285 h,p1303 h,p1323 h,p1330 h,p1334 h,p1339 h,p1340 h,p1342 h,p1343 h,p1344 h,p1680 h,p1836 h,p1931 h,p544 h,p552 h,p581 h,p596 h,p616 h,p620 h,p621 h,p622 h,p623 h,p625 h,p626 h,p1713 h,p1727 h,p1985 h,p1711 h,p1818 h,p1986 h,p686 h,p1817 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1988 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[428,1516,908,926,928,930,932,906,936,896,940,912,942,1484,1488,1504,1496,1480,1510,1494,910,1502,1508,1500],?_⟩
  apply pRup_cert a _ [p1730 h,p1903 h,p1907 h,p1908 h,p1909 h,p1915 h,p1976 h,p1982 h,p1755 h,p1756 h,p1629 h,p1987 h,p644 h,p645 h,p647 h,p648 h,p649 h,p652 h,p653 h,p654 h,p655 h,p656 h,p657 h,p658 h,p659 h,p660 h,p661 h,p1946 h,p1888 h,p1757 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1989 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[777,788,798,812,780,1437,912,908,926,928,932,930,940],?_⟩
  apply pRup_cert a _ [p647 h,p652 h,p657 h,p1976 h,p1946 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1990 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[784,788,926,1437,932,930,908,798,928,428,940,912,780,812],?_⟩
  apply pRup_cert a _ [p1909 h,p1989 h,p1505 h,p724 h,p736 h,p1506 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1991 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[788,798,926,928,930,932,430,896,416,812,426,908,780,1437,428,940,912],?_⟩
  apply pRup_cert a _ [p1316 h,p1662 h,p1730 h,p1903 h,p1907 h,p1908 h,p1909 h,p1976 h,p1989 h,p1990 h,p1629 h,p1680 h,p1726 h,p1839 h,p689 h,p692 h,p693 h,p694 h,p1766 h,p1955 h,p544 h,p552 h,p581 h,p596 h,p616 h,p620 h,p622 h,p623 h,p625 h,p626 h,p1713 h,p1712 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1992 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[798,780,1437,930,926,932,908,928,940,912,430,896,416,812,426,428],?_⟩
  apply pRup_cert a _ [p1262 h,p1290 h,p1303 h,p1316 h,p1330 h,p1339 h,p1342 h,p1343 h,p1344 h,p1903 h,p1909 h,p1991 h,p649 h,p686 h,p704 h,p706 h,p708 h,p709 h,p1539 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1993 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1509,1502,926,930,1516,932,908,928,940,1480,1510,1488,1484,896,1496,912],?_⟩
  apply pRup_cert a _ [p1367 h,p1385 h,p1464 h,p1484 h,p1511 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1994 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[173,780,812,788,806,804,784,776,796,800],?_⟩
  apply pRup_cert a _ [p14 h,p34 h,p51 h,p65 h,p82 h,p95 h,p103 h,p104 h,p105 h,p1903 h,p1909 h,p1513 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1995 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[780,812,1437,930,926,932,908,928,940,912,430,896,416,426,428],?_⟩
  apply pRup_cert a _ [p1262 h,p1276 h,p1285 h,p1303 h,p1316 h,p1323 h,p1330 h,p1334 h,p1339 h,p1340 h,p1342 h,p1343 h,p1344 h,p1903 h,p1909 h,p1992 h,p1831 h,p1836 h,p1931 h,p1935 h,p653 h,p690 h,p705 h,p723 h,p726 h,p728 h,p729 h,p1933 h,p1942 h,p1994 h,p1937 h,p35 h,p42 h,p1821 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1996 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[812,1437,912,908,926,928,932,930,940,430,896,416,426,428],?_⟩
  apply pRup_cert a _ [p1316 h,p1903 h,p1907 h,p1908 h,p1909 h,p1976 h,p1995 h,p645 h,p664 h,p666 h,p669 h,p670 h,p671 h,p673 h,p674 h,p1840 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1997 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[426,428,912,908,926,928,932,930,940,896,936,906,942],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1907 h,p1908 h,p1909 h,p1976 h,p1593 h,p1755 h,p1756 h,p1629 h,p1757 h,p1608 h,p1316 h,p1680 h,p1713 h,p1727 h,p1711 h,p1996 h,p732 h,p1818 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1998 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[592,584,928,942,908,926,932,896,930,1356,1366,1352,912,1344,1374,940,1348,1388,1368,914],?_⟩
  apply pRup_cert a _ [p1812 h,p1907 h,p1908 h,p1976 h,p1802 h,p1811 h,p426 h,p437 h,p441 h,p445 h,p451 h,p1801 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p1999 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[593,1368,896,908,912,914,926,928,932,940,1348,1352,1356,1366,1344,1374,1388],?_⟩
  apply pRup_cert a _ [p442 h,p477 h,p500 h,p502 h,p1976 h,p1809 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2000 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1391,940,908,912,914,926,928,932,896,942,930],?_⟩
  apply pRup_cert a _ [p1157 h,p1174 h,p1193 h,p1214 h,p1231 h,p1235 h,p1247 h,p1257 h,p1808 h,p1810 h,p1976 h,p1999 h,p1998 h,p439 h,p1799 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2001 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1497,940,896,926,928,930,908,932,912],?_⟩
  apply pRup_cert a _ [p1379 h,p1394 h,p1405 h,p1426 h,p1446 h,p1459 h,p1469 h,p1470 h,p1471 h,p1472 h,p1473 h,p1474 h,p1476 h,p1569 h,p1730 h,p1907 h,p1908 h,p1976 h,p1547 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2002 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1510,1502,930,1516,932,908,928,940,1480,926,1488,1484,896,912,1476],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1730 h,p1796 h,p1907 h,p1908 h,p1915 h,p1916 h,p2001 h,p1753 h,p1993 h,p1546 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2003 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[939,426,908,926,928,932,930,940,896,428,912,942],?_⟩
  apply pRup_cert a _ [p784 h,p871 h,p1997 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2004 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[425,936,942,938,928,930,926,910,932,896,914,428,426],?_⟩
  apply pRup_cert a _ [p113 h,p123 h,p128 h,p138 h,p158 h,p164 h,p169 h,p172 h,p177 h,p183 h,p187 h,p188 h,p194 h,p196 h,p200 h,p1569 h,p1652 h,p1907 h,p1908 h,p1976 h,p1700 h,p1726 h,p1839 h,p1521 h,p984 h,p1010 h,p1026 h,p1046 h,p1542 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2005 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[409,426,896,428,908,926,928,930,932],?_⟩
  apply pRup_cert a _ [p119 h,p142 h,p153 h,p161 h,p171 h,p172 h,p175 h,p1569 h,p1652 h,p1907 h,p1908 h,p1976 h,p1518 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2006 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[424,416,428,394,912,908,926,928,932,930,940,430,896,426,942],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1907 h,p1908 h,p1909 h,p1976 h,p2005 h,p1608 h,p1629 h,p1658 h,p1672 h,p1680 h,p1996 h,p732 h,p1818 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2007 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1495,1476,1516,932,908,928,940,926,1488,1484,896,912,930],?_⟩
  apply pRup_cert a _ [p1404 h,p1461 h,p1465 h,p2002 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2008 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[416,430,912,1484,1488,908,1476,930,940,1516,428,426,896,942,928,926,910,932,914,394],?_⟩
  apply pRup_cert a _ [p1730 h,p1796 h,p1906 h,p1907 h,p1908 h,p1915 h,p1916 h,p1976 h,p2003 h,p2005 h,p2006 h,p2007 h,p1726 h,p1839 h,p113 h,p123 h,p128 h,p138 h,p158 h,p164 h,p169 h,p177 h,p183 h,p187 h,p194 h,p196 h,p2004 h,p1521 h,p1700 h,p783 h,p1010 h,p1026 h,p1698 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2009 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[417,394,914,938,428,908,912,940,926,930,928,932,942,896],?_⟩
  apply pRup_cert a _ [p121 h,p156 h,p163 h,p181 h,p188 h,p189 h,p191 h,p1569 h,p1652 h,p1907 h,p1908 h,p1976 h,p1518 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2010 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[394,426,914,428,908,912,940,926,930,928,932,896,1484,1488,1476,1516,942,910],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1907 h,p1908 h,p1976 h,p2003 h,p2009 h,p2008 h,p126 h,p167 h,p186 h,p200 h,p1520 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2011 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[426,428,942,928,930,926,910,932,896,908,1484,1488,912,940,1476,1516,914],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1730 h,p1796 h,p1906 h,p1907 h,p1908 h,p1915 h,p1916 h,p1976 h,p2003 h,p2005 h,p2007 h,p2010 h,p1726 h,p1839 h,p108 h,p118 h,p127 h,p137 h,p139 h,p140 h,p141 h,p143 h,p144 h,p145 h,p146 h,p147 h,p148 h,p151 h,p1521 h,p1700 h,p984 h,p1010 h,p1026 h,p1046 h,p1698 h,p1542 h,p783 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2012 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[428,1476,930,926,932,940,908,928,1488,1516,912,896,910,942,914,1484],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1905 h,p1907 h,p1908 h,p1915 h,p1916 h,p1976 h,p2001 h,p2011 h,p114 h,p124 h,p129 h,p149 h,p165 h,p173 h,p178 h,p184 h,p189 h,p195 h,p198 h,p1520 h,p784 h,p871 h,p1759 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2013 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[429,940,942,908,914,926,930,932,896,912,928],?_⟩
  apply pRup_cert a _ [p125 h,p135 h,p150 h,p166 h,p170 h,p179 h,p185 h,p190 h,p197 h,p199 h,p201 h,p1976 h,p1606 h,p1623 h,p1716 h,p1966 h,p1971 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2014 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[424,426,428,416,912,908,926,928,932,930,940,394,896,942],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1907 h,p1908 h,p1976 h,p2006 h,p1608 h,p1629 h,p167 h,p186 h,p1672 h,p1663 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2015 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[813,1484,1232,1238,1488,1260,1248,1236,1240,1216,1222,1242,1494,1496,1504,1516],?_⟩
  apply pRup_cert a _ [p660 h,p684 h,p701 h,p725 h,p732 h,p735 h,p738 h,p739 h,p740 h,p741 h,p742 h,p1906 h,p1915 h,p1916 h,p1552 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2016 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[809],?_⟩
  apply pRup_cert a _ [p658 h,p675 h,p695 h,p710 h,p721 h,p730 h,p737 h,p740 h,p1505 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2017 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[789,1494,1238,1232,776,804,798,1488,1260,1248,1236,1240,1216,1484,1242,1222,1496,1504,1516],?_⟩
  apply pRup_cert a _ [p680 h,p699 h,p704 h,p707 h,p709 h,p710 h,p711 h,p713 h,p1906 h,p1915 h,p1916 h,p1552 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2018 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1494,1484,1232,776,804,798,1488,1260,1248,1236,1240,1216,1238,1242,1496,1504,1516,812,928,930,926,932,896],?_⟩
  apply pRup_cert a _ [p1683 h,p1906 h,p1907 h,p1908 h,p1909 h,p1915 h,p1916 h,p1976 h,p1980 h,p2016 h,p1702 h,p2017 h,p1505 h,p685 h,p689 h,p692 h,p694 h,p696 h,p698 h,p1552 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2019 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1291],?_⟩
  apply pRup_cert a _ [p1064 h,p1070 h,p1075 h,p1092 h,p1097 h,p1098 h,p1099 h,p1100 h,p1101 h,p1102 h,p1103 h,p1104 h,p1105 h,p1106 h,p1107 h,p1509 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2020 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[415,942,416,426,908,926,928,932,930,912,940,896,428],?_⟩
  apply pRup_cert a _ [p145 h,p187 h,p2014 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2021 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[425,1256,428,426,416,412,408,414,1250,404,1222],?_⟩
  apply pRup_cert a _ [p113 h,p123 h,p128 h,p138 h,p158 h,p169 h,p177 h,p194 h,p196 h,p200 h,p1521 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2022 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1256,412,426,416,428,404,1222,908,926,928,932,930,912,940,896,942],?_⟩
  apply pRup_cert a _ [p1907 h,p1908 h,p1976 h,p2005 h,p2020 h,p1839 h,p2021 h,p2014 h,p108 h,p118 h,p127 h,p137 h,p139 h,p141 h,p143 h,p147 h,p148 h,p151 h,p1521 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2023 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1383,1390,1476,926,930,932,1494,1480,1260,1500,1262,928,1232,1234,1496,1474,1502,1510,1514],?_⟩
  apply pRup_cert a _ [p1200 h,p1211 h,p1256 h,p1796 h,p1904 h,p1905 h,p1907 h,p1908 h,p1916 h,p1976 h,p1762 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2024 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[405,428,416,426,908,926,928,932,930,912,940,896,942],?_⟩
  apply pRup_cert a _ [p140 h,p164 h,p2014 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2025 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1313],?_⟩
  apply pRup_cert a _ [p1066 h,p1072 h,p1077 h,p1094 h,p1109 h,p1112 h,p1116 h,p1119 h,p1123 h,p1126 h,p1134 h,p1137 h,p1138 h,p1139 h,p1140 h,p1509 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2026 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1484,1494,776,804,798,1488,1260,1248,1236,1240,1216,1238,1242,1496,1504,1516,1232,928,930,926,932,896],?_⟩
  apply pRup_cert a _ [p1907 h,p1908 h,p1976 h,p2018 h,p1702 h,p2015 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2027 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1495,940,932,908,928,1516,926,1488,896,912,930],?_⟩
  apply pRup_cert a _ [p1378 h,p1425 h,p2007 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2028 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[907,1476,926,932,940,908,928,428,1488,912,896,1484,942,930,1516],?_⟩
  apply pRup_cert a _ [p771 h,p773 h,p2012 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2029 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1476,1484,926,932,940,908,928,428,1488,912,896,930,942,1516,426],?_⟩
  apply pRup_cert a _ [p2028 h,p1997 h,p804 h,p824 h,p2011 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2030 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[798,1236,1494,1484,1488,1260,1248,776,1240,1216,1238,1242,1496,1504,1516,1232,928,930,926,932,896],?_⟩
  apply pRup_cert a _ [p1980 h,p2026 h,p693 h,p708 h,p724 h,p736 h,p738 h,p1506 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2031 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[666,668,172,136,166,662,664,644,799,1508,1516,1502,1488,1500,1496,1484,1480,1504],?_⟩
  apply pRup_cert a _ [p662 h,p700 h,p715 h,p719 h,p727 h,p729 h,p730 h,p731 h,p733 h,p1843 h,p1915 h,p1985 h,p1882 h,p38 h,p46 h,p54 h,p66 h,p76 h,p78 h,p1846 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2032 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[668,172,908,912,926,930,928,932,940,136,166,799,1508,1516,1502,1488,1500,1496,1484,1480,1504],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1907 h,p1908 h,p1976 h,p1629 h,p1766 h,p1884 h,p2031 h,p619 h,p1646 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2033 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1257,1232,1248,1260,908,912,926,930,928,932,940,1508,1516,1502,1488,1500,1496,1484,1480,776,896],?_⟩
  apply pRup_cert a _ [p975 h,p992 h,p1026 h,p1029 h,p1036 h,p1040 h,p1046 h,p1730 h,p1907 h,p1908 h,p1915 h,p1976 h,p2027 h,p1753 h,p1629 h,p1980 h,p2015 h,p2030 h,p1766 h,p690 h,p705 h,p723 h,p726 h,p728 h,p729 h,p1933 h,p1942 h,p1994 h,p2032 h,p544 h,p552 h,p581 h,p596 h,p616 h,p620 h,p622 h,p623 h,p624 h,p625 h,p626 h,p628 h,p1534 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2034 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[394,1256,426,428,908,926,928,932,930,912,940,896,942,914],?_⟩
  apply pRup_cert a _ [p1907 h,p1908 h,p1976 h,p2003 h,p2005 h,p1726 h,p1839 h,p2009 h,p2014 h,p2020 h,p2024 h,p183 h,p2021 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2035 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1256,914,428,908,926,928,932,930,912,940,896,942,426],?_⟩
  apply pRup_cert a _ [p1907 h,p1908 h,p1976 h,p2034 h,p1726 h,p140 h,p144 h,p146 h,p2022 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2036 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1257,1508,912,926,930,928,932,940,908,1516,1502,1488,1500,1496,1484,1480,776,896],?_⟩
  apply pRup_cert a _ [p1010 h,p1049 h,p1059 h,p2033 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2037 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[915,938,932,908,928,776,1488,1496,1516,926,930],?_⟩
  apply pRup_cert a _ [p773 h,p824 h,p1944 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2038 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1484,940,926,930,928,932,912,908,1516,1488,1496,776,896,428,942,426],?_⟩
  apply pRup_cert a _ [p2003 h,p2029 h,p2037 h,p1372 h,p1381 h,p1382 h,p1385 h,p2035 h,p2036 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2039 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[936,914,928,930,926,942,932,896,912,908,940,428,426],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1907 h,p1908 h,p1976 h,p1997 h,p2003 h,p2035 h,p771 h,p984 h,p1010 h,p1026 h,p1046 h,p1059 h,p1542 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2040 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1287],?_⟩
  apply pRup_cert a _ [p1063 h,p1069 h,p1074 h,p1080 h,p1081 h,p1082 h,p1083 h,p1084 h,p1085 h,p1086 h,p1087 h,p1088 h,p1089 h,p1090 h,p1091 h,p1509 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2041 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1309],?_⟩
  apply pRup_cert a _ [p1065 h,p1071 h,p1076 h,p1093 h,p1108 h,p1111 h,p1115 h,p1118 h,p1122 h,p1125 h,p1129 h,p1130 h,p1131 h,p1132 h,p1133 h,p1509 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2042 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1315],?_⟩
  apply pRup_cert a _ [p1067 h,p1073 h,p1078 h,p1095 h,p1110 h,p1113 h,p1117 h,p1120 h,p1124 h,p1127 h,p1135 h,p1141 h,p1142 h,p1143 h,p1144 h,p1509 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2043 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1388,1390,1257,1250,1322,1222,1382,1354,1494,1480,1500,1476,1496,1474,1502,1510,1514],?_⟩
  apply pRup_cert a _ [p1005 h,p1010 h,p1020 h,p1046 h,p1049 h,p1056 h,p1058 h,p1059 h,p1060 h,p1621 h,p1682 h,p1760 h,p1796 h,p1904 h,p1905 h,p1916 h,p2019 h,p2025 h,p2040 h,p2041 h,p2042 h,p1564 h,p1150 h,p1160 h,p1167 h,p1186 h,p1203 h,p1204 h,p1205 h,p1206 h,p1208 h,p1212 h,p1560 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2044 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[914,1480,912,928,908,926,932,896,930,1257,1322,1494,942,1500,1476,1474,1502,1510,1514,940],?_⟩
  apply pRup_cert a _ [p992 h,p1010 h,p1020 h,p1052 h,p1059 h,p1060 h,p1569 h,p1621 h,p1682 h,p1760 h,p1907 h,p1908 h,p1976 h,p2000 h,p2001 h,p1775 h,p2023 h,p2043 h,p1156 h,p1173 h,p1192 h,p1213 h,p1230 h,p1237 h,p1246 h,p1251 h,p1543 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2045 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[915,938,932,930,928,908,1488,1496,1516,926],?_⟩
  apply pRup_cert a _ [p773 h,p824 h,p1945 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2046 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[985,994,664,976,670,666,644,998,992,668,972,996,662,1004],?_⟩
  apply pRup_cert a _ [p895 h,p910 h,p924 h,p928 h,p941 h,p942 h,p944 h,p1533 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2047 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[994,996,664,670,666,644,668,662,1516,1488,784,798,1504,812,780,796,806,788,800,804,810,786,814,778,1480,1510,1496,1494,802,1484],?_⟩
  apply pRup_cert a _ [p1796 h,p1903 h,p1909 h,p1915 h,p1929 h,p2016 h,p1746 h,p1894 h,p1889 h,p1735 h,p2046 h,p1740 h,p877 h,p879 h,p881 h,p882 h,p888 h,p889 h,p891 h,p1533 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2048 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[995,1510,1516,798,1488,796,804,786,810,802,1484,992,1494,976,972,778,814,998,1004,1496,1504,1480],?_⟩
  apply pRup_cert a _ [p885 h,p930 h,p935 h,p938 h,p1683 h,p1909 h,p1915 h,p2016 h,p1562 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2049 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[960,984,1488,784,798,1504,812,780,796,806,788,800,804,810,786,814,778,1480,1510,1496,1494,1516,802,1484],?_⟩
  apply pRup_cert a _ [p1683 h,p1796 h,p1903 h,p1909 h,p1915 h,p1929 h,p2016 h,p1746 h,p1894 h,p1889 h,p1735 h,p2048 h,p1561 h,p1740 h,p931 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2050 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[668,996,940,908,912,926,930,928,932,686,1516,1488,784,798,1504,812,780,796,806,788,800,804,810,786,814,778,1480,1510,1496,1494,802,1484],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1730 h,p1903 h,p1907 h,p1908 h,p1909 h,p1915 h,p1929 h,p1976 h,p2016 h,p1746 h,p1894 h,p1629 h,p1889 h,p1646 h,p1653 h,p1884 h,p1735 h,p2048 h,p2047 h,p563 h,p582 h,p597 h,p629 h,p630 h,p1529 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2051 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[669,1236,1260,1232,1244,1248,1222],?_⟩
  apply pRup_cert a _ [p544 h,p552 h,p581 h,p596 h,p604 h,p610 h,p616 h,p620 h,p622 h,p623 h,p624 h,p625 h,p626 h,p628 h,p1534 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2052 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[915,1516,932,930,928,908,1488,1496,926],?_⟩
  apply pRup_cert a _ [p825 h,p2045 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2053 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[942,1485,912,896,928,932,940,914,908,926,930,1322,1494],?_⟩
  apply pRup_cert a _ [p1360 h,p1374 h,p1391 h,p1400 h,p1413 h,p1422 h,p1423 h,p1426 h,p1427 h,p1428 h,p1429 h,p1430 h,p1432 h,p1433 h,p1434 h,p1435 h,p1436 h,p1569 h,p1652 h,p1730 h,p1907 h,p1908 h,p1976 h,p2013 h,p2044 h,p2035 h,p114 h,p124 h,p129 h,p134 h,p149 h,p165 h,p173 h,p178 h,p184 h,p189 h,p195 h,p198 h,p1520 h,p1651 h,p784 h,p871 h,p1551 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2054 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1485,914,930,1494,896,912,926,928,908,932,940,1322],?_⟩
  apply pRup_cert a _ [p1374 h,p1427 h,p1907 h,p1908 h,p1976 h,p2053 h,p786 h,p807 h,p873 h,p875 h,p1813 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2055 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[943,1476,930,914,1494,896,912,926,928,908,932,940],?_⟩
  apply pRup_cert a _ [p786 h,p807 h,p837 h,p850 h,p870 h,p873 h,p875 h,p1814 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2056 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1476,1484,908,928,930,932,926,940,1488,912,896,1516],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1907 h,p1908 h,p1976 h,p2001 h,p2007 h,p2052 h,p2055 h,p2013 h,p2012 h,p2029 h,p805 h,p124 h,p149 h,p165 h,p184 h,p198 h,p1520 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2057 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[911,428,896,908,928,930,932,926,912,940,942],?_⟩
  apply pRup_cert a _ [p763 h,p771 h,p794 h,p796 h,p797 h,p798 h,p803 h,p804 h,p805 h,p1755 h,p1756 h,p1997 h,p124 h,p165 h,p184 h,p1520 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2058 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[938,424,942,896,914,908,394,926,928,930,932,912,940],?_⟩
  apply pRup_cert a _ [p1569 h,p1652 h,p1907 h,p1908 h,p1976 h,p2013 h,p2009 h,p2014 h,p124 h,p165 h,p184 h,p1520 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2059 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[939,942,926,928,930,932,1516,1484,896,940,912,1488,908],?_⟩
  apply pRup_cert a _ [p784 h,p805 h,p825 h,p849 h,p869 h,p871 h,p1915 h,p2001 h,p2027 h,p2056 h,p2013 h,p1753 h,p1372 h,p1381 h,p1382 h,p1385 h,p1386 h,p1988 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2060 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[427,942,428,896,914,908,926,928,930,932,938],?_⟩
  apply pRup_cert a _ [p124 h,p149 h,p165 h,p184 h,p198 h,p1569 h,p1652 h,p1907 h,p1908 h,p1976 h,p1520 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2061 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[942,1484,1488,1516,940,908,912,926,930,928,932,896],?_⟩
  apply pRup_cert a _ [p1907 h,p1908 h,p1915 h,p1976 h,p2001 h,p2027 h,p2056 h,p2059 h,p1726 h,p1753 h,p2052 h,p1372 h,p1381 h,p1382 h,p1386 h,p2013 h,p2060 h,p2035 h,p2038 h,p1010 h,p1026 h,p1046 h,p1049 h,p1059 h,p644 h,p645 h,p647 h,p648 h,p649 h,p652 h,p653 h,p654 h,p655 h,p656 h,p657 h,p659 h,p660 h,p661 h,p1895 h,p2051 h,p2050 h,p886 h,p939 h,p2049 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2062 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[798,910,914,938,906,926,928,930,908,932,940,936,912,776,896],?_⟩
  apply pRup_cert a _ [p1903 h,p1907 h,p1908 h,p1909 h,p1976 h,p1902 h,p669 h,p689 h,p704 h,p724 h,p725 h,p1505 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2063 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1516,1488,930,926,932,908,928,940,912,896,1322],?_⟩
  apply pRup_cert a _ [p1730 h,p1903 h,p1907 h,p1908 h,p1909 h,p1915 h,p1976 h,p2001 h,p2016 h,p2027 h,p1731 h,p1629 h,p1753 h,p2052 h,p1766 h,p2054 h,p2056 h,p2061 h,p1372 h,p1381 h,p1382 h,p1385 h,p786 h,p807 h,p873 h,p875 h,p1734 h,p1975 h,p1980 h,p2062 h,p662 h,p690 h,p700 h,p705 h,p723 h,p726 h,p727 h,p728 h,p729 h,p731 h,p732 h,p733 h,p1933 h,p1942 h,p1994 h,p2032 h,p544 h,p552 h,p581 h,p589 h,p596 h,p616 h,p620 h,p621 h,p623 h,p624 h,p625 h,p626 h,p628 h,p1729 h,p1954 h,p1875 h,p1276 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2064 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[914,1476,1484,928,908,926,932,896,930,940,1480,1510,1502,912,1494,1514,1322,1500,1474],?_⟩
  apply pRup_cert a _ [p1796 h,p1907 h,p1908 h,p1916 h,p1976 h,p2001 h,p2055 h,p2000 h,p2013 h,p2044 h,p2035 h,p149 h,p198 h,p1777 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2065 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[799,1412,1448,1418,1454,1410,1422,1430,1432,1434,1442,1444,1408,1450],?_⟩
  apply pRup_cert a _ [p653 h,p670 h,p690 h,p705 h,p715 h,p719 h,p723 h,p726 h,p728 h,p729 h,p732 h,p1831 h,p1836 h,p1931 h,p1935 h,p1933 h,p1942 h,p1994 h,p1937 h,p35 h,p42 h,p1821 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2066 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[804,776,426,384,424,780,410,798,408,416,430,390,394,644,648,666,670,672,676,402,1437,930,926,932,680,682,658,674,654,908,928,940,912],?_⟩
  apply pRup_cert a _ [p1652 h,p1662 h,p1730 h,p1907 h,p1908 h,p1909 h,p1976 h,p1731 h,p1629 h,p1624 h,p1766 h,p1955 h,p1706 h,p1715 h,p686 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2067 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[805,780,1437,806,798,912,908,926,928,932,930,940],?_⟩
  apply pRup_cert a _ [p656 h,p693 h,p708 h,p724 h,p738 h,p1506 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2068 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[915,896,908,926,928,932,930,940,912],?_⟩
  apply pRup_cert a _ [p773 h,p794 h,p815 h,p816 h,p817 h,p818 h,p823 h,p824 h,p825 h,p827 h,p1629 h,p1755 h,p1756 h,p1577 h,p1638 h,p1925 h,p1926 h,p1940 h,p1918 h,p1997 h,p1276 h,p1285 h,p1303 h,p1323 h,p1330 h,p1334 h,p1339 h,p1340 h,p1342 h,p1344 h,p1662 h,p1680 h,p115 h,p135 h,p160 h,p174 h,p179 h,p190 h,p203 h,p2065 h,p1955 h,p544 h,p552 h,p581 h,p596 h,p616 h,p620 h,p621 h,p622 h,p623 h,p625 h,p626 h,p1887 h,p2067 h,p2066 h,p649 h,p660 h,p1989 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2069 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[943,686,930,932,908,912,1436,928,940,926,914],?_⟩
  apply pRup_cert a _ [p786 h,p837 h,p873 h,p875 h,p1963 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2070 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[942,426,926,928,932,930,908,896,940,912,424,394],?_⟩
  apply pRup_cert a _ [p2068 h,p2013 h,p2058 h,p2003 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2071 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[943,784,798,796,804,786,810,778,814,802,812,788,780,806,800,908,930,932,928,912,926,940,896],?_⟩
  apply pRup_cert a _ [p786 h,p807 h,p827 h,p837 h,p850 h,p870 h,p873 h,p875 h,p1506 h,p2001 h,p1815 h,p1376 h,p1389 h,p1975 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2072 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1515,1502,930,926,932,908,928,940,896,912],?_⟩
  apply pRup_cert a _ [p1388 h,p1435 h,p1453 h,p1502 h,p2056 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2073 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1503,896,926,932,908,928,940,912,930,1322],?_⟩
  apply pRup_cert a _ [p1382 h,p1429 h,p1449 h,p1493 h,p2056 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2074 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1489,896,908,926,932,928,930,940,912,1322],?_⟩
  apply pRup_cert a _ [p1362 h,p1376 h,p1402 h,p1423 h,p1445 h,p1448 h,p1449 h,p1451 h,p1453 h,p2068 h,p2064 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2075 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[896,940,908,926,932,930,928,912,1322],?_⟩
  apply pRup_cert a _ [p2068 h,p2073 h,p2074 h,p2072 h,p2063 h,p1370 h,p1389 h,p1412 h,p1436 h,p1468 h,p1487 h,p1500 h,p2064 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2076 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[777,780,798,788,1437,912,908,926,928,932,930,940],?_⟩
  apply pRup_cert a _ [p660 h,p1989 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2077 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[789,1437,666,644,670,672,676,678,930,926,932,680,682,658,674,654,908,928,798,940,912,648],?_⟩
  apply pRup_cert a _ [p649 h,p666 h,p686 h,p702 h,p703 h,p704 h,p706 h,p708 h,p709 h,p712 h,p1262 h,p1290 h,p1303 h,p1316 h,p1330 h,p1339 h,p1342 h,p1343 h,p1344 h,p1539 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2078 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[426,780,798,1437,930,926,932,908,928,940,912,669,936,906],?_⟩
  apply pRup_cert a _ [p544 h,p552 h,p573 h,p581 h,p589 h,p596 h,p604 h,p610 h,p616 h,p620 h,p621 h,p622 h,p623 h,p624 h,p625 h,p626 h,p628 h,p1652 h,p1730 h,p1903 h,p1907 h,p1908 h,p1909 h,p1976 h,p1713 h,p2077 h,p1755 h,p1756 h,p1887 h,p2076 h,p2067 h,p1705 h,p689 h,p692 h,p697 h,p1708 h,p1593 h,p1693 h,p1898 h,p1727 h,p1516 h,p110 h,p161 h,p1517 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2079 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[780,669,798,1437,930,926,932,908,928,940,912,936,906],?_⟩
  apply pRup_cert a _ [p544 h,p552 h,p573 h,p596 h,p604 h,p610 h,p616 h,p620 h,p622 h,p623 h,p624 h,p626 h,p628 h,p1907 h,p1908 h,p2078 h,p1755 h,p1756 h,p134 h,p165 h,p184 h,p189 h,p201 h,p1516 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2080 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[941],?_⟩
  apply pRup_cert a _ [p760 h,p785 h,p806 h,p826 h,p845 h,p863 h,p872 h,p874 h,p876 h,p1507 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2081 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1437,912,798,804,806,788,776,796,800,812,908,926,928,932,930,784],?_⟩
  apply pRup_cert a _ [p1316 h,p1903 h,p1907 h,p1908 h,p1909 h,p1976 h,p2080 h,p1840 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2082 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[915,912,926,928,932,930,908],?_⟩
  apply pRup_cert a _ [p748 h,p826 h,p2068 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2083 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1517,1514,928,908,926,932,394,930,896,1484,942,912,424],?_⟩
  apply pRup_cert a _ [p1389 h,p1412 h,p1468 h,p1476 h,p1481 h,p1493 h,p1496 h,p1500 h,p1907 h,p1908 h,p1976 h,p2080 h,p2082 h,p2070 h,p2000 h,p2013 h,p1777 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2084 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[1514,896,928,908,926,932,394,930,424,1484,942,912],?_⟩
  apply pRup_cert a _ [p1796 h,p1907 h,p1908 h,p1916 h,p1976 h,p2080 h,p2082 h,p2083 h,p2001 h,p2070 h,p2000 h,p2013 h,p2061 h,p1376 h,p1402 h,p1445 h,p1449 h,p1451 h,p1777 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2085 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[686,912,930,932,908,928,926,936,906,1436],?_⟩
  apply pRup_cert a _ [p1904 h,p1905 h,p1907 h,p1908 h,p1976 h,p2080 h,p2082 h,p1755 h,p1756 h,p1963 h,p2069 h,p759 h,p805 h,p2013 h,p2070 h,p1693 h,p114 h,p129 h,p165 h,p173 h,p178 h,p189 h,p195 h,p1774 h,p2084 h,p1492 h,p2072 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2086 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[942,428,930,932,908,928,912,936,906,926,416,388,408,420,390,910,384,404,410,668],?_⟩
  apply pRup_cert a _ [p1569 h,p1730 h,p1904 h,p1905 h,p1907 h,p1908 h,p1976 h,p2080 h,p2082 h,p1755 h,p1756 h,p1629 h,p1766 h,p1531 h,p759 h,p1774 h,p2084 h,p1492 h,p2072 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2087 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[427,912,932,796,930,798,908,926,776,936,906,928,1436],?_⟩
  apply pRup_cert a _ [p114 h,p129 h,p134 h,p165 h,p173 h,p178 h,p189 h,p195 h,p201 h,p1903 h,p1907 h,p1908 h,p1909 h,p1976 h,p2080 h,p2082 h,p2085 h,p1956 h,p628 h,p2086 h,p761 h,p875 h,p1902 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2088 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[943,912,932,796,930,798,908,926,776,936,906,928],?_⟩
  apply pRup_cert a _ [p761 h,p807 h,p827 h,p837 h,p875 h,p1910 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2089 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[912,908,906,926,930,928,932,936,796,798,776,804,806,788,800,812,784],?_⟩
  apply pRup_cert a _ [p1907 h,p1908 h,p1976 h,p2080 h,p2081 h,p2082 h,p2088 h,p1755 h,p1756 h,p2085 h,p2087 h,p628 h,p2070 h,p759 h,p1973 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2090 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[913,796,776,798],?_⟩
  apply pRup_cert a _ [p747 h,p772 h,p793 h,p808 h,p809 h,p811 h,p812 h,p813 h,p1910 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2091 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[911,930,926,928,906,936,796,798,776,804,806,788,800,812,784],?_⟩
  apply pRup_cert a _ [p787 h,p793 h,p802 h,p2089 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2092 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[930,896,926,928,936,796,798,776,804,806,788,800,812,784,906,914],?_⟩
  apply pRup_cert a _ [p1976 h,p2090 h,p2091 h,p1910 h,p791 h,p866 h,p2089 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2093 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[896,914,906,936,926,928,796,798,776,804,806,788,800,812,784],?_⟩
  apply pRup_cert a _ [p1907 h,p1908 h,p1976 h,p2092 h,p801 h,p862 h,p864 h,p1508 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2094 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[897,796,926,928,936,906,798,776,804,806,788,800,812,784],?_⟩
  apply pRup_cert a _ [p745 h,p747 h,p755 h,p756 h,p2089 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2095 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[781,788,928,906,936,798,926],?_⟩
  apply pRup_cert a _ [p645 h,p664 h,p669 h,p671 h,p673 h,p674 h,p677 h,p2080 h,p2090 h,p2094 h,p2093 h,p788 h,p821 h,p822 h,p2068 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2096 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[908,932,926,930,928,912,796,798,776,936,906,896],?_⟩
  apply pRup_cert a _ [p1730 h,p1907 h,p1908 h,p1976 h,p2080 h,p2082 h,p2088 h,p1755 h,p1756 h,p1629 h,p2013 h,p2070 h,p1693 h,p165 h,p184 h,p189 h,p2087 h,p1663 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2097 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[909,796,936,798,896,776,930,906],?_⟩
  apply pRup_cert a _ [p787 h,p788 h,p789 h,p791 h,p1910 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2098 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[796,776,936,798,896,930,906,926,928,912],?_⟩
  apply pRup_cert a _ [p1976 h,p2097 h,p2096 h,p802 h,p822 h,p866 h,p1910 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2099 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[776,896,788,936,798,930,906,926,928,912],?_⟩
  apply pRup_cert a _ [p1909 h,p2095 h,p2098 h,p689 h,p724 h,p725 h,p1505 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2100 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[933,914,906,936,926,928,896],?_⟩
  apply pRup_cert a _ [p802 h,p841 h,p859 h,p866 h,p867 h,p1507 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2101 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[914,908,930,928,912,936,906,926,896,798,788],?_⟩
  apply pRup_cert a _ [p1907 h,p1908 h,p1976 h,p2080 h,p2095 h,p2099 h,p2100 h,p644 h,p647 h,p648 h,p652 h,p654 h,p655 h,p656 h,p657 h,p659 h,p660 h,p661 h,p1755 h,p1756 h,p2076 h,p2071 h,p2085 h,p2013 h,p2070 h,p628 h,p1693 h,p1956 h,p114 h,p129 h,p165 h,p173 h,p178 h,p189 h,p195 h,p2086 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2102 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[908,896,926,928,930,912,936,906,798,788],?_⟩
  apply pRup_cert a _ [p2080 h,p2101 h,p822 h,p2068 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2103 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[896,930,906,926,928,936,912,798,788],?_⟩
  apply pRup_cert a _ [p1652 h,p2102 h,p787 h,p788 h,p791 h,p792 h,p1507 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2104 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[930,912,926,928,936,906,798,788],?_⟩
  apply pRup_cert a _ [p1976 h,p2080 h,p2095 h,p2103 h,p745 h,p748 h,p756 h,p759 h,p1973 h,p544 h,p581 h,p596 h,p616 h,p620 h,p621 h,p624 h,p625 h,p626 h,p628 h,p2079 h,p1954 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2105 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[931],?_⟩
  apply pRup_cert a _ [p755 h,p780 h,p801 h,p821 h,p834 h,p847 h,p851 h,p855 h,p860 h,p861 h,p862 h,p864 h,p1508 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2106 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[912,798,936,896,906,926,928],?_⟩
  apply pRup_cert a _ [p2105 h,p2103 h,p649 h,p704 h,p2098 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2107 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[913,914,906,936,896,926,928],?_⟩
  apply pRup_cert a _ [p793 h,p810 h,p811 h,p813 h,p814 h,p1507 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2108 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[938,910,936,926,928,914,906,896],?_⟩
  apply pRup_cert a _ [p1730 h,p1903 h,p1907 h,p1908 h,p1909 h,p1915 h,p1976 h,p2016 h,p2080 h,p2100 h,p2105 h,p2107 h,p1508 h,p2106 h,p792 h,p653 h,p662 h,p670 h,p690 h,p700 h,p705 h,p723 h,p726 h,p727 h,p728 h,p729 h,p731 h,p732 h,p733 h,p1629 h,p1731 h,p1734 h,p1815 h,p2001 h,p1933 h,p1942 h,p1994 h,p1766 h,p1372 h,p1374 h,p1376 h,p1381 h,p1382 h,p1383 h,p1385 h,p1389 h,p2032 h,p544 h,p552 h,p581 h,p589 h,p596 h,p616 h,p620 h,p621 h,p623 h,p624 h,p625 h,p626 h,p628 h,p1729 h,p1954 h,p1875 h,p1276 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2109 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[910,914,926,936,906,896,928],?_⟩
  apply pRup_cert a _ [p1730 h,p1907 h,p1908 h,p1976 h,p2080 h,p2100 h,p2105 h,p2107 h,p2108 h,p791 h,p875 h,p1913 h,p1629 h,p1755 h,p2013 h,p2070 h,p1693 h,p114 h,p129 h,p165 h,p173 h,p178 h,p184 h,p189 h,p195 h,p1663 h,p2086 h,p2085 h,p628 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2110 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[914,928,926,896,936,906],?_⟩
  apply pRup_cert a _ [p2080 h,p2100 h,p2105 h,p2107 h,p2109 h,p787 h,p807 h,p2013 h,p2057 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2111 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[928,926,896,936,906],?_⟩
  apply pRup_cert a _ [p2080 h,p2105 h,p2110 h,p788 h,p808 h,p822 h,p2068 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2112 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[929],?_⟩
  apply pRup_cert a _ [p754 h,p779 h,p800 h,p820 h,p840 h,p855 h,p856 h,p857 h,p858 h,p1507 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2113 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[936,906,896],?_⟩
  apply pRup_cert a _ [p1652 h,p2105 h,p2112 h,p2111 h,p799 h,p819 h,p853 h,p854 h,p1507 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2114 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[495,1280,1326,896,908,910,914,926,932,942,1284,1288,1298,1302,1310,1316],?_⟩
  apply pRup_cert a _ [p225 h,p257 h,p275 h,p286 h,p293 h,p299 h,p313 h,p314 h,p315 h,p1569 h,p1976 h,p2025 h,p2040 h,p2042 h,p2105 h,p2112 h,p1559 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2115 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[451,942,938,932,896,908,912,914,926],?_⟩
  apply pRup_cert a _ [p204 h,p213 h,p214 h,p215 h,p216 h,p217 h,p218 h,p219 h,p220 h,p221 h,p222 h,p223 h,p224 h,p225 h,p1569 h,p1907 h,p1908 h,p1976 h,p2105 h,p2112 h,p1523 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2116 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[479,1280,1326,1316,1310,896,908,910,914,926,932,942,1284,1288,1298,1302],?_⟩
  apply pRup_cert a _ [p220 h,p252 h,p270 h,p281 h,p288 h,p294 h,p300 h,p301 h,p302 h,p1569 h,p1976 h,p2025 h,p2040 h,p2042 h,p2105 h,p2112 h,p1559 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2117 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[477,942,938,932,926,896,908,912,914],?_⟩
  apply pRup_cert a _ [p208 h,p230 h,p237 h,p244 h,p260 h,p265 h,p277 h,p287 h,p294 h,p295 h,p296 h,p297 h,p298 h,p299 h,p1569 h,p1907 h,p1908 h,p1976 h,p2105 h,p2112 h,p1523 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2118 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[483,1280,1326,1316,1310,1302,896,908,910,914,926,932,942,1284,1288,1298],?_⟩
  apply pRup_cert a _ [p222 h,p254 h,p272 h,p283 h,p289 h,p296 h,p305 h,p306 h,p307 h,p1569 h,p1976 h,p2025 h,p2040 h,p2042 h,p2105 h,p2112 h,p1559 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2119 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[459,942,938,932,926,914,896,908,912],?_⟩
  apply pRup_cert a _ [p205 h,p226 h,p234 h,p240 h,p248 h,p249 h,p250 h,p251 h,p252 h,p253 h,p254 h,p255 h,p256 h,p257 h,p1569 h,p1907 h,p1908 h,p1976 h,p2105 h,p2112 h,p1523 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2120 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[449,1280,1326,1318,1310,1306,896,908,910,914,926,942,1302,1284,1288,1298],?_⟩
  apply pRup_cert a _ [p204 h,p205 h,p206 h,p207 h,p208 h,p209 h,p210 h,p211 h,p212 h,p1569 h,p1907 h,p1908 h,p1976 h,p2025 h,p2040 h,p2112 h,p1558 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2121 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[493,942,938,932,926,914,912,908,896],?_⟩
  apply pRup_cert a _ [p212 h,p233 h,p239 h,p247 h,p262 h,p267 h,p279 h,p292 h,p302 h,p304 h,p307 h,p310 h,p312 h,p315 h,p1569 h,p1907 h,p1908 h,p1976 h,p2105 h,p2112 h,p1523 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2122 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[457,1280,1326,1316,1310,1302,1298,896,908,910,914,926,932,942,1288,1284],?_⟩
  apply pRup_cert a _ [p215 h,p240 h,p241 h,p242 h,p243 h,p244 h,p245 h,p246 h,p247 h,p1569 h,p1976 h,p2025 h,p2040 h,p2042 h,p2105 h,p2112 h,p1559 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2123 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[469,942,938,932,926,914,912,908,896],?_⟩
  apply pRup_cert a _ [p206 h,p227 h,p235 h,p241 h,p258 h,p263 h,p268 h,p269 h,p270 h,p271 h,p272 h,p273 h,p274 h,p275 h,p1569 h,p1907 h,p1908 h,p1976 h,p2105 h,p2112 h,p1523 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2124 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[453,1280,1326,1316,1310,1302,1298,896,908,910,914,926,932,942,1288,1284],?_⟩
  apply pRup_cert a _ [p213 h,p226 h,p227 h,p228 h,p229 h,p230 h,p231 h,p232 h,p233 h,p1569 h,p1976 h,p2025 h,p2040 h,p2042 h,p2105 h,p2112 h,p1559 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2125 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[489,942,938,932,926,914,912,908,896],?_⟩
  apply pRup_cert a _ [p211 h,p232 h,p238 h,p246 h,p261 h,p266 h,p278 h,p291 h,p301 h,p303 h,p306 h,p309 h,p311 h,p314 h,p1569 h,p1907 h,p1908 h,p1976 h,p2105 h,p2112 h,p1523 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2126 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[474,486,896,908,912,914,926,932,938,942,910],?_⟩
  apply pRup_cert a _ [p1569 h,p1907 h,p1908 h,p1976 h,p2025 h,p2040 h,p2042 h,p2080 h,p2105 h,p2112 h,p2115 h,p2117 h,p2119 h,p2121 h,p2123 h,p2125 h,p2075 h,p1068 h,p1079 h,p1096 h,p1114 h,p1121 h,p1128 h,p1136 h,p1145 h,p1146 h,p1147 h,p1559 h,p2114 h,p2116 h,p2118 h,p2120 h,p2122 h,p2124 h,p236 h,p259 h,p264 h,p276 h,p282 h,p284 h,p1523 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2127 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[475,1280,1326,1318,1310,1306,1302,896,908,910,914,926,942,1298,1288,1284],?_⟩
  apply pRup_cert a _ [p219 h,p251 h,p269 h,p280 h,p287 h,p289 h,p290 h,p291 h,p292 h,p1569 h,p1907 h,p1908 h,p1976 h,p2025 h,p2040 h,p2112 h,p1558 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2128 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[937],?_⟩
  apply pRup_cert a _ [p758 h,p767 h,p790 h,p804 h,p812 h,p824 h,p835 h,p848 h,p852 h,p856 h,p861 h,p865 h,p868 h,p871 h,p872 h,p873 h,p2025 h,p2040 h,p2075 h,p2115 h,p2117 h,p2119 h,p2121 h,p2123 h,p2125 h,p1068 h,p1079 h,p1096 h,p1114 h,p1121 h,p1128 h,p1136 h,p1145 h,p1146 h,p1147 h,p2118 h,p2127 h,p2126 h,p285 h,p308 h,p1558 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2129 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[896],?_⟩
  apply pRup_cert a _ [p2080 h,p2105 h,p2112 h,p2128 h,p2113 h,p770 h,p772 h,p773 h,p778 h,p781 h,p784 h,p786 h,p2013 h,p2039 h,p2060 h]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def p2130 {a : ℕ → ℕ} (h : CompletionHyp a) : PCert a := by
  refine ⟨[],?_⟩
  apply pRup_cert a _ [p1652 h,p1730 h,p1907 h,p1908 h,p1976 h,p2080 h,p2105 h,p2112 h,p2128 h,p2129 h,p744 h,p745 h,p746 h,p747 h,p748 h,p753 h,p756 h,p759 h,p1629 h,p1731 h,p1734 h,p1577 h,p1638 h,p1872 h,p1973 h,p1766 h,p544 h,p552 h,p581 h,p589 h,p596 h,p616 h,p620 h,p621 h,p622 h,p623 h,p624 h,p625 h,p626 h,p628 h,p1729 h,p1954 h,p1276 h,p1285 h,p1303 h,p1323 h,p1330 h,p1334 h,p1339 h,p1340 h,p1342 h,p2065 h,p2077 h,p2104 h]
  rfl

theorem certificate_contradiction (a : ℕ → ℕ)
    (hdom : DomainHyp a) (hbad : PatternHyp a) : False := by
  have h := (p2130 (a := a) ⟨hdom,hbad⟩).property
  change pSat a [] at h
  simpa [pSat] using h

end PEqualNP.Outside.L_lib_30555


theorem PEqualNP.Outside.L_lib_30555 : (
  let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [16, 17], [18, 19], [6, 20], [7, 8], [8, 21], [9, 22], [10, 23], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [5, 6, 19], [5, 6], [6, 7], [8, 9], [9, 10], [0, 10]]
  ∀ M : List (List ℕ), M.length = 24 →
    (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  exact PEqualNP.Outside.L_lib_30555.graph_reduce
    PEqualNP.Outside.L_lib_30555.certificate_contradiction
