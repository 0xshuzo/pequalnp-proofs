import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30712_aux

open Finset

def C : List (List ℕ) := [[1, 3, 4], [6, 8, 10], [13, 14, 8], [13, 16, 19], [13, 21, 23], [16, 5, 24], [27, 11, 15], [4, 16, 7], [29, 18, 1], [24, 30, 22], [25, 15, 3], [31, 22, 24], [19, 15, 17], [8, 12, 5], [27, 9, 32], [1, 21, 28], [32, 11, 26], [20, 15, 13]]

def points : List (List ℕ) := [[59939, 76587], [11394, 13504, 34944], [43338, 43362, 95087, 128877], [63181, 86645, 87773, 120437], [28106, 60878], [92727], [93858, 111840], [2185, 54472, 60041], [21709, 120285], [1482, 1486], [13774, 120054], [50634, 50638], [28552, 55261], [27439, 54925], [43358, 60191], [13773, 103669], [38112, 52897], [2525, 10698, 102645], [54484, 71132], [96127, 117567, 119677], [2194, 35984, 87709, 87733], [10634, 43298, 44426, 67890], [70193, 102965], [38344], [19231, 37213], [71030, 76599, 128886], [10786, 109362], [129585, 129589], [11017, 117297], [80433, 80437], [75810, 102519], [76146, 103632], [70880, 87713], [27402, 117298], [78174, 92959], [28426, 120373, 128546]]

def fullMask : ℕ := 11596889261120880683752839624583408459852174936430292961253454275
def maskTable : List ℕ := [8254445571720743352855632469049233772638210233234568758062756288, 3342443689400137330897207155534174687213964703195724203190697987, 3291028142180023174986176678650804832384674757531475425441382784, 8305861118940857508766662945932603627467500178898817535812071491, 8228747117241143796762304698602421935820760092442161147765862851, 3368142143879736886990534925980986524031414843988131813487591424, 9873849943163804216316562944368298609006246608179169657115648449, 1723039317957076467436276680215109850845928328251123304137805826, 8227943353955170895015269858002826529518383386538716235552846275, 3368945907165709788737569766580581930333791549891576725700608000, 1723039514116505698270050553926153519954632471834177725988606400, 9873849747004374985482789070657254939897542464596115235264847875, 11571171678006866517499777470621760620814520846732082093618102595, 25717583114014166253062153961647839037654089698210867635351680, 11596870233656245292876425352910604441403239021655363689151787011, 19027464635390876414271672804018448935914774929272101667264, 9873849845084089408221236648740499609311962276986851663286108609, 1723039416036791275531602975842908850540212659443441297967345666, 25717584646509701409961521438869345658099004581597226427494848, 11571171676474370982342878103144539114194075931848695734825959427, 78338332407802990655402697858437534034856933629429794623484163, 11518550928713077693097436926724970925817318002800863166629970112, 9898757383165006577127534335454720489286409364481271891587022976, 1698131877955874106625305289128687970565765571949021069666431299, 1698131877884020840127568778058122009450102454985628882166624579, 9898757383236859843625270846525286450402072481444664079086829696, 3291831614194916342388381274036034079045714089906792487378747648, 8305057646925964341364458350547374380806460846523500473874706627, 25717584718719851193275491330981617673010780805562453815472578, 11571171676402160832559564133252426842179164155624730507437981697, 1723058248946328607820083789508681992503089636562559881941893314, 9873831012174552075932755835074726467349085299867733079311560961, 1645906291832645025554115001630413305431334430567547409581486529, 9950982969288235658198724622952995154420840505862745551671967746]

private def node (T : List (List ℕ)) (i : ℕ) := T.getD i []
private def question (T : List (List ℕ)) (i : ℕ) := (node T i).getD 0 0
private def fstKid (T : List (List ℕ)) (i : ℕ) := (node T i).getD 1 0
private def sndKid (T : List (List ℕ)) (i : ℕ) := (node T i).getD 2 0

private def TreeOK (T : List (List ℕ)) : Prop :=
  0 < T.length ∧
    (∀ i : ℕ, i < T.length → ((node T i).length = 2 ∨ ((node T i).length = 3 ∧ i < fstKid T i ∧
       fstKid T i < sndKid T i ∧ sndKid T i < T.length))) ∧
    (∀ i j : ℕ, i < j → j < T.length → (node T i).length = 3 → (node T j).length = 3 →
       (fstKid T i ≠ fstKid T j ∧ fstKid T i ≠ sndKid T j ∧
        sndKid T i ≠ fstKid T j ∧ sndKid T i ≠ sndKid T j))

private def Edge (T : List (List ℕ)) (i j : ℕ) : Prop :=
  i<T.length ∧ (node T i).length=3 ∧ (j=fstKid T i ∨ j=sndKid T i)

private theorem edge_inc {T : List (List ℕ)} (h : TreeOK T) {i j : ℕ} (e : Edge T i j) :
    i<j ∧ j<T.length := by
  rcases h.2.1 i e.1 with n | ⟨_,h₁,h₂,h₃⟩
  · rw [e.2.1] at n
    omega
  · rcases e.2.2 with rfl | rfl <;> omega

private theorem edge_unique {T : List (List ℕ)} (h : TreeOK T) {i j k : ℕ}
    (a : Edge T i k) (b : Edge T j k) : i=j := by
  have no {x y : ℕ} (lt : x<y) (a : Edge T x k) (b : Edge T y k) : False := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h.2.2 x y lt b.1 a.2.1 b.2.1
    rcases a.2.2 with u | u <;> rcases b.2.2 with v | v
    · exact h₁ (u.symm.trans v)
    · exact h₂ (u.symm.trans v)
    · exact h₃ (u.symm.trans v)
    · exact h₄ (u.symm.trans v)
  rcases lt_trichotomy i j with e | e | e
  · exact (no e a b).elim
  · exact e
  · exact (no e b a).elim

private inductive Route (T : List (List ℕ)) (i : ℕ) : ℕ → Prop
  | nil : Route T i i
  | snoc {j k : ℕ} : Route T i j → Edge T j k → Route T i k

private theorem route_le {T : List (List ℕ)} (h : TreeOK T) {i j : ℕ} (p : Route T i j) : i≤j := by
  induction p with
  | nil => exact le_rfl
  | snoc _ he ih => exact ih.trans (edge_inc h he).1.le

private theorem route_append {T : List (List ℕ)} {i j k : ℕ} (p : Route T i j) (q : Route T j k) :
    Route T i k := by
  induction q with
  | nil => exact p
  | snoc _ e ih => exact Route.snoc ih e

private theorem route_compare {T : List (List ℕ)} (h : TreeOK T) {i j k : ℕ}
    (a : Route T i k) (b : Route T j k) : Route T i j ∨ Route T j i := by
  induction a with
  | nil => exact Or.inr b
  | @snoc v w a e ih =>
    cases b with
    | nil => exact Or.inl (Route.snoc a e)
    | @snoc v' _ b e' =>
      have H : v=v' := edge_unique h e e'
      subst v'
      exact ih b

private theorem route_last {T : List (List ℕ)} {a b : ℕ} (h : Route T a b) (ne : a ≠ b) :
    ∃ k, Route T a k ∧ Edge T k b := by
  cases h with
  | nil => exact (ne rfl).elim
  | snoc h e => exact ⟨_,h,e⟩

private noncomputable def routeLeaves (T : List (List ℕ)) (i : ℕ) : Finset ℕ := by
  classical
  exact (range T.length).filter (fun j => (node T j).length=2 ∧ Route T i j)

private theorem routeLeaves_mem {T : List (List ℕ)} {i j : ℕ} :
    j∈routeLeaves T i ↔ j<T.length ∧ (node T j).length=2 ∧ Route T i j := by
  classical
  simp [routeLeaves]

private theorem child_bound {T : List (List ℕ)} (h : TreeOK T) {i : ℕ} (hi : i<T.length)
    (n : (node T i).length=3) :
    (routeLeaves T (fstKid T i)).card + (routeLeaves T (sndKid T i)).card ≤
      (routeLeaves T i).card := by
  let a := fstKid T i
  let b := sndKid T i
  have ea : Edge T i a := ⟨hi,n,Or.inl rfl⟩
  have eb : Edge T i b := ⟨hi,n,Or.inr rfl⟩
  have hh : a<b := by
    rcases h.2.1 i hi with e | e
    · rw [n] at e
      omega
    · exact e.2.2.1
  have sep : Disjoint (routeLeaves T a) (routeLeaves T b) := by
    apply disjoint_left.mpr
    intro j ha hb
    rcases route_compare h (routeLeaves_mem.mp ha).2.2 (routeLeaves_mem.mp hb).2.2 with H | H
    · obtain ⟨k,h₁,h₂⟩ := route_last H (ne_of_lt hh)
      have e : k=i := edge_unique h h₂ eb
      subst k
      exact (not_le_of_gt (edge_inc h ea).1) (route_le h h₁)
    · exact (not_le_of_gt hh) (route_le h H)
  have sub : routeLeaves T a ∪ routeLeaves T b ⊆ routeLeaves T i := by
    intro j hj
    rcases mem_union.mp hj with H | H
    · obtain ⟨q,v,w⟩ := routeLeaves_mem.mp H
      exact routeLeaves_mem.mpr ⟨q,v,route_append (Route.snoc Route.nil ea) w⟩
    · obtain ⟨q,v,w⟩ := routeLeaves_mem.mp H
      exact routeLeaves_mem.mpr ⟨q,v,route_append (Route.snoc Route.nil eb) w⟩
  have c := card_le_card sub
  rwa [card_union_of_disjoint sep] at c

private def nextNode (T : List (List ℕ)) (A : ℕ → Bool) (i : ℕ) :=
  if A (question T i) then sndKid T i else fstKid T i

private def Reached (T : List (List ℕ)) (A : ℕ → Bool) (i : ℕ) : Prop :=
  ∀ R : ℕ → Prop, R 0 → (∀ j, R j → (node T j).length=3 → R (nextNode T A j)) → R i

def li (c p : ℕ) := (C.getD c []).getD p 0
def tag (c : ℕ) (b : Bool) := c + if b then 18 else 0
def cOf (l : ℕ) := l%18
def bOf (l : ℕ) : Bool := decide (18 ≤ l)
def want (l p : ℕ) : ℕ × Bool :=
  let v := li (cOf l) p
  (v/2,(bOf l != (v%2==1)))

theorem tagInfo (c : ℕ) (b : Bool) (hc : c<18) :
    tag c b<36 ∧ cOf (tag c b)=c ∧ bOf (tag c b)=b := by
  cases b <;> unfold tag cOf bOf <;> simp_all <;> omega

def each (n : ℕ) (f : ℕ → Bool) := (List.range n).all f
def any (n : ℕ) (f : ℕ → Bool) := (List.range n).any f

theorem each_spec {n : ℕ} {f : ℕ → Bool} :
    each n f = true ↔ ∀ i < n, f i = true := by simp [each,List.all_eq_true]

theorem any_spec {n : ℕ} {f : ℕ → Bool} :
    any n f = true ↔ ∃ i < n, f i = true := by simp [any,List.any_eq_true]

def assignment (w u : ℕ) : Bool := if u<17 then w.testBit u else false
def samples (l : ℕ) := points.getD l []
def sampleBad (w l : ℕ) :=
  each 3 fun p => assignment w (want l p).1 == (want l p).2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
theorem uniqueCert : each 36 (fun l => (samples l).all fun w =>
    each 36 (fun l' => !(sampleBad w l') || (l' == l))) = true := by
  decide +kernel

theorem uniqueTag {l l' w : ℕ} (hl : l<36) (hw : w∈samples l) (hl' : l'<36)
    (hp : ∀ p<3, assignment w (want l' p).1=(want l' p).2) : l'=l := by
  have h := each_spec.mp (List.all_eq_true.mp (each_spec.mp uniqueCert l hl) w hw) l' hl'
  have hS : sampleBad w l' = true := each_spec.mpr fun p hp' => beq_iff_eq.mpr (hp p hp')
  simpa [hS] using h

abbrev Pins := List (ℕ × Bool)
def Agree (P : Pins) (A : ℕ → Bool) : Prop := ∀ e∈P, A e.1=e.2
def Tail (A : ℕ → Bool) : Prop := ∀ u, 17≤u → A u=false
def Valid (P : Pins) := ∃ A : ℕ → Bool, Tail A ∧ Agree P A
def visited (P : Pins) (u : ℕ) := P.any fun e => e.1==u
def agreesB (P : Pins) (w : ℕ) := P.all fun e => assignment w e.1 == e.2
def terminal (P : Pins) := any 36 fun l => each 3 fun p => P.contains (want l p)
def hit (P : Pins) (l : ℕ) := (samples l).any (agreesB P)
def hits (P : Pins) : Finset ℕ := (Finset.range 36).filter (fun l => hit P l=true)
def countHits (P : Pins) : ℕ := (hits P).card

theorem eqB {P : Pins} {w : ℕ} (h : agreesB P w=true) : Agree P (assignment w) := by
  intro e he
  exact beq_iff_eq.mp (List.all_eq_true.mp h e he)

theorem notVisited {P : Pins} {u : ℕ} (h : visited P u=false) :
    ∀ e∈P, e.1≠u := by
  intro e he hu
  have h' : visited P u = true := List.any_eq_true.mpr ⟨e,he,beq_iff_eq.mpr hu⟩
  rw [h] at h'
  contradiction

theorem didVisit {P : Pins} {u : ℕ} (h : visited P u=true) : ∃ b : Bool, (u,b)∈P := by
  obtain ⟨⟨v,b⟩,hm,he⟩ := List.any_eq_true.mp h
  have e : v=u := beq_iff_eq.mp he
  exact ⟨b,e ▸ hm⟩

theorem validExtend {P : Pins} {u : ℕ} (h : Valid P) (hu : u<17)
    (hf : visited P u=false) (b : Bool) : Valid ((u,b)::P) := by
  obtain ⟨A,hA,hP⟩ := h
  let B (v : ℕ) := if v=u then b else A v
  refine ⟨B,fun v hv => by simp [B,show v≠u by omega,hA v hv],?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl|hm
  · simp [B]
  · simp [B,notVisited hf _ hm,hP e hm]

def queryMask (u : ℕ) (b : Bool) := maskTable.getD (2*u + b.toNat) 0
def compatible (P : Pins) : ℕ :=
  P.foldr (fun e r => queryMask e.1 e.2 &&& r) fullMask
def PinsBounded (P : Pins) := ∀ e ∈ P, e.1<17

set_option maxRecDepth 10000 in
theorem widthValid : ∀ l : Fin 36, ∀ j : Fin 6,
    fullMask.testBit (6*l.val+j.val)=true → j.val<(samples l.val).length := by decide +kernel

def maskCheck (u : ℕ) :=
  each 36 fun l => each 6 fun j =>
    ((!(queryMask u false).testBit (6*l+j)) || (!assignment ((samples l).getD j 0) u)) &&
    ((!(queryMask u true).testBit (6*l+j)) || assignment ((samples l).getD j 0) u)

theorem maskOK0 : maskCheck 0=true := by decide +kernel
theorem maskOK1 : maskCheck 1=true := by decide +kernel
theorem maskOK2 : maskCheck 2=true := by decide +kernel
theorem maskOK3 : maskCheck 3=true := by decide +kernel
theorem maskOK4 : maskCheck 4=true := by decide +kernel
theorem maskOK5 : maskCheck 5=true := by decide +kernel
theorem maskOK6 : maskCheck 6=true := by decide +kernel
theorem maskOK7 : maskCheck 7=true := by decide +kernel
theorem maskOK8 : maskCheck 8=true := by decide +kernel
theorem maskOK9 : maskCheck 9=true := by decide +kernel
theorem maskOK10 : maskCheck 10=true := by decide +kernel
theorem maskOK11 : maskCheck 11=true := by decide +kernel
theorem maskOK12 : maskCheck 12=true := by decide +kernel
theorem maskOK13 : maskCheck 13=true := by decide +kernel
theorem maskOK14 : maskCheck 14=true := by decide +kernel
theorem maskOK15 : maskCheck 15=true := by decide +kernel
theorem maskOK16 : maskCheck 16=true := by decide +kernel

theorem maskAll (u : ℕ) (hu : u<17) : maskCheck u=true := by
  interval_cases u
  · exact maskOK0
  · exact maskOK1
  · exact maskOK2
  · exact maskOK3
  · exact maskOK4
  · exact maskOK5
  · exact maskOK6
  · exact maskOK7
  · exact maskOK8
  · exact maskOK9
  · exact maskOK10
  · exact maskOK11
  · exact maskOK12
  · exact maskOK13
  · exact maskOK14
  · exact maskOK15
  · exact maskOK16

theorem queryValid {u l j : ℕ} (hu : u<17) (hl : l<36) (hj : j<6) (b : Bool)
    (hm : (queryMask u b).testBit (6*l+j)=true) : assignment ((samples l).getD j 0) u=b := by
  have hh := each_spec.mp (each_spec.mp (maskAll u hu) l hl) j hj
  cases b
  · have h := ((Bool.and_eq_true _ _).mp hh).1
    simpa [hm] using h
  · have h := ((Bool.and_eq_true _ _).mp hh).2
    simpa [hm] using h

theorem maskAt {P : Pins} {i : ℕ} (h : (compatible P).testBit i=true) :
    fullMask.testBit i=true ∧ ∀ e∈P, (queryMask e.1 e.2).testBit i=true := by
  induction P with
  | nil => exact ⟨h,by simp⟩
  | cons e P ih =>
    change ((queryMask e.1 e.2 &&& compatible P).testBit i)=true at h
    rw [Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨f,hh⟩ := ih h.2
    refine ⟨f,fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl|hm
    · exact h.1
    · exact hh a hm

def countPacked (b : ℕ) : ℕ :=
  ((Finset.range 36).filter (fun l => (b >>> (6*l)) % 64 ≠ 0)).card

theorem packed_le {P : Pins} (hP : PinsBounded P) :
    countPacked (compatible P) ≤ countHits P := by
  unfold countPacked countHits
  apply card_le_card
  intro l hl
  obtain ⟨hr,hn⟩ := mem_filter.mp hl
  have hL : l<36 := mem_range.mp hr
  obtain ⟨j,hj⟩ := Nat.exists_testBit_of_ne_zero hn
  have hh : (compatible P >>> (6*l) % 2^6).testBit j=true := hj
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Bool.and_eq_true] at hh
  have hJ : j<6 := of_decide_eq_true hh.1
  obtain ⟨hfull,hpin⟩ := maskAt hh.2
  have hb := widthValid ⟨l,hL⟩ ⟨j,hJ⟩ hfull
  have hmem : (samples l).getD j 0 ∈ samples l := by
    rw [List.getD_eq_getElem _ _ hb]
    exact List.getElem_mem hb
  apply mem_filter.mpr
  refine ⟨hr,List.any_eq_true.mpr ⟨_,hmem,List.all_eq_true.mpr fun e he => ?_⟩⟩
  exact beq_iff_eq.mpr (queryValid (hP e he) hL hJ _ (hpin e he))


def minRow (xs : List ℕ) := xs.foldr min 52

theorem rowLe {xs : List ℕ} {k : ℕ} (hk : k∈xs) : minRow xs≤k := by
  induction xs with
  | nil => simp at hk
  | cons n ns ih =>
    change min n (minRow ns) ≤ k
    rcases List.mem_cons.mp hk with rfl|h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem rowGe {xs : List ℕ} {k : ℕ} (hk : k≤52) (ha : ∀ j∈xs,k≤j) : k ≤ minRow xs := by
  induction xs with
  | nil => exact hk
  | cons n ns ih =>
    change k ≤ min n (minRow ns)
    exact le_min (ha n (by simp)) (ih fun j hj => ha j (List.mem_cons_of_mem _ hj))

def lower : ℕ → Pins → ℕ
  | 0, P => max 1 (countPacked (compatible P))
  | d+1, P =>
    minRow ((List.range 17).map fun u =>
      if visited P u then 52 else lower d ((u,false)::P) + lower d ((u,true)::P))

def Find (T : List (List ℕ)) : Prop :=
  ∀ (A : ℕ → Bool) (j : ℕ), j<T.length → (node T j).length=2 → Reached T A j →
    question T j<18 ∧ ∀ p<3,
      (A (li (question T j) p / 2) != (li (question T j) p % 2 == 1)) = (fstKid T j == 1)

def ReachAll (T : List (List ℕ)) (P : Pins) (i : ℕ) :=
  ∀ A, Tail A → Agree P A → Reached T A i

theorem reachStep {T : List (List ℕ)} {A : ℕ → Bool} {i : ℕ}
    (h : Reached T A i) (hn : (node T i).length=3) : Reached T A (nextNode T A i) := by
  intro R r s
  exact s i (h R r s) hn

theorem descend {T : List (List ℕ)} (hT : TreeOK T) (i : ℕ) (hi : i<T.length) (A : ℕ → Bool) :
    ∃ j∈routeLeaves T i, Reached T A i → Reached T A j := by
  generalize he : T.length-i=k
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    rcases hT.2.1 i hi with hl|⟨hg,hab,hbc,hc⟩
    · exact ⟨i,routeLeaves_mem.mpr ⟨hi,hl,Route.nil⟩,fun H=>H⟩
    · let t := nextNode T A i
      have e : Edge T i t := by
        unfold t nextNode
        split <;> exact ⟨hi,hg,by simp⟩
      have hh := edge_inc hT e
      obtain ⟨j,hj,hr⟩ := ih (T.length-t) (by omega) t hh.2 rfl
      obtain ⟨hj1,hj2,hj3⟩ := routeLeaves_mem.mp hj
      have H := route_append (Route.snoc Route.nil e) hj3
      exact ⟨j,routeLeaves_mem.mpr ⟨hj1,hj2,H⟩,fun H' => hr (reachStep H' hg)⟩

theorem leafExists {T : List (List ℕ)} (hT : TreeOK T) (i : ℕ) (hi : i<T.length) :
    1 ≤ (routeLeaves T i).card := by
  obtain ⟨_,hm,_⟩ := descend hT i hi (fun _ => false)
  exact Finset.card_pos.mpr ⟨_,hm⟩

theorem leafTag {T : List (List ℕ)} (hF : Find T) (A : ℕ → Bool) (j : ℕ) (hj : j<T.length)
    (hl : (node T j).length=2) (hr : Reached T A j) :
    tag (question T j) (fstKid T j==1) < 36 ∧
      ∀ p<3, A (want (tag (question T j) (fstKid T j==1)) p).1 =
      (want (tag (question T j) (fstKid T j==1)) p).2 := by
  obtain ⟨hc,he⟩ := hF A j hj hl hr
  obtain ⟨hb,hc',he'⟩ := tagInfo (question T j) (fstKid T j==1) hc
  refine ⟨hb,fun p hp => ?_⟩
  unfold want
  rw [hc',he']
  have inv : ∀ a s b : Bool, (a != s) = b → a = (b != s) := by decide +kernel
  exact inv _ _ _ (he p hp)

theorem countLower {T : List (List ℕ)} (hT : TreeOK T) (hF : Find T) (P : Pins)
    (i : ℕ) (hi : i<T.length) (hR : ReachAll T P i) : countHits P≤(routeLeaves T i).card := by
  classical
  have wtn (l : ℕ) (hl : l∈hits P) : ∃ j∈routeLeaves T i, tag (question T j) (fstKid T j==1)=l := by
    have H : l<36 ∧ hit P l=true := by simpa [hits] using hl
    obtain ⟨w,hw,hm⟩ := List.any_eq_true.mp H.2
    have hreach := hR (assignment w) (fun u hu => by simp [assignment,not_lt.mpr hu]) (eqB hm)
    obtain ⟨j,hj,hr⟩ := descend hT i hi (assignment w)
    have hJ := routeLeaves_mem.mp hj
    have htag := leafTag hF (assignment w) j hJ.1 hJ.2.1 (hr hreach)
    exact ⟨j,hj,uniqueTag H.1 hw htag.1 htag.2⟩
  choose f hm he using wtn
  apply Finset.card_le_card_of_injOn (fun l => if h : l∈hits P then f l h else 0)
  · intro a ha
    have H : a∈hits P := ha
    change (if h : a∈hits P then f a h else 0) ∈ routeLeaves T i
    rw [dite_eq_left H]
    exact hm a H
  · intro a ha b hb e
    have HA : a∈hits P := ha
    have HB : b∈hits P := hb
    change (if h : a∈hits P then f a h else 0) = (if h : b∈hits P then f b h else 0) at e
    rw [dite_eq_left HA,dite_eq_left HB] at e
    exact (he a HA).symm.trans ((congrArg (fun j => tag (question T j) (fstKid T j==1)) e).trans (he b HB))

theorem litBound : ∀ c : Fin 18, ∀ p : Fin 3, li c.val p.val / 2 < 17 := by decide +kernel

theorem leafTerminal {T : List (List ℕ)} (hF : Find T) (P : Pins) (i : ℕ) (hi : i<T.length)
    (h2 : (node T i).length=2) (hR : ReachAll T P i) (hV : Valid P) : terminal P = true := by
  obtain ⟨A,hA,hP⟩ := hV
  let l := tag (question T i) (fstKid T i==1)
  have hc := (hF A i hi h2 (hR A hA hP)).1
  have a := leafTag hF A i hi h2 (hR A hA hP)
  refine any_spec.mpr ⟨l,a.1,each_spec.mpr (fun p hp => ?_)⟩
  apply List.contains_iff_mem.mpr
  let u := (want l p).1
  have hu : u<17 := by
    change li (cOf l) p / 2 < 17
    rw [(tagInfo _ _ hc).2.1]
    exact litBound ⟨_,hc⟩ ⟨_,hp⟩
  cases hv : visited P u
  · have fresh := notVisited hv
    let B (x : ℕ) := if x=u then !A x else A x
    have hB : Tail B := fun x hx => by simp [B,show x≠u by omega,hA x hx]
    have hB' : Agree P B := fun e he => by simp [B,fresh e he,hP e he]
    have b := (leafTag hF B i hi h2 (hR B hB hB')).2 p hp
    change B u = (want l p).2 at b
    have e : A u = (want l p).2 := a.2 p hp
    simp [B,e] at b
  · obtain ⟨b,hm⟩ := didVisit hv
    have e : A u=b := hP (u,b) hm
    have eq : b=(want l p).2 := e.symm.trans (a.2 p hp)
    rwa [eq] at hm

def required (l : ℕ) : List (ℕ×Bool) := [want l 0,want l 1,want l 2]

theorem requiredNodup : ∀ l : Fin 36, (required l.val).Nodup := by decide +kernel

theorem terminalSize {P : Pins} (h : terminal P=true) : 3 ≤ P.length := by
  obtain ⟨l,hl,hh⟩ := any_spec.mp h
  have hm (p : ℕ) (hp : p<3) : want l p∈P :=
    List.contains_iff_mem.mp (each_spec.mp hh p hp)
  have hs : (required l).toFinset ⊆ P.toFinset := by
    intro v hv
    apply List.mem_toFinset.mpr
    have H := List.mem_toFinset.mp hv
    simp only [required,List.mem_cons,List.not_mem_nil,or_false] at H
    rcases H with rfl | rfl | rfl
    · exact hm 0 (by decide)
    · exact hm 1 (by decide)
    · exact hm 2 (by decide)
  have hcard := (card_le_card hs).trans (List.toFinset_card_le P)
  rw [List.toFinset_card_of_nodup (requiredNodup ⟨l,hl⟩)] at hcard
  exact hcard

theorem lowerSound {T : List (List ℕ)} (hT : TreeOK T) (hF : Find T) (i : ℕ) (hi : i<T.length)
    (P : Pins) (d : ℕ) (hR : ReachAll T P i) (hV : Valid P)
    (hPB : PinsBounded P) (hLen : P.length + d ≤ 3) :
    lower d P ≤ (routeLeaves T i).card := by
  generalize hk : T.length-i=k
  induction k using Nat.strong_induction_on generalizing i P d with
  | ind k ih =>
    cases d with
    | zero =>
      rw [lower]
      exact max_le (leafExists hT i hi) ((packed_le hPB).trans (countLower hT hF P i hi hR))
    | succ d =>
      obtain h2 | ⟨h3,hlo,hlt,hhi⟩ := hT.2.1 i hi
      · have e := terminalSize (leafTerminal hF P i hi h2 hR hV)
        omega
      let u := question T i
      let l := fstKid T i
      let r := sndKid T i
      change i<l at hlo
      change l<r at hlt
      have hl : l<T.length := lt_trans hlt hhi
      have hr : r<T.length := hhi
      have hS : (routeLeaves T l).card + (routeLeaves T r).card ≤ (routeLeaves T i).card := child_bound hT hi h3
      have useLo (b : ∀ A, Tail A → Agree P A → A u=false) :
          lower (d+1) P≤(routeLeaves T i).card := by
        have reach : ReachAll T P l := by
          intro A hA hP
          have H := reachStep (hR A hA hP) h3
          change Reached T A (if A u then r else l) at H
          rw [b A hA hP] at H
          exact H
        exact (ih (T.length-l) (by omega) l hl P (d+1) reach hV hPB hLen rfl).trans
          ((Nat.le_add_right _ _).trans hS)
      have useHi (b : ∀ A, Tail A → Agree P A → A u=true) :
          lower (d+1) P≤(routeLeaves T i).card := by
        have reach : ReachAll T P r := by
          intro A hA hP
          have H := reachStep (hR A hA hP) h3
          change Reached T A (if A u then r else l) at H
          rw [b A hA hP] at H
          exact H
        exact (ih (T.length-r) (by omega) r hr P (d+1) reach hV hPB hLen rfl).trans
          ((Nat.le_add_left _ _).trans hS)
      by_cases hu : u<17
      · cases hv : visited P u
        · have reachL : ReachAll T ((u,false)::P) l := by
            intro A hA hP
            have H := reachStep (hR A hA (fun e he => hP e (List.mem_cons_of_mem _ he))) h3
            change Reached T A (if A u then r else l) at H
            have e : A u=false := hP (u,false) (by simp)
            rw [e] at H
            exact H
          have reachR : ReachAll T ((u,true)::P) r := by
            intro A hA hP
            have H := reachStep (hR A hA (fun e he => hP e (List.mem_cons_of_mem _ he))) h3
            change Reached T A (if A u then r else l) at H
            have e : A u=true := hP (u,true) (by simp)
            rw [e] at H
            exact H
          have hb (b : Bool) : PinsBounded ((u,b)::P) := by
            intro e he
            rcases List.mem_cons.mp he with rfl|h
            · exact hu
            · exact hPB e h
          have hL (b : Bool) : ((u,b)::P).length+d≤3 := by simp only [List.length_cons]; omega
          have ll := ih (T.length-l) (by omega) l hl ((u,false)::P) d reachL (validExtend hV hu hv false) (hb false) (hL false) rfl
          have rr := ih (T.length-r) (by omega) r hr ((u,true)::P) d reachR (validExtend hV hu hv true) (hb true) (hL true) rfl
          rw [lower]
          apply le_trans (rowLe ?_) ((Nat.add_le_add ll rr).trans hS)
          apply List.mem_map.mpr
          exact ⟨u,List.mem_range.mpr hu,by simp [hv]⟩
        · obtain ⟨b,hb⟩ := didVisit hv
          cases b
          · exact useLo fun A _ hP => hP _ hb
          · exact useHi fun A _ hP => hP _ hb
      · exact useLo fun A hA _ => hA u (by omega)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checkRoot0 : 52 ≤ lower 2 [(0,false)] + lower 2 [(0,true)] := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checkRoot1 : 52 ≤ lower 2 [(1,false)] + lower 2 [(1,true)] := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checkRoot2 : 52 ≤ lower 2 [(2,false)] + lower 2 [(2,true)] := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checkRoot3 : 52 ≤ lower 2 [(3,false)] + lower 2 [(3,true)] := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checkRoot4 : 52 ≤ lower 2 [(4,false)] + lower 2 [(4,true)] := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checkRoot5 : 52 ≤ lower 2 [(5,false)] + lower 2 [(5,true)] := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checkRoot6 : 52 ≤ lower 2 [(6,false)] + lower 2 [(6,true)] := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checkRoot7 : 52 ≤ lower 2 [(7,false)] + lower 2 [(7,true)] := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checkRoot8 : 52 ≤ lower 2 [(8,false)] + lower 2 [(8,true)] := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checkRoot9 : 52 ≤ lower 2 [(9,false)] + lower 2 [(9,true)] := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checkRoot10 : 52 ≤ lower 2 [(10,false)] + lower 2 [(10,true)] := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checkRoot11 : 52 ≤ lower 2 [(11,false)] + lower 2 [(11,true)] := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checkRoot12 : 52 ≤ lower 2 [(12,false)] + lower 2 [(12,true)] := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checkRoot13 : 52 ≤ lower 2 [(13,false)] + lower 2 [(13,true)] := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checkRoot14 : 52 ≤ lower 2 [(14,false)] + lower 2 [(14,true)] := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checkRoot15 : 52 ≤ lower 2 [(15,false)] + lower 2 [(15,true)] := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checkRoot16 : 52 ≤ lower 2 [(16,false)] + lower 2 [(16,true)] := by decide +kernel

theorem rootChecks (u : ℕ) (hu : u<17) :
    52 ≤ lower 2 [(u,false)] + lower 2 [(u,true)] := by
  interval_cases u
  · exact checkRoot0
  · exact checkRoot1
  · exact checkRoot2
  · exact checkRoot3
  · exact checkRoot4
  · exact checkRoot5
  · exact checkRoot6
  · exact checkRoot7
  · exact checkRoot8
  · exact checkRoot9
  · exact checkRoot10
  · exact checkRoot11
  · exact checkRoot12
  · exact checkRoot13
  · exact checkRoot14
  · exact checkRoot15
  · exact checkRoot16

theorem rootLower : 52 ≤ lower 3 [] := by
  rw [lower]
  apply rowGe (by decide)
  intro k hk
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hk
  have h := rootChecks u (List.mem_range.mp hu)
  simpa [visited] using h

theorem triplets : ∀ c : Fin 18, (C.getD c.val []).length=3 := by decide +kernel

theorem boundedLeaves (T : List (List ℕ)) (hT : TreeOK T) (hF : Find T) :
    52 ≤ ((range T.length).filter (fun i => (node T i).length=2)).card := by
  have h := lowerSound hT hF 0 hT.1 [] 3
    (fun _ _ _ _ r _ => r)
    ⟨fun _ => false,fun _ _ => rfl,fun e he => by simp at he⟩
    (fun e he => by simp at he) (by decide)
  apply (rootLower.trans h).trans
  apply card_le_card
  intro i hi
  have hh := routeLeaves_mem.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr hh.1, hh.2.1⟩

end PEqualNP.Outside.L_lib_30712_aux

theorem PEqualNP.Outside.L_lib_30712 :
    ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 4], [6, 8, 10], [13, 14, 8], [13, 16, 19], [13, 21, 23], [16, 5, 24], [27, 11, 15], [4, 16, 7], [29, 18, 1], [24, 30, 22], [25, 15, 3], [31, 22, 24], [19, 15, 17], [8, 12, 5], [27, 9, 32], [1, 21, 28], [32, 11, 26], [20, 15, 13]] →
  ∃ T : List (List ℕ),
  let leafs : ℕ := ((Finset.range T.length).filter (fun i => (T.getD i []).length = 2)).card
  let nx : (ℕ → Bool) → ℕ → ℕ := fun A i =>
    if A ((T.getD i []).getD 0 0) then (T.getD i []).getD 2 0 else (T.getD i []).getD 1 0
  let tree : Prop := 0 < T.length ∧
    (∀ i : ℕ, i < T.length → ((T.getD i []).length = 2 ∨ ((T.getD i []).length = 3 ∧ i < (T.getD i []).getD 1 0 ∧
       (T.getD i []).getD 1 0 < (T.getD i []).getD 2 0 ∧ (T.getD i []).getD 2 0 < T.length))) ∧
    (∀ i j : ℕ, i < j → j < T.length → (T.getD i []).length = 3 → (T.getD j []).length = 3 →
       ((T.getD i []).getD 1 0 ≠ (T.getD j []).getD 1 0 ∧ (T.getD i []).getD 1 0 ≠ (T.getD j []).getD 2 0 ∧
        (T.getD i []).getD 2 0 ≠ (T.getD j []).getD 1 0 ∧ (T.getD i []).getD 2 0 ≠ (T.getD j []).getD 2 0))
  let finds : Prop := ∀ (A : ℕ → Bool) (i : ℕ), i < T.length → (T.getD i []).length = 2 →
      (∀ R : ℕ → Prop, R 0 → (∀ j : ℕ, R j → (T.getD j []).length = 3 → R (nx A j)) → R i) →
      ((T.getD i []).getD 0 0 < Cl.length ∧
       ∀ p : ℕ, p < (Cl.getD ((T.getD i []).getD 0 0) []).length →
         (A ((Cl.getD ((T.getD i []).getD 0 0) []).getD p 0 / 2) != ((Cl.getD ((T.getD i []).getD 0 0) []).getD p 0 % 2 == 1)) =
           ((T.getD i []).getD 1 0 == 1))
  tree ∧ finds ∧ leafs ≤ 51) := by
  intro h
  open PEqualNP.Outside.L_lib_30712_aux in
  obtain ⟨T,hT,hF,hL⟩ := h C rfl
  open PEqualNP.Outside.L_lib_30712_aux in
  have find : Find T := by
    intro A j hj hl hr
    obtain ⟨hc,he⟩ := hF A j hj hl hr
    refine ⟨hc,fun p hp => he p ?_⟩
    change p < (C.getD (question T j) []).length
    rw [show (C.getD (question T j) []).length = 3 from triplets ⟨_,hc⟩]
    exact hp
  open PEqualNP.Outside.L_lib_30712_aux in
  exact (show ¬ 52 ≤ 51 by decide) ((boundedLeaves T hT find).trans hL)
