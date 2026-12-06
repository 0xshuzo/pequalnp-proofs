import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic
import Mathlib.Data.Fintype.EquivFin

namespace PEqualNP.Outside.L_lib_3144_aux

namespace Protocol

abbrev Edge (n : Nat) := {e : Fin n × Fin n // e.1 < e.2}

def edgeConstraint {n : Nat} (c : Fin n → Fin 3) (e : Edge n) : Prop :=
  c e.val.1 ≠ c e.val.2

def colorable {n : Nat} (A B : Finset (Edge n)) (pub x y : Edge n → Bool) : Prop :=
  ∃ c : Fin n → Fin 3, ∀ e : Edge n,
    (if e ∈ A then x e else if e ∈ B then y e else pub e) = true ∨ edgeConstraint c e

def oneBit {n : Nat} (A B : Finset (Edge n)) : Prop :=
  ∀ pub : Edge n → Bool, ∃ send : (Edge n → Bool) → Bool,
    ∃ recv : Bool → (Edge n → Bool) → Bool, ∀ x y : Edge n → Bool,
      recv (send x) y = true ↔ colorable A B pub x y

def triangle {n : Nat} (S : Finset (Edge n)) : Prop :=
  ∃ u v w : Fin n, u < v ∧ v < w ∧ ∀ e ∈ S,
    e.val = (u,v) ∨ e.val = (u,w) ∨ e.val = (v,w)

theorem privateExt {n : Nat} {A B : Finset (Edge n)} {pub x x' y y' : Edge n → Bool}
    (ax : ∀ e ∈ A, x e = x' e) (by' : ∀ e ∈ B, y e = y' e) :
    colorable A B pub x y ↔ colorable A B pub x' y' := by
  unfold colorable
  apply exists_congr
  intro c
  apply forall_congr'
  intro e
  by_cases a : e ∈ A
  · simp [a,ax e a]
  · by_cases b : e ∈ B
    · simp [a,b,by' e b]
    · simp [a,b]

theorem atMostOne {n : Nat} {A B : Finset (Edge n)} (h : A.card ≤ 1) : oneBit A B := by
  classical
  intro pub
  by_cases empty : A = ∅
  · refine ⟨fun _ => false,fun _ y => decide (colorable A B pub (fun _ => false) y),fun x y => ?_⟩
    rw [decide_eq_true_eq]
    exact privateExt (fun e he => by simp [empty] at he) (fun _ _ => rfl)
  · have eq : A.card = 1 := by
      have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      omega
    obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp eq
    refine ⟨fun x => x e,fun z y => decide (colorable {e} B pub (fun _ => z) y),fun x y => ?_⟩
    rw [decide_eq_true_eq]
    exact privateExt (fun f hf => by rw [Finset.mem_singleton.mp hf]) (fun _ _ => rfl)

theorem bobEmpty {n : Nat} (A : Finset (Edge n)) : oneBit A ∅ := by
  classical
  intro pub
  refine ⟨fun x => decide (colorable A ∅ pub x (fun _ => false)),fun z _ => z,fun x y => ?_⟩
  rw [decide_eq_true_eq]
  exact privateExt (fun _ _ => rfl) (fun _ hy => (Finset.notMem_empty _ hy).elim)

def feasible {α : Type*} (base p q r : α → Prop) (a b d : Bool) : Prop :=
  ∃ c, base c ∧ (a = true ∨ p c) ∧ (b = true ∨ q c) ∧ (d = true ∨ r c)

theorem triangularProtocol {α : Type*} (base p q r : α → Prop)
    (same : ∀ c, ¬ r c → (p c ↔ q c)) :
    ∃ send : Bool → Bool → Bool, ∃ recv : Bool → Bool → Bool, ∀ a b d,
      recv (send a b) d = true ↔ feasible base p q r a b d := by
  classical
  let good := feasible base p q r
  have relaxA {a b d} : good a b d → good true true d := by
    rintro ⟨c,h,_,_,hd⟩
    exact ⟨c,h,Or.inl rfl,Or.inl rfl,hd⟩
  have relaxB {a b} : good a b false → good a b true := by
    rintro ⟨c,h,ha,hb,_⟩
    exact ⟨c,h,ha,hb,Or.inl rfl⟩
  by_cases permissive : good true true false
  · by_cases strict : good false false true
    · have lo (a b : Bool) : good a b true := by
        obtain ⟨c,h,ha,hb,hd⟩ := strict
        exact ⟨c,h,Or.inr (ha.resolve_left Bool.false_ne_true),Or.inr (hb.resolve_left Bool.false_ne_true),hd⟩
      refine ⟨fun a b => decide (good a b false), (· || ·), fun a b d => ?_⟩
      cases d
      · simp [good]
      · simpa [good] using lo a b
    · have hi (a b : Bool) (h : good a b true) : good a b false := by
        by_cases both : a = true ∧ b = true
        · rcases both with ⟨rfl,rfl⟩
          exact permissive
        · obtain ⟨c,basec,first,second,_⟩ := h
          have rc : r c := by
            by_contra no
            have common := same c no
            have pc : p c := by
              rcases first with ha|hp
              · exact common.mpr (second.resolve_left (fun hb => both ⟨ha,hb⟩))
              · exact hp
            exact strict ⟨c,basec,Or.inr pc,Or.inr (common.mp pc),Or.inl rfl⟩
          exact ⟨c,basec,first,second,Or.inr rc⟩
      refine ⟨fun a b => decide (good a b true),fun z _ => z,fun a b d => ?_⟩
      cases d
      · exact decide_eq_true_iff.trans ⟨hi a b,relaxB⟩
      · exact decide_eq_true_iff
  · refine ⟨fun a b => decide (good a b true),(· && ·),fun a b d => ?_⟩
    cases d
    · simp only [Bool.and_false,Bool.false_eq_true,false_iff]
      exact fun h => permissive (relaxA h)
    · simp [good]

theorem symmetricTriangle {n : Nat} {a b d : Edge n} (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (tri : triangle {a,b,d}) (c : Fin n → Fin 3) (no : ¬edgeConstraint c d) :
    edgeConstraint c a ↔ edgeConstraint c b := by
  obtain ⟨u,v,w,uv,vw,loc⟩ := tri
  have i := loc a (by simp)
  have j := loc b (by simp)
  have k := loc d (by simp)
  have ab' : a.val ≠ b.val := fun eq => ab (Subtype.ext eq)
  have ad' : a.val ≠ d.val := fun eq => ad (Subtype.ext eq)
  have bd' : b.val ≠ d.val := fun eq => bd (Subtype.ext eq)
  unfold edgeConstraint at no ⊢
  rcases i with i|i|i <;> rcases j with j|j|j <;> rcases k with k|k|k <;>
    rw [i,j] <;> rw [k] at no <;> simp [i,j,k] at ab' ad' bd' <;> push_neg at no <;> rw [no] <;> exact ne_comm

theorem factorColorable {n : Nat} (a b d : Edge n) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (pub x y : Edge n → Bool) :
    colorable {a,b} {d} pub x y ↔
      feasible (fun c => ∀ e ∉ ({a,b,d} : Finset (Edge n)), pub e = true ∨ edgeConstraint c e)
        (fun c => edgeConstraint c a) (fun c => edgeConstraint c b) (fun c => edgeConstraint c d)
        (x a) (x b) (y d) := by
  classical
  unfold colorable feasible
  apply exists_congr
  intro c
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro e he
      have all := h e
      simp [Finset.mem_insert,Finset.mem_singleton] at he
      simpa [he.1,he.2.1,he.2.2] using all
    · simpa using h a
    · simpa using h b
    · simpa [Ne.symm ad,Ne.symm bd] using h d
  · rintro ⟨bg,fa,fb,fd⟩ e
    rcases eq_or_ne e a with rfl|ea
    · simpa using fa
    rcases eq_or_ne e b with rfl|eb
    · simpa using fb
    rcases eq_or_ne e d with rfl|ed
    · simpa [ea,eb] using fd
    · simpa [ea,eb,ed] using bg e (by simp [ea,eb,ed])

theorem triangleSuffices {n : Nat} {A B : Finset (Edge n)} (disj : Disjoint A B)
    (a2 : A.card = 2) (b1 : B.card = 1) (tri : triangle (A ∪ B)) : oneBit A B := by
  classical
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp a2
  obtain ⟨d,rfl⟩ := Finset.card_eq_one.mp b1
  have ad : a ≠ d := fun eq =>
    Finset.disjoint_left.mp disj (show a ∈ ({a,b} : Finset (Edge n)) by simp)
      (show a ∈ ({d} : Finset (Edge n)) by simp [eq])
  have bd : b ≠ d := fun eq =>
    Finset.disjoint_left.mp disj (show b ∈ ({a,b} : Finset (Edge n)) by simp)
      (show b ∈ ({d} : Finset (Edge n)) by simp [eq])
  have tri' : triangle {a,b,d} := by
    have es : ({a,b} ∪ {d} : Finset (Edge n)) = {a,b,d} := by ext e; simp [or_assoc]
    rwa [← es]
  intro pub
  let base (c : Fin n → Fin 3) := ∀ e ∉ ({a,b,d} : Finset (Edge n)), pub e = true ∨ edgeConstraint c e
  obtain ⟨send,recv,protocol⟩ :=
    triangularProtocol base (fun c => edgeConstraint c a) (fun c => edgeConstraint c b)
      (fun c => edgeConstraint c d) (symmetricTriangle ab ad bd tri')
  refine ⟨fun x => send (x a) (x b), fun z y => recv z (y d), fun x y => ?_⟩
  exact (protocol _ _ _).trans (factorColorable a b d ab ad bd pub x y).symm

end Protocol

namespace Geometry

open Protocol

def ends {n : Nat} (e : Edge n) : Finset (Fin n) := {e.val.1,e.val.2}

theorem endsInj {n : Nat} : Function.Injective (@ends n) := by
  intro a b eq
  have p := (show a.val.1 ∈ ends b by rw [← eq]; simp [ends])
  have q := (show a.val.2 ∈ ends b by rw [← eq]; simp [ends])
  have ha := a.property
  have hb := b.property
  simp only [ends,Finset.mem_insert,Finset.mem_singleton] at p q
  apply Subtype.ext
  apply Prod.ext
  · rcases p with p|p <;> rcases q with q|q <;> omega
  · rcases p with p|p <;> rcases q with q|q <;> omega

theorem sortedTriangle {n : Nat} {S : Finset (Edge n)} {u v w : Fin n} (uv : u < v) (vw : v < w)
    (inside : ∀ e ∈ S, ends e ⊆ {u,v,w}) : triangle S := by
  refine ⟨u,v,w,uv,vw,fun e he => ?_⟩
  have p := inside e he (show e.val.1 ∈ ends e by simp [ends])
  have q := inside e he (show e.val.2 ∈ ends e by simp [ends])
  have ord := e.property
  simp only [Finset.mem_insert,Finset.mem_singleton] at p q
  rcases p with p|p|p <;> rcases q with q|q|q <;>
    first | omega | exact Or.inl (Prod.ext p q) |
      exact Or.inr (Or.inl (Prod.ext p q)) | exact Or.inr (Or.inr (Prod.ext p q))

theorem triangleOfNodes {n : Nat} {S : Finset (Edge n)} {u v w : Fin n}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (inside : ∀ e ∈ S, ends e ⊆ {u,v,w}) : triangle S := by
  have perm {a b c : Fin n} (p : ({a,b,c} : Finset (Fin n)) = {u,v,w})
      (ab : a < b) (bc : b < c) : triangle S :=
    sortedTriangle ab bc (fun e he => p.symm ▸ inside e he)
  rcases lt_or_gt_of_ne uv with huv|hvu <;> rcases lt_or_gt_of_ne uw with huw|hwu <;>
    rcases lt_or_gt_of_ne vw with hvw|hwv
  all_goals
    first
    | exact perm rfl huv hvw
    | exact perm (by ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto) huw hwv
    | exact perm (by ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto) hwu huv
    | exact perm (by ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto) hvu huw
    | exact perm (by ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto) hvw hwu
    | exact perm (by ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto) hwv hvu
    | exfalso; omega

theorem endsTriangle {n : Nat} {a b d : Edge n} (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (tri : triangle {a,b,d}) : ends d = (ends a \ ends b) ∪ (ends b \ ends a) := by
  obtain ⟨u,v,w,uv,vw,loc⟩ := tri
  have aa := loc a (by simp)
  have bb := loc b (by simp)
  have dd := loc d (by simp)
  have ab' : a.val ≠ b.val := fun eq => ab (Subtype.ext eq)
  have ad' : a.val ≠ d.val := fun eq => ad (Subtype.ext eq)
  have bd' : b.val ≠ d.val := fun eq => bd (Subtype.ext eq)
  have uv' := ne_of_lt uv
  have vw' := ne_of_lt vw
  have uw' := ne_of_lt (uv.trans vw)
  ext x
  unfold ends
  rcases aa with p|p|p <;> rcases bb with q|q|q <;> rcases dd with r|r|r <;>
    simp [p,q,r] at ab' ad' bd' <;>
    simp only [p,q,r,Finset.mem_union,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton] <;>
    omega

theorem closeUnique {n : Nat} {a b d e : Edge n}
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) (ae : a ≠ e) (be : b ≠ e)
    (h : triangle {a,b,d}) (k : triangle {a,b,e}) : d = e :=
  endsInj ((endsTriangle ab ad bd h).trans (endsTriangle ab ae be k).symm)

theorem trichotomy {n : Nat} {A B : Finset (Edge n)} (dj : Disjoint A B)
    (every : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ d ∈ B, triangle {a,b,d}) :
    A.card ≤ 1 ∨ B = ∅ ∨ A.card = 2 ∧ B.card = 1 ∧ triangle (A ∪ B) := by
  classical
  by_cases small : A.card ≤ 1
  · exact Or.inl small
  by_cases empty : B = ∅
  · exact Or.inr (Or.inl empty)
  obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  have cross {e f} (he : e ∈ A) (hf : f ∈ B) : e ≠ f :=
    fun h => Finset.disjoint_left.mp dj he (h ▸ hf)
  have t := every a ha b hb ab d hd
  have eqB : B = {d} := by
    ext e
    simp only [Finset.mem_singleton]
    constructor
    · intro he
      exact (closeUnique ab (cross ha hd) (cross hb hd) (cross ha he) (cross hb he)
        t (every a ha b hb ab e he)).symm
    · rintro rfl
      exact hd
  have eqA : A = {a,b} := by
    ext e
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro he
      by_cases ae : a = e
      · exact Or.inl ae.symm
      have t1 : triangle {a,d,b} := by
        have swap : ({a,d,b} : Finset (Edge n)) = {a,b,d} := by
          ext f
          simp only [Finset.mem_insert,Finset.mem_singleton]
          tauto
        exact swap ▸ t
      have t2 : triangle {a,d,e} := by
        have swap : ({a,d,e} : Finset (Edge n)) = {a,e,d} := by
          ext f
          simp only [Finset.mem_insert,Finset.mem_singleton]
          tauto
        exact swap ▸ every a ha e he ae d hd
      exact Or.inr ((closeUnique (cross ha hd) ab (cross hb hd).symm ae (cross he hd).symm t1 t2).symm)
    · rintro (rfl|rfl)
      · exact ha
      · exact hb
  have es : ({a,b} ∪ {d} : Finset (Edge n)) = {a,b,d} := by ext e; simp [or_assoc]
  exact Or.inr (Or.inr ⟨by simp [eqA,ab],by simp [eqB],by simpa [eqA,eqB,es] using t⟩)

def collapse {n : Nat} (a : Edge n) (v : Fin n) : Fin n :=
  if v = a.val.2 then a.val.1 else v

theorem collapseCollision {n : Nat} (a : Edge n) {u v : Fin n}
    (eq : collapse a u = collapse a v) (ne : u ≠ v) :
    (u = a.val.1 ∧ v = a.val.2) ∨ (u = a.val.2 ∧ v = a.val.1) := by
  by_cases hu : u = a.val.2 <;> by_cases hv : v = a.val.2 <;> simp only [collapse,hu,hv,ite_true,ite_false] at eq
  · exact (ne (hu.trans hv.symm)).elim
  · exact Or.inr ⟨hu,eq.symm⟩
  · exact Or.inl ⟨eq,hv⟩
  · exact (ne eq).elim

theorem collapseEdgeDistinct {n : Nat} {a e : Edge n} (ne : e ≠ a) :
    collapse a e.val.1 ≠ collapse a e.val.2 := by
  intro eq
  have he := e.property
  have ha := a.property
  rcases collapseCollision a eq (ne_of_lt he) with ⟨p,q⟩|⟨p,q⟩
  · exact ne (Subtype.ext (Prod.ext p q))
  · omega

theorem matchedTriangle {n : Nat} {a b d : Edge n} {p q r s : Fin n}
    (ab : a ≠ b) (bd : b ≠ d)
    (hb : ends b = {p,q}) (hd : ends d = {r,s})
    (pr : collapse a p = collapse a r) (qs : collapse a q = collapse a s) :
    triangle {a,b,d} := by
  have hpq : p ≠ q := by
    intro he
    have x : b.val.1 = q := by
      have x : b.val.1 ∈ ends b := by simp [ends]
      simpa [hb,he] using x
    have y : b.val.2 = q := by
      have y : b.val.2 ∈ ends b := by simp [ends]
      simpa [hb,he] using y
    exact (ne_of_lt b.property) (x.trans y.symm)
  have hne : ¬ (p = r ∧ q = s) := by
    rintro ⟨rfl,rfl⟩
    exact bd (endsInj (hb.trans hd.symm))
  have bothEndpoints {x y : Fin n} (hx : x ∈ ends a) (hy : y ∈ ends a) (hne : x ≠ y) :
      ({x,y} : Finset (Fin n)) = ends a := by
    simp only [ends,Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp_all [ends,Finset.pair_comm]
  have uniqueShared {x y z : Fin n} (eq : collapse a y = collapse a z) (ne : y ≠ z)
      (B : ends b = {x,y}) (D : ends d = {x,z}) : triangle {a,b,d} := by
    have hz : ({y,z} : Finset (Fin n)) = ends a := by
      rcases collapseCollision a eq ne with ⟨h,k⟩|⟨h,k⟩ <;> simp [h,k,ends,Finset.pair_comm]
    have out : x ∉ ends a := by
      intro hx
      have hy : y ∈ ends a := by rw [← hz]; simp
      have xy : x ≠ y := by
        intro he
        have m : b.val.1 ∈ ends b := by simp [ends]
        have l : b.val.2 ∈ ends b := by simp [ends]
        rw [B,he] at m l
        simp only [Finset.mem_insert,Finset.mem_singleton,or_self] at m l
        exact (ne_of_lt b.property) (m.trans l.symm)
      exact ab (endsInj ((bothEndpoints hx hy xy).symm.trans B.symm))
    have nx : a.val.1 ≠ x := fun eq => out (by simp [ends,eq])
    have ny : a.val.2 ≠ x := fun eq => out (by simp [ends,eq])
    apply triangleOfNodes (ne_of_lt a.property) nx ny
    have aa : ends a ⊆ {a.val.1,a.val.2,x} := by
      intro v hv
      simp only [ends,Finset.mem_insert,Finset.mem_singleton] at hv ⊢
      tauto
    intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact aa
    · rw [B]
      intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl
      · simp
      · exact aa (by rw [← hz]; simp)
    · rw [D]
      intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl
      · simp
      · exact aa (by rw [← hz]; simp)
  by_cases h : p = r
  · subst r
    exact uniqueShared qs (fun eq => hne ⟨rfl,eq⟩) hb hd
  by_cases k : q = s
  · subst s
    exact uniqueShared pr h (by simpa [Finset.pair_comm] using hb) (by simpa [Finset.pair_comm] using hd)
  · have hp : p ∈ ends a := by
      rcases collapseCollision a pr h with ⟨e,_⟩|⟨e,_⟩ <;> simp [ends,e]
    have hq : q ∈ ends a := by
      rcases collapseCollision a qs k with ⟨e,_⟩|⟨e,_⟩ <;> simp [ends,e]
    exact (ab (endsInj ((bothEndpoints hp hq hpq).symm.trans hb.symm))).elim

def images {n : Nat} (a e : Edge n) : Finset (Fin n) := {collapse a e.val.1,collapse a e.val.2}

theorem labelExists {n : Nat} {a b d : Edge n} (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (nontri : ¬ triangle {a,b,d}) :
    ∃ label : Fin n → Fin 3, label a.val.1 = label a.val.2 ∧
      ({label b.val.1,label b.val.2} : Finset (Fin 3)) = {0,1} ∧
      ({label d.val.1,label d.val.2} : Finset (Fin 3)) = {0,2} := by
  classical
  have db : collapse a b.val.1 ≠ collapse a b.val.2 := collapseEdgeDistinct ab.symm
  have dd : collapse a d.val.1 ≠ collapse a d.val.2 := collapseEdgeDistinct ad.symm
  have ne : images a b ≠ images a d := by
    intro eq
    have l : collapse a b.val.1 ∈ images a d := by rw [← eq]; simp [images]
    have r : collapse a b.val.2 ∈ images a d := by rw [← eq]; simp [images]
    simp only [images,Finset.mem_insert,Finset.mem_singleton] at l r
    rcases l with l|l <;> rcases r with r|r
    · exact (db (l.trans r.symm)).elim
    · exact nontri (matchedTriangle ab bd rfl rfl l r)
    · exact nontri (matchedTriangle ab bd rfl (Finset.pair_comm _ _) l r)
    · exact db (l.trans r.symm)
  have cb : (images a b).card = 2 := by simp [images,db]
  have cd : (images a d).card = 2 := by simp [images,dd]
  have existsDiff (X Y : Finset (Fin n)) (cards : X.card = Y.card) (diff : X ≠ Y) :
      ∃ x, x ∈ X ∧ x ∉ Y := by
    by_contra! none
    exact diff (Finset.eq_of_subset_of_card_le none cards.ge)
  obtain ⟨x,hxb,hxd⟩ := existsDiff _ _ (cb.trans cd.symm) ne
  obtain ⟨y,hyd,hyb⟩ := existsDiff _ _ (cd.trans cb.symm) ne.symm
  let label (v : Fin n) : Fin 3 := if collapse a v = x then 1 else if collapse a v = y then 2 else 0
  have nx : x ≠ y := fun e => hxd (e ▸ hyd)
  have b1 : collapse a b.val.1 ≠ y := fun e => hyb (by simp [images,← e])
  have b2 : collapse a b.val.2 ≠ y := fun e => hyb (by simp [images,← e])
  have d1 : collapse a d.val.1 ≠ x := fun e => hxd (by simp [images,← e])
  have d2 : collapse a d.val.2 ≠ x := fun e => hxd (by simp [images,← e])
  refine ⟨label,?_,?_,?_⟩
  · simp [label,collapse,ne_of_lt a.property]
  · simp only [images,Finset.mem_insert,Finset.mem_singleton] at hxb
    rcases hxb with hx|hx
    · subst x
      simp [label,b2,db.symm,Finset.pair_comm]
    · subst x
      simp [label,b1,db]
  · simp only [images,Finset.mem_insert,Finset.mem_singleton] at hyd
    rcases hyd with hy|hy
    · subst y
      simp [label,d1,d2,dd.symm,Finset.pair_comm]
    · subst y
      simp [label,d1,d2,dd]

end Geometry

namespace Gadget

open Protocol Geometry

abbrev Aux (X : Type) := Fin 4 ⊕ (X × Bool)
abbrev Vertex (X : Type) := X ⊕ Aux X

def original {X : Type} (x : X) : Vertex X := .inl x
def anchor {X : Type} (k : Fin 4) : Vertex X := .inr (.inl k)
def helper {X : Type} (x : X) (b : Bool) : Vertex X := .inr (.inr (x,b))

def place (t : Fin 3) : Fin 4 := t.castLE (by decide)

inductive Constraint {X : Type} (label : X → Fin 3) : Vertex X → Vertex X → Prop
  | first : Constraint label (anchor 1) (anchor 2)
  | second : Constraint label (anchor 1) (anchor 3)
  | third : Constraint label (anchor 2) (anchor 3)
  | switch : Constraint label (anchor 0) (anchor 3)
  | helpers (x : X) : Constraint label (helper x false) (helper x true)
  | fromOriginal (x : X) (b : Bool) : Constraint label (original x) (helper x b)
  | fromAnchor (x : X) (b : Bool) : Constraint label (anchor (place (label x))) (helper x b)

theorem distinctEnds {X : Type} {label : X → Fin 3} {u v : Vertex X}
    (edge : Constraint label u v) : u ≠ v := by
  cases edge <;> simp [original,anchor,helper] <;> decide

def Valid {X : Type} (label : X → Fin 3) (c : Vertex X → Fin 3) :=
  ∀ u v, Constraint label u v → c u ≠ c v

theorem twoOthers : ∀ a b x y : Fin 3, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by decide

theorem forcedColor {X : Type} {label : X → Fin 3} {c : Vertex X → Fin 3} (h : Valid label c) (x : X) :
    c (original x) = c (anchor (place (label x))) :=
  twoOthers _ _ _ _ (h _ _ (.helpers x))
    (h _ _ (.fromOriginal x false)) (h _ _ (.fromOriginal x true))
    (h _ _ (.fromAnchor x false)) (h _ _ (.fromAnchor x true))

theorem switchChoices : ∀ p q r s : Fin 3, p ≠ q → p ≠ r → q ≠ r → s ≠ r → s = p ∨ s = q := by decide

theorem forcedSwitch {X : Type} {label : X → Fin 3} {c : Vertex X → Fin 3} (h : Valid label c) :
    c (anchor 0) = c (anchor 1) ∨ c (anchor 0) = c (anchor 2) :=
  switchChoices _ _ _ _ (h _ _ .first) (h _ _ .second) (h _ _ .third) (h _ _ .switch)

def anchorColor (s : Fin 3) (k : Fin 4) : Fin 3 := ![s,0,1,2] k

def gadgetColor {X : Type} (label : X → Fin 3) (s : Fin 3) : Vertex X → Fin 3 :=
  fun i => match i with
  | .inl x => anchorColor s (place (label x))
  | .inr (.inl a) => anchorColor s a
  | .inr (.inr (x,b)) => anchorColor s (place (label x)) + if b then 2 else 1

theorem helperDiff : ∀ a : Fin 3, a + 1 ≠ a + 2 := by decide
theorem helperAvoid : ∀ (a : Fin 3) (b : Bool), a ≠ a + (if b then 2 else 1) := by decide

theorem witnessValid {X : Type} (label : X → Fin 3) (s : Fin 3) (hs : s ≠ 2) :
    Valid label (gadgetColor label s) := by
  intro u v edge
  cases edge
  · exact (by decide : (0 : Fin 3) ≠ 1)
  · exact (by decide : (0 : Fin 3) ≠ 2)
  · exact (by decide : (1 : Fin 3) ≠ 2)
  · exact hs
  · exact helperDiff _
  · exact helperAvoid _ _
  · exact helperAvoid _ _

theorem extendColor {X Y : Type} (embed : X ↪ Y) (c : X → Fin 3) :
    ∃ C : Y → Fin 3, ∀ x, C (embed x) = c x := by
  classical
  let C (y : Y) := if h : ∃ x, embed x = y then c (Classical.choose h) else 0
  refine ⟨C,fun x => ?_⟩
  have h : ∃ z, embed z = embed x := ⟨x,rfl⟩
  have eq : Classical.choose h = x := embed.injective (Classical.choose_spec h)
  simp [C,h,eq]

theorem freshEmbedding {n : Nat} (size : 22 ≤ n) (J : Finset (Fin n)) (few : J.card ≤ 6) :
    ∃ g : Vertex (↑J : Type) ↪ Fin n, (∀ x, g (original x) = x.val) ∧
      ∀ e, g (.inr e) ∉ J := by
  classical
  have hc : Fintype.card (Aux (↑J : Type)) ≤ Jᶜ.card := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe,
      Finset.card_compl,Fintype.card_fin]
    omega
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset hc
  have dis (x : (↑J : Type)) (k : Aux (↑J : Type)) : x.val ≠ f k := by
    intro eq
    exact (Finset.mem_compl.mp (hf ⟨k,rfl⟩)) (eq ▸ x.property)
  let func : Vertex (↑J : Type) → Fin n := Sum.elim Subtype.val f
  refine ⟨⟨func,?_⟩,fun _ => rfl,fun e => Finset.mem_compl.mp (hf ⟨e,rfl⟩)⟩
  rintro (x|x) (y|y) eq
  · exact congrArg Sum.inl (Subtype.ext eq)
  · exact False.elim (dis x y eq)
  · exact False.elim (dis y x eq.symm)
  · exact congrArg Sum.inr (f.injective eq)

def onPair {n : Nat} (u v : Fin n) (e : Edge n) : Prop :=
  e.val = (u,v) ∨ e.val = (v,u)

theorem pairEdge {n : Nat} {u v : Fin n} (h : u ≠ v) : ∃ e : Edge n, onPair u v e := by
  rcases lt_or_gt_of_ne h with le|le
  · exact ⟨⟨(u,v),le⟩,Or.inl rfl⟩
  · exact ⟨⟨(v,u),le⟩,Or.inr rfl⟩

theorem pairConstraint {n : Nat} {u v : Fin n} {e : Edge n} {c : Fin n → Fin 3}
    (h : onPair u v e) : edgeConstraint c e ↔ c u ≠ c v := by
  rcases h with p|p <;> simp [edgeConstraint,p,ne_comm]

def backgroundEdge {X : Type} {n : Nat} (g : Vertex X ↪ Fin n) (label : X → Fin 3)
    (e : Edge n) : Prop :=
  ∃ u v, Constraint label u v ∧ onPair (g u) (g v) e

theorem noPrivateOverlap {n : Nat} {J : Finset (Fin n)} (g : Vertex (↑J : Type) ↪ Fin n)
    (fresh : ∀ k, g (.inr k) ∉ J) (label : (↑J : Type) → Fin 3)
    (e : Edge n) (h : ends e ⊆ J) : ¬backgroundEdge g label e := by
  rintro ⟨u,v,edge,pair⟩
  have mem : g v ∈ ends e := by
    rcases pair with p|p <;> simp [ends,p]
  cases edge <;> exact fresh _ (h mem)

def backgroundValid {X : Type} {n : Nat} (g : Vertex X ↪ Fin n) (label : X → Fin 3)
    (c : Fin n → Fin 3) : Prop := ∀ e, backgroundEdge g label e → edgeConstraint c e

theorem baseIff {X : Type} {n : Nat} (g : Vertex X ↪ Fin n) (label : X → Fin 3) (c : Fin n → Fin 3) :
    backgroundValid g label c ↔ Valid label (c ∘ g) := by
  constructor
  · intro bg u v edge
    obtain ⟨e,h⟩ := pairEdge (fun eq => distinctEnds edge (g.injective eq))
    exact (pairConstraint h).mp (bg e ⟨u,v,edge,h⟩)
  · rintro h e ⟨u,v,edge,pair⟩
    exact (pairConstraint pair).mpr (h u v edge)

end Gadget

namespace Obstruction

open Protocol Geometry Gadget

theorem pairColors : ∀ (f : Fin 3 → Fin 3) (x y p q : Fin 3),
    ({x,y} : Finset (Fin 3)) = {p,q} → (f x ≠ f y ↔ f p ≠ f q) := by decide

theorem sendObstruction {n : Nat} {A B : Finset (Edge n)} (disj : Disjoint A B)
    {a b d : Edge n} (ha : a ∈ A) (hb : b ∈ A) (hd : d ∈ B)
    (ab : a ≠ b) (size : 22 ≤ n) (nontri : ¬ triangle {a,b,d}) : ¬ oneBit A B := by
  classical
  have dA : d ∉ A := fun h => Finset.disjoint_left.mp disj h hd
  have ad : a ≠ d := fun eq => dA (eq ▸ ha)
  have bd : b ≠ d := fun eq => dA (eq ▸ hb)
  obtain ⟨label,eqA,eqB,eqD⟩ := labelExists ab ad bd nontri
  let J : Finset (Fin n) := ends a ∪ (ends b ∪ ends d)
  have aJ : ends a ⊆ J := Finset.subset_union_left
  have bJ : ends b ⊆ J := Finset.subset_union_left.trans Finset.subset_union_right
  have dJ : ends d ⊆ J := Finset.subset_union_right.trans Finset.subset_union_right
  have hJ : J.card ≤ 6 := by
    have bound (e : Edge n) : (ends e).card ≤ 2 := by
      unfold ends
      have := Finset.card_insert_le e.val.1 {e.val.2}
      simpa using this
    have h1 := Finset.card_union_le (ends a) (ends b ∪ ends d)
    have h2 := Finset.card_union_le (ends b) (ends d)
    have A := bound a
    have B := bound b
    have D := bound d
    unfold J
    omega
  obtain ⟨g,old,fresh⟩ := freshEmbedding size J hJ
  let lab (x : (↑J : Type)) := label x.val
  let bg := backgroundEdge g lab
  have na : ¬ bg a := noPrivateOverlap g fresh lab a aJ
  have nb : ¬ bg b := noPrivateOverlap g fresh lab b bJ
  have nd : ¬ bg d := noPrivateOverlap g fresh lab d dJ
  let background (c : Fin n → Fin 3) := backgroundValid g lab c
  let anchors (c : Fin n → Fin 3) (k : Fin 3) := c (g (anchor (place k)))
  have interpretations {c : Fin n → Fin 3} (valid : background c) (e : Edge n) (inc : ends e ⊆ J) :
      edgeConstraint c e ↔ anchors c (label e.val.1) ≠ anchors c (label e.val.2) := by
    let u : (↑J : Type) := ⟨e.val.1,inc (by simp [ends])⟩
    let v : (↑J : Type) := ⟨e.val.2,inc (by simp [ends])⟩
    have h := (baseIff g lab c).mp valid
    have left := forcedColor h u
    have right := forcedColor h v
    change c (g (original u)) = anchors c (label e.val.1) at left
    change c (g (original v)) = anchors c (label e.val.2) at right
    rw [old] at left right
    change c e.val.1 = _ at left
    change c e.val.2 = _ at right
    simp only [edgeConstraint,left,right]
  have specialA {c : Fin n → Fin 3} (h : background c) : ¬ edgeConstraint c a := by
    rw [interpretations h a aJ,eqA]
    exact fun no => no rfl
  have specialB {c : Fin n → Fin 3} (h : background c) :
      edgeConstraint c b ↔ anchors c 0 ≠ anchors c 1 :=
    (interpretations h b bJ).trans (pairColors (anchors c) _ _ _ _ eqB)
  have specialD {c : Fin n → Fin 3} (h : background c) :
      edgeConstraint c d ↔ anchors c 0 ≠ anchors c 2 :=
    (interpretations h d dJ).trans (pairColors (anchors c) _ _ _ _ eqD)
  have incompatible {c : Fin n → Fin 3} (h : background c) :
      ¬ (edgeConstraint c b ∧ edgeConstraint c d) := by
    rintro ⟨pb,pd⟩
    rcases forcedSwitch ((baseIff g lab c).mp h) with h0|h0
    · exact (specialB h).mp pb h0
    · exact (specialD h).mp pd h0
  have witness (s : Fin 3) (hs : s ≠ 2) : ∃ c, background c ∧ ∀ t, anchors c t = anchorColor s (place t) := by
    obtain ⟨c,eq⟩ := extendColor g (gadgetColor lab s)
    refine ⟨c,(baseIff g lab c).mpr ?_,fun t => eq (anchor (place t))⟩
    intro u v edge
    simpa only [Function.comp_apply,eq] using witnessValid lab s hs u v edge
  have witnessB : ∃ c, background c ∧ edgeConstraint c b := by
    obtain ⟨c,h,eq⟩ := witness 1 (by decide)
    refine ⟨c,h,(specialB h).mpr ?_⟩
    rw [eq,eq]
    decide
  have witnessD : ∃ c, background c ∧ edgeConstraint c d := by
    obtain ⟨c,h,eq⟩ := witness 0 (by decide)
    refine ⟨c,h,(specialD h).mpr ?_⟩
    rw [eq,eq]
    decide
  let pub (e : Edge n) : Bool := !decide (bg e)
  let X (x y : Bool) (e : Edge n) : Bool := if e = a then x else if e = b then y else pub e
  let Y (z : Bool) (e : Edge n) : Bool := if e = d then z else pub e
  have dispatch (x y z : Bool) (e : Edge n) :
      (if e ∈ A then X x y e else if e ∈ B then Y z e else pub e) =
        (if e = a then x else if e = b then y else if e = d then z else pub e) := by
    rcases eq_or_ne e a with rfl|ea
    · simp [ha,X]
    rcases eq_or_ne e b with rfl|eb
    · simp [hb,X,ea]
    rcases eq_or_ne e d with rfl|ed
    · simp [Y,hd,dA,ea,eb]
    · simp [X,Y,ea,eb,ed]
  have factor (x y z : Bool) : colorable A B pub (X x y) (Y z) ↔
      feasible background (fun c => edgeConstraint c a) (fun c => edgeConstraint c b)
        (fun c => edgeConstraint c d) x y z := by
    unfold colorable feasible
    apply exists_congr
    intro c
    simp only [dispatch]
    constructor
    · intro h
      refine ⟨?_,?_,?_,?_⟩
      · intro e he
        change bg e at he
        have ea : e ≠ a := fun eq => na (eq ▸ he)
        have eb : e ≠ b := fun eq => nb (eq ▸ he)
        have ed : e ≠ d := fun eq => nd (eq ▸ he)
        simpa [ea,eb,ed,pub,he] using h e
      · simpa using h a
      · simpa [ab.symm] using h b
      · simpa [ad.symm,bd.symm] using h d
    · rintro ⟨base,pa,pb,pd⟩ e
      rcases eq_or_ne e a with rfl|ea
      · simpa using pa
      rcases eq_or_ne e b with rfl|eb
      · simpa [ea] using pb
      rcases eq_or_ne e d with rfl|ed
      · simpa [ea,eb] using pd
      by_cases he : bg e
      · exact Or.inr (base e he)
      · simp [ea,eb,ed,pub,he]
  have row (x y z : Bool) : colorable A B pub (X x y) (Y z) ↔ x = true ∧ (y = true ∨ z = true) := by
    rw [factor]
    constructor
    · rintro ⟨c,h,fa,fb,fd⟩
      refine ⟨fa.resolve_right (specialA h),?_⟩
      rcases fb with yes|yes
      · exact Or.inl yes
      · exact Or.inr (fd.resolve_right (fun p => incompatible h ⟨yes,p⟩))
    · rintro ⟨hx,hy|hz⟩
      · obtain ⟨c,base,yes⟩ := witnessD
        exact ⟨c,base,Or.inl hx,Or.inl hy,Or.inr yes⟩
      · obtain ⟨c,base,yes⟩ := witnessB
        exact ⟨c,base,Or.inl hx,Or.inr yes,Or.inl hz⟩
  intro protocol
  obtain ⟨send,recv,works⟩ := protocol pub
  have obs (x y z : Bool) : recv (send (X x y)) (Y z) = true ↔ x = true ∧ (y = true ∨ z = true) :=
    (works _ _).trans (row _ _ _)
  have diff {x y x' y' z : Bool} (yes : x = true ∧ (y = true ∨ z = true))
      (no : ¬ (x' = true ∧ (y' = true ∨ z = true))) : send (X x y) ≠ send (X x' y') := by
    intro eq
    exact no ((obs x' y' z).mp (eq ▸ (obs x y z).mpr yes))
  have d01 : send (X true true) ≠ send (X true false) := diff (z := false) (by decide) (by decide)
  have d02 : send (X true true) ≠ send (X false true) := diff (z := true) (by decide) (by decide)
  have d12 : send (X true false) ≠ send (X false true) := diff (z := true) (by decide) (by decide)
  have impossible : ∀ i j k : Bool, i ≠ j → i ≠ k → j ≠ k → False := by decide
  exact impossible _ _ _ d01 d02 d12

end Obstruction

namespace Export

open Protocol Geometry Obstruction

theorem classify {n : Nat} (size : 22 ≤ n) {A B : Finset (Edge n)} (disj : Disjoint A B) :
    oneBit A B ↔ A.card ≤ 1 ∨ B = ∅ ∨ A.card = 2 ∧ B.card = 1 ∧ triangle (A ∪ B) := by
  constructor
  · intro protocol
    apply trichotomy disj
    intro a ha b hb ab d hd
    by_contra nontri
    exact sendObstruction disj ha hb hd ab size nontri protocol
  · rintro (small|rfl|⟨a2,b1,tri⟩)
    · exact atMostOne small
    · exact bobEmpty A
    · exact triangleSuffices disj a2 b1 tri

def rawColorable {n : Nat} (A B : Finset (Edge n)) (pub x y : Edge n → Bool) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ col : Fin n → Fin 3, ∀ e : Edge n,
    (if e ∈ A then x e else if e ∈ B then y e else pub e) = true ∨
      col e.val.1 ≠ col e.val.2

theorem colorBridge {n : Nat} (A B : Finset (Edge n)) (pub x y : Edge n → Bool) :
    rawColorable A B pub x y ↔ colorable A B pub x y := by
  unfold rawColorable colorable edgeConstraint
  apply exists_congr
  intro c
  apply forall_congr'
  intro e
  by_cases a : e ∈ A <;> by_cases b : e ∈ B <;> simp [a,b]

noncomputable def rawUnion {n : Nat} (A B : Finset (Edge n)) : Finset (Edge n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  A ∪ B

theorem unionBridge {n : Nat} (A B : Finset (Edge n)) : rawUnion A B = A ∪ B := by
  unfold rawUnion
  ext e
  simp only [Finset.mem_union]

theorem exactBody {n : Nat} (size : 22 ≤ n) (A B : Finset (Edge n)) (disj : Disjoint A B) :
    ((∀ pub : Edge n → Bool, ∃ send : (Edge n → Bool) → Bool,
      ∃ recv : Bool → (Edge n → Bool) → Bool, ∀ x y : Edge n → Bool,
        (recv (send x) y = true ↔ rawColorable A B pub x y)) ↔
      A.card ≤ 1 ∨ B = ∅ ∨ A.card = 2 ∧ B.card = 1 ∧ triangle (rawUnion A B)) := by
  simp only [colorBridge,unionBridge]
  exact classify size disj

end Export

end PEqualNP.Outside.L_lib_3144_aux

theorem PEqualNP.Outside.L_lib_3144: (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    let V := Fin n
    let E := {e : V × V // e.1 < e.2}
    ∀ A B : Finset E, Disjoint A B →
      ((∀ pub : E → Bool, ∃ send : (E → Bool) → Bool,
        ∃ recv : Bool → (E → Bool) → Bool, ∀ x y : E → Bool,
          (recv (send x) y = true ↔ ∃ col : V → Fin 3, ∀ e : E,
            (if e ∈ A then x e else if e ∈ B then y e else pub e) = true ∨
              col e.val.1 ≠ col e.val.2)) ↔
        A.card ≤ 1 ∨ B = ∅ ∨ (A.card = 2 ∧ B.card = 1 ∧
          ∃ u v w : V, u < v ∧ v < w ∧ ∀ e ∈ A ∪ B,
            e.val = (u,v) ∨ e.val = (u,w) ∨ e.val = (v,w)))
  ) := by
  refine ⟨22,?_⟩
  intro n size V E A B disj
  exact PEqualNP.Outside.L_lib_3144_aux.Export.exactBody size A B disj
