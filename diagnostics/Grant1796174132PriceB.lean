import PEqualNP.Defs

namespace OrderThreeDistinguishing
abbrev Obs (n : Nat) := Bool × Finset (Fin n)
abbrev Bank (n : Nat) := Nat → Obs n

variable {n : Nat}
def charge (w : Obs n) : Finset (Fin n) := if w.1 then ∅ else w.2
def tick (w : Obs n) : Nat := if w.1 then 0 else 1
theorem tickLe (w : Obs n) : tick w ≤ 1 := by cases h : w.1 <;> simp [tick,h]

def gate (o : Bool) (x y : Obs n) : Obs n :=
  if o then (x.1 || y.1, x.2 ∪ y.2) else (x.1 && y.1, x.2 ∩ y.2)

theorem localRule (o : Bool) (x y : Obs n) :
    charge (gate o x y) ⊆ charge x ∪ charge y := by
  rcases x with ⟨a,A⟩
  rcases y with ⟨b,B⟩
  cases o <;> cases a <;> cases b <;> simp [gate,charge] <;>
    intro i hi <;> simp_all

def put (F : Bank n) (r : Nat) (w : Obs n) : Bank n := fun i => if i=r then w else F i
def Count (z : Nat) (F : Bank n) : Prop :=
  ∀ W : Finset Nat, (W.biUnion fun i => charge (F i)).card ≤ z+W.card

theorem initialCount (F : Bank n) (small : ∀ i, (charge (F i)).card ≤ 1) : Count 0 F := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum (fun i _ => small i)

theorem extendCount {F : Bank n} {z : Nat} (c : Count z F)
    (r a b : Nat) (w : Obs n) (localH : charge w ⊆ charge (F a) ∪ charge (F b)) :
    Count (z+tick w) (put F r w) := by
  let P : Finset Nat := if w.1 then ∅ else {a,b}
  have localP : charge w ⊆ P.biUnion (fun i => charge (F i)) := by
    cases h : w.1 with
    | true => simp [P,charge,h]
    | false => simpa [P,h] using localH
  have two : ({a,b} : Finset Nat).card ≤ 2 := by
    simpa using (Finset.card_insert_le (a:=a) (s:=({b} : Finset Nat)))
  have np : P.card ≤ tick w+1 := by cases h : w.1 <;> simp [P,tick,h,two]
  intro W
  by_cases hr : r ∈ W
  · have sub : (W.biUnion fun i => charge (put F r w i)) ⊆
        ((W.erase r ∪ P).biUnion fun i => charge (F i)) := by
      intro x hx
      obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp hx
      by_cases e : j=r
      · subst j
        have hx' : x ∈ charge w := by simpa [put] using hx
        obtain ⟨i,hi,xi⟩ := Finset.mem_biUnion.mp (localP hx')
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_union_right _ hi,xi⟩
      · exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,hj⟩),by simpa [put,e] using hx⟩
    have hW : 1 ≤ W.card := Finset.card_pos.mpr ⟨r,hr⟩
    have bound := Finset.card_union_le (W.erase r) P
    rw [Finset.card_erase_of_mem hr] at bound
    have := Finset.card_le_card sub
    have := c (W.erase r ∪ P)
    omega
  · have eq : (W.biUnion fun i => charge (put F r w i)) = W.biUnion fun i => charge (F i) := by
      apply Finset.biUnion_congr rfl
      intro i hi
      have ne : i≠r := fun e => hr (e ▸ hi)
      simp [put,ne]
    rw [eq]
    have := c W
    omega

inductive Trace (F : Bank n) : Nat → Nat → Bank n → Prop
  | start : Trace F 0 0 F
  | step {k z G} (prior : Trace F k z G) (r a b : Nat) (w : Obs n)
      (localH : charge w ⊆ charge (G a) ∪ charge (G b)) :
      Trace F (k+1) (z+tick w) (put G r w)

theorem facts {F G : Bank n} {k z : Nat} (t : Trace F k z G)
    (small : ∀ i, (charge (F i)).card ≤ 1) (short : ∀ i, (F i).2 ≠ Finset.univ) :
    Count z G ∧ z≤k ∧ (∀ i, (G i).1=true → (G i).2=Finset.univ → z<k) := by
  induction t with
  | start => exact ⟨initialCount F small,by omega,fun i _ h => False.elim (short i h)⟩
  | step prior r a b w localH ih =>
    obtain ⟨hc,le,hot⟩ := ih
    have one := tickLe w
    refine ⟨extendCount hc r a b w localH,by omega,?_⟩
    intro i hi hv
    by_cases e : i=r
    · subst i
      have hw : w.1=true := by simpa [put] using hi
      simp [tick,hw]
      omega
    · simp [put,e] at hi hv
      have := hot i hi hv
      omega

theorem coldPrice {F : Bank n} {z : Nat} (c : Count z F) (i : Nat)
    (cold : (F i).1=false) (allP : (F i).2=Finset.univ) : n ≤ z+1 := by
  have h := c {i}
  simpa [charge,cold,allP] using h

theorem twoTapPrice {F G : Bank n} {k z : Nat} (t : Trace F k z G)
    (small : ∀ i, (charge (F i)).card ≤ 1) (short : ∀ i, (F i).2 ≠ Finset.univ)
    (u v : Nat) (ne : u≠v) (hu : (G u).2=Finset.univ) (hv : (G v).2=Finset.univ)
    (neg : (G u).1=false ∨ (G v).1=false) : n ≤ k := by
  obtain ⟨hc,zle,_⟩ := facts t small short
  have low : n ≤ z+1 := neg.elim (fun h => coldPrice hc u h hu) (fun h => coldPrice hc v h hv)
  cases t with
  | start => exact False.elim (short u hu)
  | @step k' z' G' prior r a b w localH =>
    obtain ⟨cc,zz,hot⟩ := facts prior small short
    have old : ∃ i, (G' i).2=Finset.univ := by
      by_cases eu : u=r
      · have ev : v≠r := by omega
        exact ⟨v,by simpa [put,ev] using hv⟩
      · exact ⟨u,by simpa [put,eu] using hu⟩
    obtain ⟨i,hi⟩ := old
    have one := tickLe w
    cases e : (G' i).1 with
    | false =>
        have := coldPrice cc i e hi
        omega
    | true =>
        have := hot i e hi
        omega

end OrderThreeDistinguishing

namespace OrderThreeDistinguishing.Plane
open OrderThreeDistinguishing

abbrev Board := Nat × Nat
def samples : List Board := [(4,2), (4,4), (4,64), (4,4096), (1,1), (2,1), (8,1), (16,8), (32,16), (64,8), (128,16), (256,32), (512,1), (1024,128), (2048,256), (4096,8)]
def negative : Board := (4,4025)
def incident (p l : Nat) := [0,1,3,9].contains ((p+13-l)%13)
def point (p : Nat) (z : Board) := z.1.testBit p
def line (l : Nat) (z : Board) := z.2.testBit l
def flag (p l : Nat) (z : Board) := point p z && line l z && incident p l
def star (p : Nat) (z : Board) := (List.range 13).any fun l => flag p l z
def pencil (p m : Nat) (z : Board) : Bool :=
  ([0,1,3,9].zipIdx).any fun (d,i) => m.testBit i && line ((p+13-d)%13) z

def obs (f : Board → Bool) : Obs 16 :=
  (f negative, Finset.univ.filter fun i => f (samples.getD i.val (0,0)))
def remaining := (List.range 13).filter fun p => p != 2
theorem rows_correct :
    samples.length=16 ∧ (samples.all fun z => (List.range 13).any fun p => star p z)=true ∧
    ((List.range 13).any fun p => star p negative)=false ∧
    ((List.range 13).all fun p => point p negative || (List.range 13).any fun l =>
      line l negative && incident p l)=true := by decide +kernel


abbrev Tag := Nat × Nat × Nat
abbrev Entry := Tag × Fin 16 × Fin 16
def tags : List Tag := ((List.range 13).map fun i => (0,i,0)) ++
  ((List.range 13).map fun i => (1,i,0)) ++ (remaining.map fun p => (2,p,0)) ++
  remaining.flatMap fun p => (List.range 16).map fun m => (3,p,m)
def value (t : Tag) : Board → Bool :=
  if t.1=0 then point t.2.1 else if t.1=1 then line t.2.1
  else if t.1=2 then star t.2.1 else pencil t.2.1 t.2.2
def menu := tags.map fun t => obs (value t)
def entries : List Entry := [((0,0,0),4,0), ((0,1,0),5,0), ((0,2,0),0,4), ((0,3,0),6,0), ((0,4,0),7,0), ((0,5,0),8,0),
  ((0,6,0),9,0), ((0,7,0),10,0), ((0,8,0),11,0), ((0,9,0),12,0), ((0,10,0),13,0), ((0,11,0),14,0),
  ((0,12,0),15,0), ((1,0,0),4,0), ((1,1,0),0,1), ((1,2,0),1,0), ((1,3,0),7,0), ((1,4,0),8,0),
  ((1,5,0),11,0), ((1,6,0),2,0), ((1,7,0),13,0), ((1,8,0),14,0), ((1,9,0),0,0), ((1,10,0),0,0),
  ((1,11,0),0,0), ((1,12,0),3,0), ((2,0,0),4,0), ((2,1,0),5,0), ((2,3,0),6,0), ((2,4,0),7,0),
  ((2,5,0),8,0), ((2,6,0),9,0), ((2,7,0),10,0), ((2,8,0),11,0), ((2,9,0),12,0), ((2,10,0),13,0),
  ((2,11,0),14,0), ((2,12,0),15,0), ((3,0,0),0,0), ((3,0,1),4,0), ((3,0,2),3,0), ((3,0,3),3,0),
  ((3,0,4),0,0), ((3,0,5),4,0), ((3,0,6),3,0), ((3,0,7),3,0), ((3,0,8),8,0), ((3,0,9),4,0),
  ((3,0,10),3,0), ((3,0,11),3,0), ((3,0,12),8,0), ((3,0,13),4,0), ((3,0,14),3,0), ((3,0,15),3,0),
  ((3,1,0),0,0), ((3,1,1),0,1), ((3,1,2),4,0), ((3,1,3),0,1), ((3,1,4),0,0), ((3,1,5),0,1),
  ((3,1,6),4,0), ((3,1,7),0,1), ((3,1,8),11,0), ((3,1,9),0,1), ((3,1,10),4,0), ((3,1,11),0,1),
  ((3,1,12),11,0), ((3,1,13),0,1), ((3,1,14),4,0), ((3,1,15),0,1), ((3,3,0),0,0), ((3,3,1),7,0),
  ((3,3,2),1,0), ((3,3,3),1,0), ((3,3,4),4,0), ((3,3,5),4,0), ((3,3,6),1,0), ((3,3,7),1,0),
  ((3,3,8),13,0), ((3,3,9),7,0), ((3,3,10),1,0), ((3,3,11),1,0), ((3,3,12),4,0), ((3,3,13),4,0),
  ((3,3,14),1,0), ((3,3,15),1,0), ((3,4,0),0,0), ((3,4,1),8,0), ((3,4,2),7,0), ((3,4,3),7,0),
  ((3,4,4),0,1), ((3,4,5),0,1), ((3,4,6),0,1), ((3,4,7),0,1), ((3,4,8),14,0), ((3,4,9),8,0),
  ((3,4,10),7,0), ((3,4,11),7,0), ((3,4,12),0,1), ((3,4,13),0,1), ((3,4,14),0,1), ((3,4,15),0,1),
  ((3,5,0),0,0), ((3,5,1),11,0), ((3,5,2),8,0), ((3,5,3),8,0), ((3,5,4),1,0), ((3,5,5),1,0),
  ((3,5,6),1,0), ((3,5,7),1,0), ((3,5,8),0,0), ((3,5,9),11,0), ((3,5,10),8,0), ((3,5,11),8,0),
  ((3,5,12),1,0), ((3,5,13),1,0), ((3,5,14),1,0), ((3,5,15),1,0), ((3,6,0),0,0), ((3,6,1),2,0),
  ((3,6,2),11,0), ((3,6,3),2,0), ((3,6,4),7,0), ((3,6,5),2,0), ((3,6,6),7,0), ((3,6,7),2,0),
  ((3,6,8),0,0), ((3,6,9),2,0), ((3,6,10),11,0), ((3,6,11),2,0), ((3,6,12),7,0), ((3,6,13),2,0),
  ((3,6,14),7,0), ((3,6,15),2,0), ((3,7,0),0,0), ((3,7,1),13,0), ((3,7,2),2,0), ((3,7,3),2,0),
  ((3,7,4),8,0), ((3,7,5),8,0), ((3,7,6),2,0), ((3,7,7),2,0), ((3,7,8),0,0), ((3,7,9),13,0),
  ((3,7,10),2,0), ((3,7,11),2,0), ((3,7,12),8,0), ((3,7,13),8,0), ((3,7,14),2,0), ((3,7,15),2,0),
  ((3,8,0),0,0), ((3,8,1),14,0), ((3,8,2),13,0), ((3,8,3),13,0), ((3,8,4),11,0), ((3,8,5),11,0),
  ((3,8,6),11,0), ((3,8,7),11,0), ((3,8,8),3,0), ((3,8,9),3,0), ((3,8,10),3,0), ((3,8,11),3,0),
  ((3,8,12),3,0), ((3,8,13),3,0), ((3,8,14),3,0), ((3,8,15),3,0), ((3,9,0),0,0), ((3,9,1),0,0),
  ((3,9,2),14,0), ((3,9,3),14,0), ((3,9,4),2,0), ((3,9,5),2,0), ((3,9,6),2,0), ((3,9,7),2,0),
  ((3,9,8),4,0), ((3,9,9),4,0), ((3,9,10),4,0), ((3,9,11),4,0), ((3,9,12),2,0), ((3,9,13),2,0),
  ((3,9,14),2,0), ((3,9,15),2,0), ((3,10,0),0,0), ((3,10,1),0,0), ((3,10,2),0,0), ((3,10,3),0,0),
  ((3,10,4),13,0), ((3,10,5),13,0), ((3,10,6),13,0), ((3,10,7),13,0), ((3,10,8),0,1), ((3,10,9),0,1),
  ((3,10,10),0,1), ((3,10,11),0,1), ((3,10,12),0,1), ((3,10,13),0,1), ((3,10,14),0,1), ((3,10,15),0,1),
  ((3,11,0),0,0), ((3,11,1),0,0), ((3,11,2),0,0), ((3,11,3),0,0), ((3,11,4),14,0), ((3,11,5),14,0),
  ((3,11,6),14,0), ((3,11,7),14,0), ((3,11,8),1,0), ((3,11,9),1,0), ((3,11,10),1,0), ((3,11,11),1,0),
  ((3,11,12),1,0), ((3,11,13),1,0), ((3,11,14),1,0), ((3,11,15),1,0), ((3,12,0),0,0), ((3,12,1),3,0),
  ((3,12,2),0,0), ((3,12,3),3,0), ((3,12,4),0,0), ((3,12,5),3,0), ((3,12,6),0,0), ((3,12,7),3,0),
  ((3,12,8),7,0), ((3,12,9),3,0), ((3,12,10),7,0), ((3,12,11),3,0), ((3,12,12),7,0), ((3,12,13),3,0),
  ((3,12,14),7,0), ((3,12,15),3,0)]
def test (f : Board → Bool) (a b : Fin 16) : Prop :=
  f (samples.getD b.val (0,0))=false ∧ (f negative=true ∨
    ((List.finRange 16).all fun i => !(f (samples.getD i.val (0,0))) || decide (i=a))=true)
instance (f : Board → Bool) (a b : Fin 16) : Decidable (test f a b) := by
  unfold test
  infer_instance
def valid (v : Entry) : Bool := decide (test (value v.1) v.2.1 v.2.2)

theorem tagCoverage : entries.map Prod.fst = tags := by decide +kernel
theorem checked : entries.all valid=true := by decide +kernel

theorem entryPrice (f : Board → Bool) (a b : Fin 16) (h : test f a b) :
    (charge (obs f)).card ≤ 1 ∧ (obs f).2 ≠ Finset.univ := by
  obtain ⟨hb,ha⟩ := h
  constructor
  · have sub : charge (obs f) ⊆ {a} := by
      cases hr : f negative with
      | true => simp [charge,obs,hr]
      | false =>
        have hall := ha.resolve_left (by simp [hr])
        intro i hi
        have hfi : f (samples.getD i.val (0,0))=true := by simpa [charge,obs,hr] using hi
        have vi := List.all_eq_true.mp hall i (by simp)
        change (!(f (samples.getD i.val (0,0))) || decide (i=a))=true at vi
        rw [hfi] at vi
        exact Finset.mem_singleton.mpr (of_decide_eq_true vi)
    simpa using Finset.card_le_card sub
  · intro hn
    have mem : b ∈ (obs f).2 := by rw [hn]; simp
    have hit : f (samples.getD b.val (0,0))=true := (Finset.mem_filter.mp mem).2
    rw [hb] at hit
    cases hit

theorem menu_correct : ∀ w ∈ menu, (charge w).card ≤ 1 ∧ w.2 ≠ Finset.univ := by
  intro w hw
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
  rw [← tagCoverage] at ht
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
  exact entryPrice _ _ _ (of_decide_eq_true (List.all_eq_true.mp checked e he))

theorem suffixPrice {F G : Bank 16} {k z : Nat} (t : Trace F k z G)
    (source : ∀ j, F j ∈ menu)
    (u v : Nat) (ne : u≠v) (hu : (G u).2=Finset.univ) (hv : (G v).2=Finset.univ)
    (neg : (G u).1=false ∨ (G v).1=false) : 64 ≤ 48+k := by
  have p := twoTapPrice t (fun j => (menu_correct _ (source j)).1)
    (fun j => (menu_correct _ (source j)).2) u v ne hu hv neg
  omega

end OrderThreeDistinguishing.Plane

namespace OrderThreeDistinguishing
abbrev Edit := Nat × Bool × Nat × Nat

def doEdit (F : Bank n) (e : Edit) : Bank n :=
  put F e.1 (gate e.2.1 (F e.2.2.1) (F e.2.2.2))

theorem executed {n : Nat} (F : Bank n) (ops : List Edit) :
    ∃ z, Trace F ops.length z (ops.foldl doEdit F) := by
  induction ops using List.reverseRecOn with
  | nil => exact ⟨0,.start⟩
  | append_singleton pre e ih =>
    obtain ⟨s,t⟩ := ih
    rcases e with ⟨r,o,a,b⟩
    let B := pre.foldl doEdit F
    exact ⟨s+tick (gate o (B a) (B b)), by
      simpa [List.foldl_append,doEdit,B] using
        t.step r a b (gate o (B a) (B b)) (localRule o (B a) (B b))⟩

theorem bankPrice (F : Bank 16) (ops : List Edit) (source : ∀ i,F i ∈ Plane.menu)
    (u v : Nat) (ne : u≠v) (hu : ((ops.foldl doEdit F) u).2=Finset.univ)
    (hv : ((ops.foldl doEdit F) v).2=Finset.univ)
    (neg : ((ops.foldl doEdit F) u).1=false ∨ ((ops.foldl doEdit F) v).1=false) :
    64≤48+ops.length := by
  obtain ⟨z,t⟩ := executed F ops
  exact Plane.suffixPrice t source u v ne hu hv neg
end OrderThreeDistinguishing
