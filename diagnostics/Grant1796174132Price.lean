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
def menu : List (Obs 16) := ((List.range 13).map fun i => obs (point i)) ++
  ((List.range 13).map fun i => obs (line i)) ++
  (remaining.map fun p => obs (star p)) ++
  remaining.flatMap fun p => (List.range 16).map fun m => obs (pencil p m)

theorem rows_correct :
    samples.length=16 ∧ (samples.all fun z => (List.range 13).any fun p => star p z)=true ∧
    ((List.range 13).any fun p => star p negative)=false ∧
    ((List.range 13).all fun p => point p negative || (List.range 13).any fun l =>
      line l negative && incident p l)=true := by decide +kernel

theorem menu_correct : ∀ w ∈ menu, (charge w).card ≤ 1 ∧ w.2 ≠ Finset.univ := by
  decide +kernel

theorem suffixPrice {F G : Bank 16} {k z : Nat} (t : Trace F k z G)
    (source : ∀ j, F j ∈ menu)
    (u v : Nat) (ne : u≠v) (hu : (G u).2=Finset.univ) (hv : (G v).2=Finset.univ)
    (neg : (G u).1=false ∨ (G v).1=false) : 64 ≤ 48+k := by
  have p := twoTapPrice t (fun j => (menu_correct _ (source j)).1)
    (fun j => (menu_correct _ (source j)).2) u v ne hu hv neg
  omega

end OrderThreeDistinguishing.Plane
