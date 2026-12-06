import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25910_aux

abbrev R := Fin 29
abbrev J := Fin 3
abbrev Port := R × J
def board : List (List ℕ) := [[0, 2, 4], [6, 8, 10], [2, 8, 12], [0, 14, 16], [4, 12, 18], [2, 20, 22], [2, 24, 26], [4, 28, 30], [10, 22, 32], [10, 26, 18], [6, 14, 34], [6, 36, 38], [10, 40, 30], [42, 30, 34], [42, 14, 38], [42, 36, 24], [18, 44, 34], [18, 30, 38], [18, 14, 24], [16, 24, 10], [44, 30, 24], [22, 12, 30], [38, 20, 12], [38, 34, 10], [22, 40, 6], [30, 32, 8], [26, 40, 36], [12, 28, 32], [34, 24, 22]]
def lit (i : Port) : ℕ := (board.getD i.1.val []).getD i.2.val 0
def var (i : Port) := lit i / 2
def Triple (A : Port → Bool) := ∀ c : R, ∃ p q : J, A (c,p) ≠ A (c,q)
structure Link where
  a : Port
  b : Port
  mask : ℕ
  deriving Inhabited
def links : List Link := [
  ⟨(0, 0), (3, 0), 7934062⟩,
  ⟨(0, 1), (5, 0), 7934063⟩,
  ⟨(5, 0), (6, 0), 446131⟩,
  ⟨(2, 0), (6, 0), 7621363⟩,
  ⟨(0, 2), (7, 0), 7934063⟩,
  ⟨(4, 0), (7, 0), 3356509⟩,
  ⟨(1, 0), (10, 0), 6847549⟩,
  ⟨(1, 0), (11, 0), 3298937⟩,
  ⟨(10, 0), (24, 2), 435428⟩,
  ⟨(1, 1), (25, 2), 6846589⟩,
  ⟨(2, 1), (25, 2), 7621363⟩,
  ⟨(1, 2), (8, 0), 3298937⟩,
  ⟨(1, 2), (12, 0), 6847549⟩,
  ⟨(12, 0), (23, 2), 3249771⟩,
  ⟨(9, 0), (23, 2), 2209385⟩,
  ⟨(9, 0), (19, 2), 454321⟩,
  ⟨(2, 2), (22, 2), 7621363⟩,
  ⟨(21, 1), (22, 2), 6605547⟩,
  ⟨(4, 1), (21, 1), 3348252⟩,
  ⟨(21, 1), (27, 0), 5024148⟩,
  ⟨(3, 1), (14, 1), 454545⟩,
  ⟨(10, 1), (14, 1), 243020⟩,
  ⟨(14, 1), (18, 1), 8071444⟩,
  ⟨(3, 2), (19, 0), 454545⟩,
  ⟨(4, 2), (9, 2), 7934286⟩,
  ⟨(4, 2), (17, 0), 3355980⟩,
  ⟨(9, 2), (16, 0), 2160233⟩,
  ⟨(17, 0), (18, 0), 6924558⟩,
  ⟨(5, 1), (22, 1), 446131⟩,
  ⟨(5, 2), (8, 1), 1492882⟩,
  ⟨(5, 2), (24, 0), 446131⟩,
  ⟨(5, 2), (28, 2), 6606507⟩,
  ⟨(21, 0), (24, 0), 435428⟩,
  ⟨(6, 1), (18, 2), 8069454⟩,
  ⟨(18, 2), (28, 1), 317163⟩,
  ⟨(15, 2), (28, 1), 2414187⟩,
  ⟨(20, 2), (28, 1), 6333676⟩,
  ⟨(6, 2), (9, 1), 1814859⟩,
  ⟨(9, 1), (26, 0), 2160233⟩,
  ⟨(7, 1), (27, 1), 5024148⟩,
  ⟨(7, 2), (12, 2), 5138836⟩,
  ⟨(7, 2), (13, 1), 5007540⟩,
  ⟨(7, 2), (17, 1), 6581428⟩,
  ⟨(12, 2), (21, 2), 3266091⟩,
  ⟨(12, 2), (25, 0), 3200619⟩,
  ⟨(17, 1), (20, 1), 2018067⟩,
  ⟨(8, 2), (25, 1), 6895725⟩,
  ⟨(8, 2), (27, 2), 5015718⟩,
  ⟨(10, 2), (16, 2), 300268⟩,
  ⟨(10, 2), (28, 0), 4498668⟩,
  ⟨(13, 2), (16, 2), 2339949⟩,
  ⟨(13, 2), (23, 1), 3381067⟩,
  ⟨(11, 1), (15, 1), 4827534⟩,
  ⟨(15, 1), (26, 2), 2414187⟩,
  ⟨(14, 2), (17, 2), 6581428⟩,
  ⟨(14, 2), (22, 0), 8145587⟩,
  ⟨(17, 2), (23, 0), 3773259⟩,
  ⟨(12, 1), (24, 1), 431332⟩,
  ⟨(12, 1), (26, 1), 3200619⟩,
  ⟨(13, 0), (14, 0), 243020⟩,
  ⟨(14, 0), (15, 0), 5974420⟩,
  ⟨(16, 1), (20, 0), 8342291⟩]
def link (i : Fin 62) := links.getD i.val default
def paint (e : Link) (i : Port) : Option Bool :=
  if i=e.a then some false else if i=e.b then some true
  else if var i=var e.a then none else some (e.mask.testBit (var i))
def del : List ℕ := [454544, 1541058, 767244, 7934062, 3348300, 7942476, 6573748, 5040532, 5081254, 6581940, 501196, 5089678, 1479908, 2340172, 243020, 5974420, 46316, 1512676, 8071444, 7934318, 4240620, 4499684, 7943500, 5138612, 435428, 1815828, 6236564, 5024148, 6333676]
def routeData : List (Option (Fin 62 × Bool)) := [
none, none, none, none, none, none, some (3, false), some (10, false), none, some (0, true), none, none, some (5, false), some (18, false), none, some (1, true), none, none, some (2, true), none, none, some (4, true), none, none, some (11, true), some (29, true), none, some (14, false), some (37, true), some (24, true), some (6, true), some (21, false), none, some (7, true), none, none, some (12, true), none, some (40, true), none, some (41, true), some (50, false), some (59, true), some (20, true), none, some (60, true), some (52, true), some (35, false), some (26, true), none, some (48, true), some (25, true), some (42, true), some (54, true), some (27, true), some (22, true), some (33, true), some (23, true), none, some (15, true), some (61, true), some (45, true), some (36, false), some (32, false), some (17, false), some (43, true), some (55, true), some (28, true), some (16, true), some (56, true), some (51, true), some (13, true), some (30, true), some (57, true), some (8, true), some (44, true), some (46, true), some (9, true), some (38, true), some (58, true), some (53, true), some (19, true), some (39, true), some (47, true), some (49, true), some (34, true), some (31, true)]
def route (i : Port) := routeData.getD (i.1.val*3+i.2.val) none
def up (i : Port) : Port :=
  match route i with
  | none => i
  | some (l,b) => if b then (link l).a else (link l).b
def rootData : List Port := [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 2), (3, 1), (3, 2), (4, 2), (5, 1), (5, 2), (6, 1), (19, 1), (6, 2), (7, 1), (7, 2), (8, 2), (10, 2), (11, 1), (11, 2), (14, 2), (12, 1), (13, 0), (16, 1)]
def anchor (i : Fin 25) := rootData.getD i.val default
def stepN (n : ℕ) (i : Port) : Port :=
  match n with
  | 0 => i
  | t+1 => stepN t (up i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem deletions : ∀ a c : R, c ≠ a → ∃ p q : J,
    (del.getD a.val 0).testBit (var (c,p)) ≠ (del.getD a.val 0).testBit (var (c,q)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem links_ok : ∀ l : Fin 62, var (link l).a = var (link l).b ∧
    ∀ c : R, ∃ p q : J, paint (link l) (c,p)=some false ∧ paint (link l) (c,q)=some true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem starts : ∀ i : Port, ∀ l : Fin 62, ∀ b : Bool, route i = some (l,b) →
    (if b then (link l).b else (link l).a) = i := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem endsAt : ∀ i : Port, ∃ j : Fin 25, stepN 8 i = anchor j := by decide +kernel

theorem even : ∀ i : Port, lit i % 2 = 0 := by decide +kernel
theorem widths : ∀ c : R, (board.getD c.val []).length=3 := by decide +kernel
theorem linked {n : ℕ} (src : Port→Fin n) (own : Fin n→ℕ)
    (maps : ∀i,own (src i)=var i)
    (bad : ¬∃A : Fin n→Bool,Triple (fun i=>A (src i))) :
    ∀ l : Fin 62, src (link l).a=src (link l).b := by
  intro l
  let e:=link l
  change src e.a=src e.b
  by_contra diff
  obtain ⟨same,cert⟩:=links_ok l
  change var e.a=var e.b at same
  let A (v : Fin n) := if own v=var e.a then decide (v≠src e.a) else e.mask.testBit (own v)
  have value (i : Port) (t : Bool) (h : paint e i=some t) : A (src i)=t := by
    by_cases ha : i=e.a
    · subst i
      simpa [A,maps,paint] using h
    by_cases hb : i=e.b
    · subst i
      simpa [A,maps,←same,paint,ha,Ne.symm diff] using h
    by_cases hv : var i=var e.a
    · simp [paint,ha,hb,hv] at h
    · simpa [A,maps,paint,ha,hb,hv] using h
  apply bad
  refine ⟨A,?_⟩
  intro c
  obtain ⟨p,q,hp,hq⟩:=cert c
  refine ⟨p,q,?_⟩
  change A (src (c,p)) ≠ A (src (c,q))
  simp [value _ _ hp,value _ _ hq]

theorem few {n : ℕ} (src : Port→Fin n) (all : Function.Surjective src)
    (eqs : ∀ l : Fin 62, src (link l).a=src (link l).b) : n≤25 := by
  have one (i : Port) : src i=src (up i) := by
    cases h:route i with
    | none=>simp [up,h]
    | some z=>
      obtain ⟨l,b⟩:=z
      have ini:=starts i l b h
      cases b
      · change (link l).a=i at ini
        rw [show up i=(link l).b by simp [up,h],←ini]
        exact eqs l
      · change (link l).b=i at ini
        rw [show up i=(link l).a by simp [up,h],←ini]
        exact (eqs l).symm
  have many (t : ℕ) (i : Port) : src i=src (stepN t i) := by
    induction t generalizing i with
    | zero=>rfl
    | succ t ih=>exact (one i).trans (ih (up i))
  have onto : Function.Surjective (fun j : Fin 25=>src (anchor j)) := by
    intro v
    obtain ⟨i,rfl⟩:=all v
    obtain ⟨j,hj⟩:=endsAt i
    refine ⟨j,?_⟩
    change src (anchor j)=src i
    rw [←hj]
    exact (many 8 i).symm
  simpa using Fintype.card_le_of_surjective _ onto

end PEqualNP.Outside.L_lib_25910_aux

namespace PEqualNP.Outside.L_lib_25910_aux

def img (f : ℕ→ℕ) (l : ℕ) := 2*(f (l/2)/2)+(f (l/2)%2+l%2)%2
def twist (f : ℕ→ℕ) (A : ℕ→Bool) (u : ℕ) := A u != (f u%2==1)
def NAE (L : List ℕ) (A : ℕ→Bool) : Prop :=
  ∃p : ℕ,p<L.length ∧ ∃q : ℕ,q<L.length ∧
    (A (L.getD p 0/2) != (L.getD p 0%2==1)) ≠
    (A (L.getD q 0/2) != (L.getD q 0%2==1))
theorem untwist (f : ℕ→ℕ) (A : ℕ→Bool) (l : ℕ) (h : img f l%2=0) :
    (twist f A (l/2) != (l%2==1)) = A (l/2) := by
  have same : f (l/2)%2=l%2 := by unfold img at h;omega
  unfold twist
  rw [same]
  cases A (l/2) <;> cases (l%2==1) <;> rfl

theorem impossible (C : List (List ℕ)) (f : ℕ→ℕ) (cap : C.length≤29)
    (bounds : ∀c : ℕ,c<C.length → ∀p : ℕ,p<(C.getD c []).length → (C.getD c []).getD p 0/2<C.length)
    (occurs : ∀v : ℕ,v<C.length → ∃ c : ℕ,c<C.length ∧ ∃p : ℕ,p<(C.getD c []).length ∧
      (C.getD c []).getD p 0/2=v)
    (bad : ¬∃A : ℕ→Bool,∀c : ℕ,c<C.length → NAE (C.getD c []) A)
    (onto : ∀c : ℕ,c<C.length → ∃d : ℕ,d<board.length ∧ (C.getD c []).map (img f)=board.getD d []) : False := by
  classical
  have has (c : Fin C.length) : ∃r : R,(C.getD c.val []).map (img f)=board.getD r.val [] := by
    obtain ⟨r,hr,e⟩:=onto c.val c.isLt
    exact ⟨⟨r,hr⟩,e⟩
  choose d mapped using has
  have width (c : Fin C.length) : (C.getD c.val []).length=3 := by
    have he:=congrArg List.length (mapped c)
    simpa only [List.length_map,widths] using he
  let raw (c : Fin C.length) (p : J) := (C.getD c.val []).getD p.val 0
  have commute (L : List ℕ) (i : ℕ) (hi : i<L.length) :
      img f (L.getD i 0)=(L.map (img f)).getD i 0 := by
    have atidx : L[i]?=some L[i] := List.getElem?_eq_getElem hi
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,atidx,Option.map_some,Option.getD_some]
  have img_at (c : Fin C.length) (p : J) : img f (raw c p)=lit (d c,p) := by
    have hp : p.val<(C.getD c.val []).length:=by rw [width];exact p.isLt
    change img f ((C.getD c.val []).getD p.val 0)=(board.getD (d c).val []).getD p.val 0
    rw [←mapped c]
    exact commute _ _ hp
  have owner_at (c : Fin C.length) (p : J) : f (raw c p/2)/2=var (d c,p) := by
    have h:=img_at c p
    unfold img at h
    unfold var
    omega
  have lift (A : ℕ→Bool) (ok : ∀c : Fin C.length, ∃p q : J,A (raw c p/2)≠A (raw c q/2)) :
      ∃B : ℕ→Bool,∀c : ℕ,c<C.length → NAE (C.getD c []) B := by
    refine ⟨twist f A,?_⟩
    intro i hi
    let c : Fin C.length:=⟨i,hi⟩
    obtain ⟨p,q,hpq⟩:=ok c
    have len : (C.getD i []).length=3:=width c
    refine ⟨p.val,by rw [len];exact p.isLt,q.val,by rw [len];exact q.isLt,?_⟩
    change (twist f A (raw c p/2) != (raw c p%2==1)) ≠ (twist f A (raw c q/2) != (raw c q%2==1))
    rw [untwist f A _ (by rw [img_at];exact even _),untwist f A _ (by rw [img_at];exact even _)]
    exact hpq
  have surj : Function.Surjective d := by
    intro r
    by_contra no
    apply bad
    apply lift (fun u=>(del.getD r.val 0).testBit (f u/2))
    intro c
    obtain ⟨p,q,hpq⟩:=deletions r (d c) (fun eq=>no ⟨c,eq⟩)
    exact ⟨p,q,by simpa only [owner_at] using hpq⟩
  have cnt := Fintype.card_le_of_surjective _ surj
  have lb : 29≤C.length := by simpa [R] using cnt
  have sz : C.length=29:=by omega
  choose parent back using surj
  have inj : Function.Injective parent := by
    intro a b h
    simpa only [back] using congrArg d h
  have allP : Function.Surjective parent := by
    have bi : Function.Bijective parent := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨inj,by simp [R,sz]⟩
    exact bi.2
  have rel (c : Fin C.length) : parent (d c)=c := by
    obtain ⟨r,rfl⟩:=allP c
    rw [back]
  let src (i : Port) : Fin C.length:=⟨raw (parent i.1) i.2/2,
    bounds _ (parent i.1).isLt _ (by rw [width];exact i.2.isLt)⟩
  have sig (i : Port) : f (src i).val/2=var i := by
    obtain ⟨r,p⟩:=i
    simpa only [src,back] using owner_at (parent r) p
  have full : Function.Surjective src := by
    intro v
    obtain ⟨i,hi,j,hj,value⟩:=occurs v.val v.isLt
    let c : Fin C.length:=⟨i,hi⟩
    have len : (C.getD i []).length=3 := width c
    let p : J:=⟨j,by omega⟩
    refine ⟨(d c,p),Fin.ext ?_⟩
    change raw (parent (d c)) p/2=v.val
    rw [rel]
    exact value
  have noColor : ¬∃A : Fin C.length→Bool,Triple (fun i=>A (src i)) := by
    rintro ⟨A,all⟩
    apply bad
    let col (u : ℕ) := if h:u<C.length then A ⟨u,h⟩ else false
    apply lift col
    intro c
    obtain ⟨p,q,hpq⟩:=all (d c)
    have cv (s : J) : col (raw c s/2)=A (src (d c,s)) := by
      have ok : raw c s/2<C.length:=bounds _ c.isLt _ (by rw [width];exact s.isLt)
      simp only [col,dif_pos ok,src,rel]
    exact ⟨p,q,by rw [cv,cv];exact hpq⟩
  have last:=few src full (linked src (fun u=>f u.val/2) sig noColor)
  omega

theorem exact_refutation : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [2, 8, 12], [0, 14, 16], [4, 12, 18], [2, 20, 22], [2, 24, 26], [4, 28, 30], [10, 22, 32], [10, 26, 18], [6, 14, 34], [6, 36, 38], [10, 40, 30], [42, 30, 34], [42, 14, 38], [42, 36, 24], [18, 44, 34], [18, 30, 38], [18, 14, 24], [16, 24, 10], [44, 30, 24], [22, 12, 30], [38, 20, 12], [38, 34, 10], [22, 40, 6], [30, 32, 8], [26, 40, 36], [12, 28, 32], [34, 24, 22]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 29) := by
  intro h
  obtain ⟨C,f,hf,hs⟩:=h board rfl
  exact impossible C f hs hf.1.1 hf.1.2 hf.2.1 hf.2.2.2

end PEqualNP.Outside.L_lib_25910_aux
