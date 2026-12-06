import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3014_aux

abbrev Edge (n : Nat) := {ij : Fin n × Fin n // ij.1 < ij.2}

def degree {n : Nat} (H : Finset (Edge n)) (v : Fin n) : Nat :=
  (H.filter (fun e => e.val.1 = v ∨ e.val.2 = v)).card

def colorable {n : Nat} (H : Finset (Edge n)) : Prop :=
  ∃ f : Fin n → Fin 3, ∀ e ∈ H, f e.val.1 ≠ f e.val.2

def critical {n : Nat} (H : Finset (Edge n)) : Prop :=
  ¬ colorable H ∧ ∀ e ∈ H, colorable (H.erase e)

def excess {n : Nat} (H : Finset (Edge n)) := ∑ v : Fin n, (degree H v - 3)

def active {n : Nat} (H : Finset (Edge n)) := Finset.univ.filter (fun v => 0 < degree H v)

theorem totalDegree {n : Nat} (H : Finset (Edge n)) : ∑ v : Fin n, degree H v = 2 * H.card := by
  classical
  calc
    ∑ v : Fin n, degree H v =
        ∑ v : Fin n, ∑ e ∈ H, ((if e.val.1 = v then 1 else 0) + (if e.val.2 = v then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [degree,Finset.card_filter]
      apply Finset.sum_congr rfl
      intro e he
      have apart := ne_of_lt e.property
      by_cases a : e.val.1 = v <;> by_cases b : e.val.2 = v <;> simp_all
    _ = ∑ e ∈ H, ∑ v : Fin n, ((if e.val.1 = v then 1 else 0) + (if e.val.2 = v then 1 else 0)) := Finset.sum_comm
    _ = 2 * H.card := by simp [Finset.sum_add_distrib,Nat.mul_comm]

theorem degreeLimit {n : Nat} (H : Finset (Edge n)) : 2 * H.card ≤ excess H + 3 * (active H).card := by
  rw [← totalDegree H]
  calc
    ∑ v, degree H v ≤ ∑ v, ((degree H v - 3) + (if 0 < degree H v then 3 else 0)) := by
      apply Finset.sum_le_sum
      intro v hv
      split <;> omega
    _ = excess H + 3 * (active H).card := by
      rw [Finset.sum_add_distrib,excess,active,Finset.card_filter,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro v hv
      split <;> rfl

theorem exactExcess {n : Nat} (H : Finset (Edge n)) (low : ∀ v, 3 ≤ degree H v) :
    excess H + 3*n = 2*H.card := by
  have sum : (∑ v : Fin n, ((degree H v - 3) + 3)) = ∑ v : Fin n, degree H v :=
    Finset.sum_congr rfl fun v hv => Nat.sub_add_cancel (low v)
  simpa [Finset.sum_add_distrib,excess,totalDegree,Nat.mul_comm] using sum

theorem colorableDown {n : Nat} {S H : Finset (Edge n)} (sub : S ⊆ H) (ok : colorable H) :
    colorable S := by
  obtain ⟨f,h⟩ := ok
  exact ⟨f,fun e he => h e (sub he)⟩

theorem excessMono {n : Nat} {S H : Finset (Edge n)} (sub : S ⊆ H) : excess S ≤ excess H := by
  apply Finset.sum_le_sum
  intro v hv
  apply Nat.sub_le_sub_right
  exact Finset.card_le_card (fun e he => Finset.mem_filter.mpr ⟨sub (Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩)

theorem containsCritical {n : Nat} {H : Finset (Edge n)} (bad : ¬ colorable H) :
    ∃ M ⊆ H, critical M := by
  classical
  let failed := H.powerset.filter (fun S => ¬ colorable S)
  have member : H ∈ failed := by simp [failed,bad]
  obtain ⟨M,hm,small⟩ := Finset.exists_min_image failed Finset.card ⟨H,member⟩
  obtain ⟨sub,wrong⟩ := Finset.mem_filter.mp hm
  refine ⟨M,Finset.mem_powerset.mp sub,wrong,?_⟩
  intro e he
  by_contra impossible
  have deleted : M.erase e ∈ failed := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    ((Finset.erase_subset e M).trans (Finset.mem_powerset.mp sub)),impossible⟩
  exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem he)) (small _ deleted)

theorem boundedClauses
    (density : ∀ (n : Nat) (M : Finset (Edge n)), critical M → 5*(active M).card ≤ 3*M.card+2)
    (n : Nat) (H : Finset (Edge n)) :
    ∃ F : Finset (Finset (Edge n)), (∀ Q ∈ F, Q ⊆ H ∧ Q.card ≤ 5*excess H+6) ∧
      ∀ R ⊆ H, colorable (H \ R) ↔ ∀ Q ∈ F, ¬ Disjoint Q R := by
  classical
  let F := H.powerset.filter critical
  refine ⟨F,?_,?_⟩
  · intro Q hQ
    obtain ⟨sub,crit⟩ := Finset.mem_filter.mp hQ
    have part := Finset.mem_powerset.mp sub
    have d := density _ Q crit
    have mass := degreeLimit Q
    have bound := excessMono part
    exact ⟨part,by omega⟩
  · intro R hr
    constructor
    · intro ok Q hQ apart
      obtain ⟨sub,crit⟩ := Finset.mem_filter.mp hQ
      apply crit.1 (colorableDown ?_ ok)
      intro e he
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp sub he,Finset.disjoint_left.mp apart he⟩
    · intro hits
      by_contra bad
      obtain ⟨Q,sub,crit⟩ := containsCritical bad
      have hQ : Q ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (sub.trans Finset.sdiff_subset),crit⟩
      apply hits Q hQ
      exact Finset.disjoint_left.mpr fun e he => (Finset.mem_sdiff.mp (sub he)).2

theorem mandatory {n : Nat} {H : Finset (Edge n)} (crit : critical H) (F : Finset (Finset (Edge n)))
    (sub : ∀ Q ∈ F, Q ⊆ H) (fits : ∀ R ⊆ H, colorable (H \ R) ↔ ∀ Q ∈ F, ¬ Disjoint Q R) : H ∈ F := by
  classical
  obtain ⟨Q,hQ⟩ : F.Nonempty := by
    by_contra empty
    have eq := Finset.not_nonempty_iff_eq_empty.mp empty
    have ok := (fits ∅ (by simp)).2 (by simp [eq])
    exact crit.1 (by simpa using ok)
  have reverse : H ⊆ Q := by
    intro e he
    have ok : colorable (H \ {e}) := by simpa [Finset.sdiff_singleton_eq_erase] using crit.2 e he
    have meets := (fits {e} (by simpa using he)).1 ok Q hQ
    by_contra missing
    exact meets (Finset.disjoint_left.mpr fun x hx h => missing ((Finset.mem_singleton.mp h) ▸ hx))
  exact (Finset.Subset.antisymm (sub Q hQ) reverse) ▸ hQ

abbrev PairGraph := Finset (Nat × Nat)
abbrev Within (n : Nat) (H : PairGraph) := ∀ e ∈ H, e.1 < e.2 ∧ e.2 < n
abbrev Paints (H : PairGraph) (f : Nat → Fin 3) := ∀ e ∈ H, f e.1 ≠ f e.2
def rawGood (H : PairGraph) : Prop := ∃ f, Paints H f
def rawCritical (H : PairGraph) : Prop := ¬ rawGood H ∧ ∀ e ∈ H, rawGood (H.erase e)
def rawDegree (H : PairGraph) (v : Nat) := (H.filter (fun e => e.1 = v ∨ e.2 = v)).card

def diamondEdge (n u : Nat) (i : Fin 5) : Nat × Nat :=
  match i.val with
  | 0 => (u,n+1)
  | 1 => (u,n+2)
  | 2 => (n,n+1)
  | 3 => (n,n+2)
  | _ => (n+1,n+2)

def diamondColors (a x y z : Fin 3) (i : Fin 5) : Fin 3 × Fin 3 :=
  match i.val with
  | 0 => (a,y)
  | 1 => (a,z)
  | 2 => (x,y)
  | 3 => (x,z)
  | _ => (y,z)

abbrev localRule (missing : Option (Fin 5)) (a x y z : Fin 3) :=
  ∀ i : Fin 5, some i ≠ missing → (diamondColors a x y z i).1 ≠ (diamondColors a x y z i).2

theorem forceEqual : ∀ a x y z : Fin 3, localRule none a x y z → a = x := by decide +kernel

theorem fillEqual : ∀ a : Fin 3, ∃ y z : Fin 3, localRule none a a y z := by decide +kernel

theorem fillBroken : ∀ i : Fin 5, ∀ a x : Fin 3, a ≠ x → ∃ y z : Fin 3, localRule (some i) a x y z := by
  decide +kernel

def gadget (n u : Nat) : PairGraph := Finset.univ.image (diamondEdge n u)

def expand (n u : Nat) (H : PairGraph) : PairGraph :=
  insert (0,n) ((H.erase (0,u)) ∪ gadget n u)

theorem newEdges {n u : Nat} (inside : u < n) (i : Fin 5) :
    (diamondEdge n u i).1 < (diamondEdge n u i).2 ∧ n < (diamondEdge n u i).2 ∧
      (diamondEdge n u i).2 < n+3 := by
  fin_cases i <;> simp [diamondEdge] <;> omega

theorem expandWithin {n u : Nat} {H : PairGraph} (hu : u < n) (bounded : Within n H) :
    Within (n+3) (expand n u H) := by
  intro e he
  rcases Finset.mem_insert.mp he with rfl | he
  · simp; omega
  rcases Finset.mem_union.mp he with old | new
  · obtain ⟨l,r⟩ := bounded e (Finset.mem_of_mem_erase old)
    exact ⟨l,by omega⟩
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp new
  exact ⟨(newEdges hu i).1,(newEdges hu i).2.2⟩

def newPaint (n : Nat) (f : Nat → Fin 3) (x y z : Fin 3) (v : Nat) : Fin 3 :=
  if v < n then f v else if v = n then x else if v = n+1 then y else z

theorem paintEndpoints {n u : Nat} (hu : u < n) (f : Nat → Fin 3) (x y z : Fin 3) (i : Fin 5) :
    (newPaint n f x y z (diamondEdge n u i).1, newPaint n f x y z (diamondEdge n u i).2) =
      diamondColors (f u) x y z i := by
  fin_cases i <;> simp [newPaint,diamondEdge,diamondColors,hu]

theorem readEndpoints {n u : Nat} (f : Nat → Fin 3) (i : Fin 5) :
    (f (diamondEdge n u i).1, f (diamondEdge n u i).2) = diamondColors (f u) (f n) (f (n+1)) (f (n+2)) i := by
  fin_cases i <;> rfl

theorem noExpandColor {n u : Nat} {H : PairGraph} (bad : ¬ rawGood H) : ¬ rawGood (expand n u H) := by
  rintro ⟨f,proper⟩
  have bridge := proper (0,n) (Finset.mem_insert_self ..)
  have diamond : localRule none (f u) (f n) (f (n+1)) (f (n+2)) := by
    intro i _
    have belongs : diamondEdge n u i ∈ expand n u H := Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    simpa only [← readEndpoints f i] using proper _ belongs
  have same := forceEqual _ _ _ _ diamond
  refine bad ⟨f,?_⟩
  intro e he
  by_cases eu : e = (0,u)
  · subst e; simpa [same] using bridge
  exact proper e (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eu,he⟩)))

theorem paintApart {n u : Nat} {H : PairGraph} (hu : u < n) (bounded : Within n H)
    (skip : Nat × Nat) (f : Nat → Fin 3) (x y z : Fin 3)
    (old : Paints ((H.erase (0,u)).erase skip) f)
    (bridge : (0,n) ≠ skip → f 0 ≠ x)
    (localOk : ∀ i, diamondEdge n u i ≠ skip → (diamondColors (f u) x y z i).1 ≠
      (diamondColors (f u) x y z i).2) : rawGood ((expand n u H).erase skip) := by
  refine ⟨newPaint n f x y z,?_⟩
  intro e he
  obtain ⟨kept,member⟩ := Finset.mem_erase.mp he
  rcases Finset.mem_insert.mp member with rfl | member
  · have positive : 0 < n := by omega
    simpa [newPaint,positive] using bridge kept
  rcases Finset.mem_union.mp member with before | new
  · have bounds := bounded e (Finset.mem_of_mem_erase before)
    have first : e.1 < n := by omega
    simpa [newPaint,first,bounds.2] using old e (Finset.mem_erase.mpr ⟨kept,before⟩)
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp new
    simpa only [← paintEndpoints hu f x y z i] using localOk i kept

theorem erasedEnds {H : PairGraph} {u : Nat} (bad : ¬ rawGood H) (f : Nat → Fin 3)
    (proper : Paints (H.erase (0,u)) f) : f 0 = f u := by
  by_contra apart
  refine bad ⟨f,?_⟩
  intro e he
  by_cases eq : e = (0,u)
  · simpa [eq] using apart
  · exact proper e (Finset.mem_erase.mpr ⟨eq,he⟩)

theorem expandCritical {n u : Nat} {H : PairGraph} (hu : u < n) (bounded : Within n H)
    (distinguished : (0,u) ∈ H) (criticalH : rawCritical H) : rawCritical (expand n u H) := by
  refine ⟨noExpandColor criticalH.1,?_⟩
  intro e he
  rcases Finset.mem_insert.mp he with rfl | he
  · obtain ⟨f,old⟩ := criticalH.2 _ distinguished
    obtain ⟨y,z,fill⟩ := fillEqual (f u)
    exact paintApart hu bounded _ f (f u) y z (fun v hv => old v (Finset.mem_of_mem_erase hv))
      (by simp) (fun i _ => fill i (by simp))
  rcases Finset.mem_union.mp he with original | localEdge
  · obtain ⟨notFirst,member⟩ := Finset.mem_erase.mp original
    obtain ⟨f,old⟩ := criticalH.2 e member
    obtain ⟨y,z,fill⟩ := fillEqual (f u)
    apply paintApart hu bounded e f (f u) y z
    · intro v hv
      obtain ⟨diff,prior⟩ := Finset.mem_erase.mp hv
      exact old v (Finset.mem_erase.mpr ⟨diff,Finset.mem_of_mem_erase prior⟩)
    · exact fun _ => old _ (Finset.mem_erase.mpr ⟨Ne.symm notFirst,distinguished⟩)
    · exact fun i _ => fill i (by simp)
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp localEdge
    obtain ⟨f,old⟩ := criticalH.2 _ distinguished
    obtain ⟨x,hx⟩ := exists_ne (f u)
    obtain ⟨y,z,fill⟩ := fillBroken j (f u) x (Ne.symm hx)
    apply paintApart hu bounded _ f x y z (fun v hv => old v (Finset.mem_of_mem_erase hv))
    · intro _
      rw [erasedEnds criticalH.1 f old]
      exact Ne.symm hx
    · intro i hi
      apply fill
      intro eq
      exact hi (congrArg (diamondEdge n u) (Option.some.inj eq))

def vertexPair (n : Nat) : Edge n ↪ Nat × Nat where
  toFun e := (e.val.1.val,e.val.2.val)
  inj' := by
    intro e d eq
    apply Subtype.ext
    exact Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))

def encoded (n : Nat) (H : PairGraph) : Finset (Edge n) :=
  Finset.univ.filter fun e => vertexPair n e ∈ H

theorem encodedMem {n : Nat} {H : PairGraph} (e : Edge n) :
    e ∈ encoded n H ↔ vertexPair n e ∈ H := by simp [encoded]

theorem mappedEdges {n : Nat} {H : PairGraph} (bounded : Within n H) :
    (encoded n H).map (vertexPair n) = H := by
  ext e
  rw [Finset.mem_map]
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact (encodedMem d).mp hd
  · intro he
    obtain ⟨lt,cap⟩ := bounded e he
    let d : Edge n := ⟨(⟨e.1,by omega⟩,⟨e.2,cap⟩),lt⟩
    have same : vertexPair n d = e := rfl
    exact ⟨d,(encodedMem d).2 (same ▸ he),same⟩

theorem encodedCard {n : Nat} {H : PairGraph} (bounded : Within n H) :
    (encoded n H).card = H.card := by
  simpa only [Finset.card_map] using congrArg Finset.card (mappedEdges bounded)

theorem encodedDegree {n : Nat} {H : PairGraph} (bounded : Within n H) (v : Fin n) :
    degree (encoded n H) v = rawDegree H v.val := by
  unfold degree rawDegree
  have same : ((encoded n H).filter (fun e => e.val.1 = v ∨ e.val.2 = v)).map (vertexPair n) =
      H.filter (fun e => e.1 = v.val ∨ e.2 = v.val) := by
    ext e
    simp only [Finset.mem_map,Finset.mem_filter]
    constructor
    · rintro ⟨d,⟨hd,hit⟩,rfl⟩
      exact ⟨(encodedMem d).mp hd,hit.imp (congrArg Fin.val) (congrArg Fin.val)⟩
    · intro ⟨he,on⟩
      rw [← mappedEdges bounded,Finset.mem_map] at he
      obtain ⟨d,hd,rfl⟩ := he
      exact ⟨d,⟨hd,on.imp Fin.ext Fin.ext⟩,rfl⟩
  rw [← same,Finset.card_map]

theorem rawEquiv {n : Nat} {H : PairGraph} (bounded : Within n H) :
    colorable (encoded n H) ↔ rawGood H := by
  constructor
  · rintro ⟨f,proper⟩
    let paint (v : Nat) : Fin 3 := if h : v < n then f ⟨v,h⟩ else 0
    refine ⟨paint,?_⟩
    intro e he
    rw [← mappedEdges bounded,Finset.mem_map] at he
    obtain ⟨d,hd,rfl⟩ := he
    change paint d.val.1.val ≠ paint d.val.2.val
    simpa [paint,d.val.1.isLt,d.val.2.isLt] using proper d hd
  · rintro ⟨f,proper⟩
    exact ⟨fun v => f v.val,fun e he => proper _ ((encodedMem e).mp he)⟩

theorem encodeErase {n : Nat} (H : PairGraph) (e : Edge n) :
    encoded n (H.erase (vertexPair n e)) = (encoded n H).erase e := by
  ext d
  have different : vertexPair n d ≠ vertexPair n e ↔ d ≠ e :=
    ⟨fun h eq => h (congrArg (vertexPair n) eq),fun h eq => h ((vertexPair n).injective eq)⟩
  simp only [encodedMem,Finset.mem_erase,different]

theorem criticalEquiv {n : Nat} {H : PairGraph} (bounded : Within n H) :
    critical (encoded n H) ↔ rawCritical H := by
  constructor
  · rintro ⟨bad,deleted⟩
    refine ⟨fun ok => bad ((rawEquiv bounded).2 ok),?_⟩
    intro e he
    rw [← mappedEdges bounded,Finset.mem_map] at he
    obtain ⟨d,hd,rfl⟩ := he
    apply (rawEquiv (n := n) (fun x hx => bounded x (Finset.mem_of_mem_erase hx))).1
    rw [encodeErase]
    exact deleted d hd
  · rintro ⟨bad,deleted⟩
    refine ⟨fun ok => bad ((rawEquiv bounded).1 ok),?_⟩
    intro e he
    rw [← encodeErase]
    exact (rawEquiv (n := n) (fun x hx => bounded x (Finset.mem_of_mem_erase hx))).2
      (deleted _ ((encodedMem e).mp he))

def clique : PairGraph := {(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)}

theorem cliqueWithin : Within 4 clique := by decide +kernel

set_option synthInstance.maxSize 4096 in
theorem cliqueCritical : rawCritical clique := by
  apply (criticalEquiv cliqueWithin).1
  unfold critical colorable
  decide +kernel

def bundle (n u : Nat) : PairGraph := insert (0,n) (gadget n u)

theorem gadgetList (n u : Nat) :
    gadget n u = {(u,n+1),(u,n+2),(n,n+1),(n,n+2),(n+1,n+2)} := by
  ext e
  constructor
  · rintro he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    fin_cases i <;> simp [diamondEdge]
  · intro he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨2,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨3,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨4,Finset.mem_univ _,rfl⟩

theorem bundleSize {n u : Nat} (pos : 0 < u) (inside : u < n) : (bundle n u).card = 6 := by
  simp [bundle,gadgetList,Prod.mk.injEq,show u ≠ n by omega,
    show u ≠ n+1 by omega,show n ≠ 0 by omega,show 0 ≠ n by omega]

theorem bundleDisjoint {n u : Nat} {H : PairGraph} (inside : u < n) (bounded : Within n H) :
    Disjoint (H.erase (0,u)) (bundle n u) := by
  apply Finset.disjoint_left.mpr
  intro e he member
  have cap := (bounded e (Finset.mem_of_mem_erase he)).2
  rcases Finset.mem_insert.mp member with rfl | new
  · exact (Nat.lt_irrefl n) cap
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp new
  have lim := (newEdges inside i).2.1
  omega

theorem expandUnion (n u : Nat) (H : PairGraph) :
    expand n u H = H.erase (0,u) ∪ bundle n u := by
  ext e
  simp [expand,bundle]

theorem expandSize {n u : Nat} {H : PairGraph} (pos : 0 < u) (inside : u < n) (bounded : Within n H)
    (mem : (0,u) ∈ H) : (expand n u H).card = H.card + 5 := by
  rw [expandUnion,Finset.card_union_of_disjoint (bundleDisjoint inside bounded),bundleSize pos inside,
    Finset.card_erase_of_mem mem]
  have hp := Finset.card_pos.mpr ⟨_,mem⟩
  omega

theorem rawDegreeUnion {U V : PairGraph} (disj : Disjoint U V) (v : Nat) :
    rawDegree (U ∪ V) v = rawDegree U v + rawDegree V v := by
  unfold rawDegree
  rw [Finset.filter_union,Finset.card_union_of_disjoint]
  exact disj.mono (Finset.filter_subset ..) (Finset.filter_subset ..)

theorem rawDegreeInsert {H : PairGraph} {p : Nat × Nat} (fresh : p ∉ H) (v : Nat) :
    rawDegree (insert p H) v = rawDegree H v + (if p.1 = v ∨ p.2 = v then 1 else 0) := by
  classical
  by_cases hit : p.1 = v ∨ p.2 = v <;> simp [rawDegree,Finset.filter_insert,hit,
    Finset.card_insert_of_notMem,show p ∉ H.filter (fun e => e.1 = v ∨ e.2 = v) from
      (fun h => fresh (Finset.mem_filter.mp h).1)]

theorem oldDegree {H : PairGraph} {u : Nat} (member : (0,u) ∈ H) (v : Nat) :
    rawDegree H v = rawDegree (H.erase (0,u)) v + (if 0 = v ∨ u = v then 1 else 0) := by
  have eq := rawDegreeInsert (H := H.erase (0,u)) (p := (0,u)) (by simp) v
  simpa [Finset.insert_erase member] using eq

theorem bundleAt {n u : Nat} (pos : 0 < u) (inside : u < n) (v : Nat) :
    rawDegree (bundle n u) v = if v = 0 then 1 else if v = u then 2 else
      if v = n ∨ v = n+1 ∨ v = n+2 then 3 else 0 := by
  have a : u ≠ n := by omega
  have b : u ≠ n+1 := by omega
  have c : u ≠ n+2 := by omega
  have d : 0 ≠ n := by omega
  have e : 0 ≠ u := by omega
  rw [bundle,gadgetList]
  rw [← Finset.insert_empty (a := (n+1,n+2))]
  repeat' rw [rawDegreeInsert (by simp_all [Prod.mk.injEq])]
  simp only [rawDegree,Finset.filter_empty,Finset.card_empty]
  split_ifs <;> omega

theorem beyondZero {n : Nat} {H : PairGraph} (bounded : Within n H) {v : Nat} (outside : n ≤ v) :
    rawDegree H v = 0 := by
  simp only [rawDegree,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  intro e he
  have h := bounded e he
  omega

theorem expandDegrees {n u : Nat} {H : PairGraph} (pos : 0 < u) (inside : u < n) (bounded : Within n H)
    (mem : (0,u) ∈ H) (atU : rawDegree H u = 3)
    (rangeH : ∀ v < n, 3 ≤ rawDegree H v ∧ rawDegree H v ≤ 4) :
    rawDegree (expand n u H) n = 3 ∧
      ∀ v < n+3, 3 ≤ rawDegree (expand n u H) v ∧ rawDegree (expand n u H) v ≤ 4 := by
  have eq (v : Nat) := oldDegree mem v
  have grow (v : Nat) : rawDegree (expand n u H) v = rawDegree (H.erase (0,u)) v + rawDegree (bundle n u) v := by
    rw [expandUnion,rawDegreeUnion (bundleDisjoint inside bounded)]
  have newDeg (v : Nat) (lo : n ≤ v) (hi : v < n+3) : rawDegree (expand n u H) v = 3 := by
    have z := beyondZero bounded lo
    have erase := eq v
    have casesV : v = n ∨ v = n+1 ∨ v = n+2 := by omega
    rw [grow,bundleAt pos inside,ite_eq_right (show v ≠ 0 by omega),ite_eq_right (show v ≠ u by omega),ite_eq_left casesV]
    omega
  refine ⟨newDeg n (by omega) (by omega),?_⟩
  intro v hv
  by_cases earlier : v < n
  · have old := rangeH v earlier
    have erased := eq v
    rw [grow,bundleAt pos inside]
    have beyond : ¬ (v = n ∨ v = n+1 ∨ v = n+2) := by omega
    by_cases zero : v = 0
    · have hit : 0 = v ∨ u = v := Or.inl zero.symm
      rw [ite_eq_left hit] at erased
      simp only [ite_eq_left zero]
      omega
    · by_cases current : v = u
      · have hit : 0 = v ∨ u = v := Or.inr current.symm
        rw [ite_eq_left hit] at erased
        have val : rawDegree H v = 3 := current ▸ atU
        simp only [ite_eq_right zero,ite_eq_left current]
        omega
      · have miss : ¬ (0 = v ∨ u = v) := by omega
        rw [ite_eq_right miss] at erased
        simp only [ite_eq_right zero,ite_eq_right current,ite_eq_right beyond,Nat.add_zero]
        omega
  · rw [newDeg v (by omega) hv]
    decide

theorem criticalFamily (p : Nat) : ∃ (H : PairGraph) (u : Nat), Within (3*p+4) H ∧ 0 < u ∧
    u < 3*p+4 ∧ (0,u) ∈ H ∧ rawDegree H u = 3 ∧ H.card = 5*p+6 ∧ rawCritical H ∧
    ∀ v < 3*p+4, 3 ≤ rawDegree H v ∧ rawDegree H v ≤ 4 := by
  induction p with
  | zero =>
    refine ⟨clique,1,cliqueWithin,by decide,by decide,by decide +kernel,by decide +kernel,
      by decide +kernel,cliqueCritical,?_⟩
    intro v bound
    have four : v < 4 := by omega
    interval_cases v <;> decide +kernel
  | succ p ih =>
    obtain ⟨H,u,bounded,pos,inside,edge,atU,count,crit,low⟩ := ih
    let n := 3*p+4
    have newOrder : 3*(p+1)+4 = n+3 := by dsimp [n]; omega
    rw [newOrder]
    obtain ⟨final,ranges⟩ := expandDegrees pos inside bounded edge atU low
    refine ⟨expand n u H,n,expandWithin inside bounded,by dsimp [n]; omega,by omega,
      Finset.mem_insert_self ..,final,?_,expandCritical inside bounded edge crit,ranges⟩
    rw [expandSize pos inside bounded edge,count]
    omega

theorem sharp (p : Nat) : ∃ H : Finset (Edge (3*p+4)), (∀ v, degree H v ≤ 4) ∧
    excess H = p ∧ H.card = 5*p+6 ∧ critical H ∧
    ∀ F : Finset (Finset (Edge (3*p+4))), (∀ Q ∈ F, Q ⊆ H) →
      (∀ R ⊆ H, colorable (H \ R) ↔ ∀ Q ∈ F, ¬ Disjoint Q R) → H ∈ F := by
  obtain ⟨H,u,bounded,_,_,_,_,size,crit,rangeH⟩ := criticalFamily p
  let M := encoded (3*p+4) H
  have rangeM (v : Fin (3*p+4)) : 3 ≤ degree M v ∧ degree M v ≤ 4 := by
    simpa only [M,encodedDegree bounded] using rangeH v.val v.isLt
  have count : M.card = 5*p+6 := (encodedCard bounded).trans size
  have val := exactExcess M (fun v => (rangeM v).1)
  have core : critical M := (criticalEquiv bounded).2 crit
  exact ⟨M,fun v => (rangeM v).2,by omega,count,core,mandatory core⟩

theorem filtersEqual {α : Type} {P Q : α → Prop} {dp : DecidablePred P} {dq : DecidablePred Q}
    (agree : ∀ v, P v ↔ Q v) : @Finset.filter α P dp = @Finset.filter α Q dq := by
  have same : P = Q := funext fun v => propext (agree v)
  subst Q
  have inst : dp = dq := Subsingleton.elim _ _
  subst dq
  rfl

end PEqualNP.Outside.L_lib_3014_aux

open PEqualNP.Outside.L_lib_3014_aux in
theorem PEqualNP.Outside.L_lib_3014 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let Edge := fun n : Nat => {ij : Fin n × Fin n // ij.1 < ij.2}
let deg := fun {n : Nat} (H : Finset (Edge n)) (v : Fin n) =>
  (H.filter (fun e => e.val.1 = v ∨ e.val.2 = v)).card
let ok := fun {n : Nat} (H : Finset (Edge n)) =>
  ∃ f : Fin n → Fin 3, ∀ e ∈ H, f e.val.1 ≠ f e.val.2
let critical := fun {n : Nat} (H : Finset (Edge n)) =>
  ¬ ok H ∧ ∀ e ∈ H, ok (H.erase e)
let excess := fun {n : Nat} (H : Finset (Edge n)) =>
  ∑ v : Fin n, (deg H v - 3)
let density := ∀ (n : Nat) (M : Finset (Edge n)), critical M →
  5*(Finset.univ.filter (fun v => 0 < deg M v)).card ≤ 3*M.card+2
(density → ∀ (n : Nat) (H : Finset (Edge n)),
  ∃ F : Finset (Finset (Edge n)), (∀ Q ∈ F, Q ⊆ H ∧ Q.card ≤ 5*excess H+6) ∧
    ∀ R ⊆ H, ok (H \ R) ↔ ∀ Q ∈ F, ¬ Disjoint Q R) ∧
(∀ p : Nat, ∃ H : Finset (Edge (3*p+4)), (∀ v, deg H v ≤ 4) ∧
  excess H = p ∧ H.card = 5*p+6 ∧ critical H ∧
  ∀ F : Finset (Finset (Edge (3*p+4))), (∀ Q ∈ F, Q ⊆ H) →
    (∀ R ⊆ H, ok (H \ R) ↔ ∀ Q ∈ F, ¬ Disjoint Q R) → H ∈ F) := by
  convert And.intro boundedClauses sharp using 0
  dsimp only [critical,colorable,excess,degree,active]
  congr!
  apply filtersEqual
  intro v
  congr!
