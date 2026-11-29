import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9809.SentinelBank
open scoped BigOperators
abbrev V := Fin 7
abbrev Cell := V × V
def masks : Array Nat := #[10,65,98,49,88,44,22]
def nb (r : V) : Finset V := Finset.univ.filter fun c => (masks[r.val]!).testBit c.val
def cells : Finset Cell := Finset.univ.filter fun e => e.2 ∈ nb e.1
def mate (r : V) : V := ![1,0,5,4,6,3,2] r
theorem card19 : cells.card = 19 := by decide +kernel
theorem mate_ok : ∀ r, mate r ∈ nb r := by decide +kernel
theorem mate_inj : Function.Injective mate := by
  have h : ∀ r s, mate r = mate s → r = s := by decide +kernel
  exact fun _ _ => h _ _
set_option maxHeartbeats 1000000 in
theorem linear : ∀ r s : V, r ≠ s → ((nb r) ∩ (nb s)).card ≤ 1 := by decide +kernel

def active {k : Nat} (A B : Fin k → Finset V) (R C : Finset V) : Finset (Fin k) :=
  Finset.univ.filter fun j => (A j ∩ R).Nonempty ∧ (B j ∩ C).Nonempty
def target (R C : Finset V) := ∃ r ∈ R, ∃ c ∈ C, c ∈ nb r

end PEqualNP.Outside.L_meta_9809.SentinelBank
namespace PEqualNP.Outside.L_meta_9809.AnyBank
open SentinelBank
theorem edgeFeature {k : Nat} (N : V → Finset V) (A B : Fin k → Finset V) (decode : Finset (Fin k) → Prop)
    (computes : ∀ R C, decode (active A B R C) ↔ (∃ r∈R, ∃ c∈C, c∈N r))
    (r c : V) (edge : c∈N r) : ∃ i, r∈A i ∧ c∈B i ∧ B i ⊆ N r := by
  classical
  let Z := Finset.univ \ N r
  have pos : decode (active A B {r} (insert c Z)) :=
    (computes _ _).mpr ⟨r,by simp,c,Finset.mem_insert_self _ _,edge⟩
  have neg : ¬decode (active A B {r} Z) := by
    intro hyp
    obtain ⟨u,hu,v,hv,inc⟩ := (computes _ _).mp hyp
    have eq : u = r := Finset.mem_singleton.mp hu
    exact (Finset.mem_sdiff.mp hv).2 (eq ▸ inc)
  have sub : active A B {r} Z ⊆ active A B {r} (insert c Z) := by
    intro i hi
    obtain ⟨hr,w,hw⟩ := (Finset.mem_filter.mp hi).2
    have ⟨wb,wz⟩ := Finset.mem_inter.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr,
      ⟨w,Finset.mem_inter.mpr ⟨wb,Finset.mem_insert_of_mem wz⟩⟩⟩
  have diff : ¬active A B {r} (insert c Z) ⊆ active A B {r} Z := by
    intro rev
    exact neg (Finset.Subset.antisymm rev sub ▸ pos)
  obtain ⟨i,ip,im⟩ := Finset.not_subset.mp diff
  obtain ⟨⟨u,hu⟩,v,hv⟩ := (Finset.mem_filter.mp ip).2
  have ⟨ua,ur⟩ := Finset.mem_inter.mp hu
  have ⟨vb,vc⟩ := Finset.mem_inter.mp hv
  have ha : r∈A i := (Finset.mem_singleton.mp ur) ▸ ua
  have all : B i ⊆ N r := by
    intro w wb
    by_contra wn
    have wz : w∈Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,wn⟩
    exact im (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨u,hu⟩,⟨w,Finset.mem_inter.mpr ⟨wb,wz⟩⟩⟩)
  have eq : v = c := (Finset.mem_insert.mp vc).resolve_right
    (fun vz => (Finset.mem_sdiff.mp vz).2 (all vb))
  exact ⟨i,ha,eq ▸ vb,all⟩
end PEqualNP.Outside.L_meta_9809.AnyBank
namespace PEqualNP.Outside.L_meta_9809.SevenSensors
open SentinelBank AnyBank Finset

abbrev Hood := V → Finset V
def dual (N : Hood) (c : V) : Finset V := univ.filter fun r => c ∈ N r
def square (N : Hood) := ∀ {p q a b : V}, a ∈ N p → b ∈ N p → a ∈ N q → b ∈ N q → p=q ∨ a=b
def valid (N : Hood) (m : V → V) := Function.Injective m ∧ ∀ r, m r ∈ N r
def full (N : Hood) := ∀ r c, c ∈ N r → ∃ m, valid N m ∧ m r = c
def tracks (N : Hood) (A B : Finset V) := ∀ m, valid N m →
    ∃ r, r ∈ A ∧ m r ∈ B ∧ B ⊆ N r
theorem owners (N : Hood) (sq : square N) (A B : V → Finset V) (dec : Finset V → Prop)
    (h : ∀ R C, dec (active A B R C) ↔ ∃ r∈R, ∃ c∈C, c∈N r) (j : V) :
    tracks N (A j) (B j) := by
  intro m hm
  choose who ha hb hc using fun r => edgeFeature N A B dec h r (m r) (hm.2 r)
  have inj : Function.Injective who := by
    intro r s eq
    have mr : m r ∈ B (who s) := eq ▸ hb r
    have ms : m s ∈ B (who r) := eq.symm ▸ hb s
    rcases sq (hc r (hb r)) (hc r ms) (hc s mr) (hc s (hb s)) with w|w
    · exact w
    · exact hm.1 w
  obtain ⟨r,rfl⟩ := (Finite.injective_iff_surjective.mp inj) j
  exact ⟨r,ha r,hb r,hc r⟩

theorem thick (N : Hood) (sq : square N) (allEdges : full N) (A B : Finset V)
    (many : 1 < B.card) (t : tracks N A B) (m : V → V) (hm : valid N m) :
    ∃ r ∈ A, B = N r := by
  obtain ⟨r,hr,_,sub⟩ := t m hm
  refine ⟨r,hr,Subset.antisymm sub ?_⟩
  intro c edge
  obtain ⟨p,hp,pc⟩ := allEdges r c edge
  obtain ⟨s,_,hs,other⟩ := t p hp
  have eq : r=s := by
    by_contra ne
    have small : B.card ≤ 1 := card_le_one.mpr fun a ha b hb =>
      (sq (sub ha) (sub hb) (other ha) (other hb)).resolve_left ne
    omega
  simpa only [←eq,pc] using hs

theorem thin (N : Hood) (allEdges : full N) (A B : Finset V)
    (t : tracks N A B) (z : tracks (dual N) B A) (m : V → V) (hm : valid (dual N) m)
    (c : V) (eq : B={c}) : A = dual N c := by
  obtain ⟨q,hq,_,sub⟩ := z m hm
  have qc : q=c := mem_singleton.mp (eq ▸ hq)
  subst q
  apply Subset.antisymm sub
  intro r hr
  obtain ⟨p,hp,pc⟩ := allEdges r c ((mem_filter.mp hr).2)
  obtain ⟨s,hs,hb,_⟩ := t p hp
  have sc : p s=c := mem_singleton.mp (eq ▸ hb)
  exact (hp.1 (sc.trans pc.symm)) ▸ hs

theorem flipped {N : Hood} {A B : V → Finset V} {dec : Finset V → Prop}
    (h : ∀ R C, dec (active A B R C) ↔ ∃ r∈R, ∃ c∈C, c∈N r) :
    ∀ C R, dec (active B A C R) ↔ ∃ c∈C, ∃ r∈R, r∈dual N c := by
  intro C R
  have e : active B A C R = active A B R C := by
    ext i
    simp [active,and_comm]
  rw [e,h]
  exact ⟨fun ⟨r,hr,c,hc,t⟩ => ⟨c,hc,r,hr,mem_filter.mpr ⟨mem_univ _,t⟩⟩,
    fun ⟨c,hc,r,hr,t⟩ => ⟨r,hr,c,hc,(mem_filter.mp t).2⟩⟩
def rowMatch : Fin 12 → V → V := ![![1,0,5,4,6,3,2], ![1,0,6,4,3,5,2], ![1,0,6,5,3,2,4], ![1,0,6,5,4,3,2], ![1,6,5,0,3,2,4], ![1,6,5,0,4,3,2], ![3,0,1,4,6,5,2], ![3,0,1,5,6,2,4], ![3,0,5,4,6,2,1], ![3,0,6,5,4,2,1], ![3,6,1,0,4,5,2], ![3,6,5,0,4,2,1]]
theorem rowOk (i : Fin 12) : valid nb (rowMatch i) := by
  have hi : ∀ k a b, rowMatch k a = rowMatch k b → a=b := by decide +kernel
  have he : ∀ k r, rowMatch k r ∈ nb r := by decide +kernel
  exact ⟨hi i,he i⟩
theorem rowFull : full nb := by
  have deck : ∀ r c, c ∈ nb r → ∃ i, rowMatch i r=c := by decide +kernel
  intro r c edge
  obtain ⟨i,ok⟩ := deck r c edge
  exact ⟨rowMatch i,rowOk i,ok⟩
def colMatch : Fin 12 → V → V := ![![1,0,6,5,3,2,4], ![1,0,6,4,3,5,2], ![1,0,5,4,6,3,2], ![1,0,6,5,4,3,2], ![3,0,5,4,6,2,1], ![3,0,6,5,4,2,1], ![1,2,6,0,3,5,4], ![1,2,5,0,6,3,4], ![1,6,5,0,3,2,4], ![1,6,5,0,4,3,2], ![3,2,6,0,4,5,1], ![3,6,5,0,4,2,1]]
theorem colOk (i : Fin 12) : valid (dual nb) (colMatch i) := by
  have hi : ∀ k a b, colMatch k a = colMatch k b → a=b := by decide +kernel
  have he : ∀ k r, colMatch k r ∈ (dual nb) r := by decide +kernel
  exact ⟨hi i,he i⟩
theorem colFull : full (dual nb) := by
  have deck : ∀ r c, c ∈ (dual nb) r → ∃ i, colMatch i r=c := by decide +kernel
  intro r c edge
  obtain ⟨i,ok⟩ := deck r c edge
  exact ⟨colMatch i,colOk i,ok⟩

theorem nsq : square nb := by
  intro p q a b pa pb qa qb
  by_cases h : p=q
  · exact Or.inl h
  · exact Or.inr (card_le_one.mp (linear p q h) a (mem_inter.mpr ⟨pa,qa⟩) b (mem_inter.mpr ⟨pb,qb⟩))
theorem csq : square (dual nb) := by
  intro p q a b pa pb qa qb
  exact (nsq (mem_filter.mp pa).2 (mem_filter.mp qa).2 (mem_filter.mp pb).2 (mem_filter.mp qb).2).symm
theorem featureOptions (A B : V → Finset V) (dec : Finset V → Prop)
    (h : ∀ R C, dec (active A B R C) ↔ target R C) (j : V) :
    (∃ r, A j = {r} ∧ B j = nb r) ∨ (∃ c, A j = dual nb c ∧ B j = {c}) ∨
    (∃ r c, c ∈ nb r ∧ A j = dual nb c ∧ B j = nb r) := by
  have row := owners nb nsq A B dec h j
  have col := owners (dual nb) csq B A dec (flipped h) j
  by_cases few : (B j).card ≤ 1
  · obtain ⟨r,_,mc,_⟩ := row (rowMatch 0) (rowOk 0)
    have sing : B j = {rowMatch 0 r} := by
      ext c
      exact ⟨fun hc => mem_singleton.mpr (card_le_one.mp few _ hc _ mc),fun hc => (mem_singleton.mp hc) ▸ mc⟩
    exact Or.inr (Or.inl ⟨_,thin nb rowFull _ _ row col _ (colOk 0) _ sing,sing⟩)
  · obtain ⟨r,hr,bs⟩ := thick nb nsq rowFull _ _ (by omega) row _ (rowOk 0)
    by_cases tiny : (A j).card ≤ 1
    · have sing : A j = {r} := by
        ext v
        exact ⟨fun hv => mem_singleton.mpr (card_le_one.mp tiny _ hv _ hr),fun hv => (mem_singleton.mp hv) ▸ hr⟩
      exact Or.inl ⟨r,sing,bs⟩
    · obtain ⟨c,hc,as'⟩ := thick (dual nb) csq colFull _ _ (by omega) col _ (colOk 0)
      exact Or.inr (Or.inr ⟨r,c,bs ▸ hc,as',bs⟩)
end PEqualNP.Outside.L_meta_9809.SevenSensors
namespace PEqualNP.Outside.L_meta_9809.SensorAtlas
open Finset
abbrev V := Fin 7
abbrev I := Fin 33
abbrev K := Fin 24
abbrev Obs := Finset V × Finset V
def left : I → Finset V := ![{0},{1},{2},{3},{4},{5},{6},{1,3},{0,2,6},{5,6},{0,4,5},{3,4,6},{2,3,5},{1,2,4},{0,2,6},{0,4,5},{1,3},{1,2,4},{0,2,6},{2,3,5},{1,2,4},{1,3},{3,4,6},{2,3,5},{0,4,5},{3,4,6},{1,2,4},{5,6},{0,4,5},{2,3,5},{0,2,6},{5,6},{3,4,6}]
def right : I → Finset V := ![{1,3},{0,6},{1,5,6},{0,4,5},{3,4,6},{2,3,5},{1,2,4},{0},{1},{2},{3},{4},{5},{6},{1,3},{1,3},{0,6},{0,6},{1,5,6},{1,5,6},{1,5,6},{0,4,5},{0,4,5},{0,4,5},{3,4,6},{3,4,6},{3,4,6},{2,3,5},{2,3,5},{2,3,5},{1,2,4},{1,2,4},{1,2,4}]
def neigh : V → Finset V := ![{1,3},{0,6},{1,5,6},{0,4,5},{3,4,6},{2,3,5},{1,2,4}]
def lit (x : I) (v : Obs) : Bool := decide ((left x ∩ v.1).Nonempty ∧ (right x ∩ v.2).Nonempty)
def value (v : Obs) : Prop := ∃ r ∈ v.1, ∃ c ∈ v.2, c ∈ neigh r
instance (v : Obs) : Decidable (value v) := by unfold value; infer_instance
def group (r : V) : List I := (![[0,8,14,15],[1,7,16,17],[2,12,18,19,20],[3,11,21,22,23],[4,13,24,25,26],[5,10,27,28,29],[6,9,30,31,32]] : Fin 7 → List I) r
def digits : Array (Array Nat) := #[#[0,1,2,3,4,5,6,1,0,6,5,3,2,4,0,0,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6],#[0,1,2,3,4,5,6,1,0,6,5,3,2,4,0,5,1,4,0,2,4,1,3,2,5,3,4,6,5,2,0,6,3],#[0,1,2,3,4,5,6,1,0,6,4,3,5,2,0,0,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6],#[0,1,2,3,4,5,6,1,0,6,4,3,5,2,0,4,1,2,0,5,2,1,3,5,4,3,2,6,4,5,0,6,3],#[0,1,2,3,4,5,6,1,0,5,4,6,3,2,0,0,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6],#[0,1,2,3,4,5,6,1,0,5,4,6,3,2,0,4,1,2,0,3,2,1,6,3,4,6,2,5,4,3,0,5,6],#[0,1,2,3,4,5,6,1,0,6,5,4,3,2,0,0,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6],#[0,1,2,3,4,5,6,1,0,6,5,4,3,2,0,5,1,2,0,3,2,1,4,3,5,4,2,6,5,3,0,6,4],#[0,1,2,3,4,5,6,3,0,5,4,6,2,1,0,0,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6],#[0,1,2,3,4,5,6,3,0,5,4,6,2,1,0,4,3,1,0,2,1,3,6,2,4,6,1,5,4,2,0,5,6],#[0,1,2,3,4,5,6,3,0,6,5,4,2,1,0,0,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6],#[0,1,2,3,4,5,6,3,0,6,5,4,2,1,0,5,3,1,0,2,1,3,4,2,5,4,1,6,5,2,0,6,4],#[0,1,2,3,4,5,6,1,2,6,0,3,5,4,0,0,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6],#[0,1,2,3,4,5,6,1,2,6,0,3,5,4,2,0,1,4,2,5,4,1,3,5,0,3,4,6,0,5,2,6,3],#[0,1,2,3,4,5,6,1,2,5,0,6,3,4,0,0,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6],#[0,1,2,3,4,5,6,1,2,5,0,6,3,4,2,0,1,4,2,3,4,1,6,3,0,6,4,5,0,3,2,5,6],#[0,1,2,3,4,5,6,1,6,5,0,3,2,4,0,0,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6],#[0,1,2,3,4,5,6,1,6,5,0,3,2,4,6,0,1,4,6,2,4,1,3,2,0,3,4,5,0,2,6,5,3],#[0,1,2,3,4,5,6,1,6,5,0,4,3,2,0,0,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6],#[0,1,2,3,4,5,6,1,6,5,0,4,3,2,6,0,1,2,6,3,2,1,4,3,0,4,2,5,0,3,6,5,4],#[0,1,2,3,4,5,6,3,2,6,0,4,5,1,0,0,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6],#[0,1,2,3,4,5,6,3,2,6,0,4,5,1,2,0,3,1,2,5,1,3,4,5,0,4,1,6,0,5,2,6,4],#[0,1,2,3,4,5,6,3,6,5,0,4,2,1,0,0,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6],#[0,1,2,3,4,5,6,3,6,5,0,4,2,1,6,0,3,1,6,2,1,3,4,2,0,4,1,5,0,2,6,5,4]]
def addr (p : K) (i : I) := (digits[p.val]!)[i.val]!
def compatible (i j : I) := (#[7230667518,8519475069,6901829371,3709265783,3903673327,5477198303,901493951,8575057781,1071857338,134217119,7532919758,941619111,7633891283,8470454249,7515880122,8304671438,8587632501,8521572201,7514328762,8042827475,8520847081,8575182709,4246726439,8037853011,8204014542,4173321127,8471303145,5502921119,7633594830,7641491923,1073460410,939521183,1035990183] : Array Nat)[i.val]!.testBit j.val

theorem groups : ∀ (r : V) (x : I), addr 0 x = r.val → x∈group r := by decide +kernel
set_option maxHeartbeats 2500000 in
theorem clash : ∀ i j, compatible i j = false → ∃ p, addr p i = addr p j := by decide +kernel

def banks : List V → List (List I)
  | [] => [[]]
  | r::rs => (banks rs).flatMap fun tail =>
      ((group r).filter fun x => tail.all (compatible x)).map (fun x => x::tail)
theorem bank_mem (f : V → I) (hf : ∀ r, f r ∈ group r)
    (sep : ∀ r s, r ≠ s → compatible (f r) (f s)=true) :
    ∀ rs : List V, rs.Nodup → rs.map f ∈ banks rs := by
  intro rs nd
  induction rs with
  | nil => simp [banks]
  | cons r rs ih =>
    have no := List.nodup_cons.mp nd
    apply List.mem_flatMap.mpr
    refine ⟨rs.map f,ih no.2,List.mem_map.mpr ⟨f r,?_,rfl⟩⟩
    refine List.mem_filter.mpr ⟨hf r,List.all_eq_true.mpr ?_⟩
    intro x mem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    exact sep r s fun eq => no.1 (eq ▸ hs)
def order : List V := [0,1,2,3,4,5,6]
def cuts : List (Obs × Obs) := [(({1,3}, {1,2}), ({2}, {5})),(({5,6}, {0}), ({3}, {5})),(({1}, {4}), ({3}, {0})),(({5,6}, {0}), ({3}, {4}))]
theorem cut_true : ∀ t ∈ cuts, ¬value t.1 ∧ value t.2 := by
  have test : cuts.all (fun t => decide (¬value t.1 ∧ value t.2)) = true := by decide +kernel
  exact fun t h => of_decide_eq_true (List.all_eq_true.mp test t h)

def endpoint (bank : List I) : Bool :=
  bank.all (fun i => decide (i.val < 7)) || bank.all (fun i => decide (7 ≤ i.val ∧ i.val < 14)) ||
    cuts.any fun c => bank.all fun i => lit i c.1 == lit i c.2
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem atlas : (banks order).all endpoint = true := by decide +kernel
theorem all_index : ∀ r : V, r∈order := by decide +kernel
def probes : K → V → Obs × Obs := ![![(({0}, {0,2,4,5,6}),({0}, {0,1,2,4,5,6})),(({1}, {1,2,3,4,5}),({1}, {0,1,2,3,4,5})),(({2}, {0,2,3,4}),({2}, {0,2,3,4,5})),(({3}, {1,2,3,6}),({3}, {1,2,3,4,6})),(({4}, {0,1,2,5}),({4}, {0,1,2,5,6})),(({5}, {0,1,4,6}),({5}, {0,1,3,4,6})),(({6}, {0,3,5,6}),({6}, {0,2,3,5,6}))],![(({1,3,4,5}, {1}),({0,1,3,4,5}, {1})),(({0,2,4,5,6}, {0}),({0,1,2,4,5,6}, {0})),(({0,1,4,6}, {5}),({0,1,2,4,6}, {5})),(({0,1,2,5}, {4}),({0,1,2,3,5}, {4})),(({0,3,5,6}, {6}),({0,3,4,5,6}, {6})),(({1,2,3,6}, {3}),({1,2,3,5,6}, {3})),(({0,1,2,3,4}, {2}),({0,1,2,3,4,6}, {2}))],![(({0}, {0,2,4,5,6}),({0}, {0,1,2,4,5,6})),(({1}, {1,2,3,4,5}),({1}, {0,1,2,3,4,5})),(({2}, {0,2,3,4}),({2}, {0,2,3,4,6})),(({3}, {1,2,3,6}),({3}, {1,2,3,4,6})),(({4}, {0,1,2,5}),({4}, {0,1,2,3,5})),(({5}, {0,1,4,6}),({5}, {0,1,4,5,6})),(({6}, {0,3,5,6}),({6}, {0,2,3,5,6}))],![(({1,3,4,5}, {1}),({0,1,3,4,5}, {1})),(({0,2,4,5,6}, {0}),({0,1,2,4,5,6}, {0})),(({0,3,5,6}, {6}),({0,2,3,5,6}, {6})),(({0,1,2,5}, {4}),({0,1,2,3,5}, {4})),(({1,2,3,6}, {3}),({1,2,3,4,6}, {3})),(({0,1,4,6}, {5}),({0,1,4,5,6}, {5})),(({0,1,2,3,4}, {2}),({0,1,2,3,4,6}, {2}))],![(({0}, {0,2,4,5,6}),({0}, {0,1,2,4,5,6})),(({1}, {1,2,3,4,5}),({1}, {0,1,2,3,4,5})),(({2}, {0,2,3,4}),({2}, {0,2,3,4,6})),(({3}, {1,2,3,6}),({3}, {1,2,3,5,6})),(({4}, {0,1,2,5}),({4}, {0,1,2,3,5})),(({5}, {0,1,4,6}),({5}, {0,1,2,4,6})),(({6}, {0,3,5,6}),({6}, {0,3,4,5,6}))],![(({1,3,4,5}, {1}),({0,1,3,4,5}, {1})),(({0,2,4,5,6}, {0}),({0,1,2,4,5,6}, {0})),(({0,3,5,6}, {6}),({0,2,3,5,6}, {6})),(({0,1,4,6}, {5}),({0,1,3,4,6}, {5})),(({1,2,3,6}, {3}),({1,2,3,4,6}, {3})),(({0,1,2,3,4}, {2}),({0,1,2,3,4,5}, {2})),(({0,1,2,5}, {4}),({0,1,2,5,6}, {4}))],![(({0}, {0,2,4,5,6}),({0}, {0,1,2,4,5,6})),(({1}, {1,2,3,4,5}),({1}, {0,1,2,3,4,5})),(({2}, {0,2,3,4}),({2}, {0,2,3,4,6})),(({3}, {1,2,3,6}),({3}, {1,2,3,5,6})),(({4}, {0,1,2,5}),({4}, {0,1,2,4,5})),(({5}, {0,1,4,6}),({5}, {0,1,3,4,6})),(({6}, {0,3,5,6}),({6}, {0,2,3,5,6}))],![(({1,3,4,5}, {1}),({0,1,3,4,5}, {1})),(({0,2,4,5,6}, {0}),({0,1,2,4,5,6}, {0})),(({0,3,5,6}, {6}),({0,2,3,5,6}, {6})),(({0,1,4,6}, {5}),({0,1,3,4,6}, {5})),(({0,1,2,5}, {4}),({0,1,2,4,5}, {4})),(({1,2,3,6}, {3}),({1,2,3,5,6}, {3})),(({0,1,2,3,4}, {2}),({0,1,2,3,4,6}, {2}))],![(({0}, {0,2,4,5,6}),({0}, {0,1,2,4,5,6})),(({1}, {1,2,3,4,5}),({1}, {1,2,3,4,5,6})),(({2}, {0,2,3,4}),({2}, {0,2,3,4,5})),(({3}, {1,2,3,6}),({3}, {0,1,2,3,6})),(({4}, {0,1,2,5}),({4}, {0,1,2,3,5})),(({5}, {0,1,4,6}),({5}, {0,1,2,4,6})),(({6}, {0,3,5,6}),({6}, {0,3,4,5,6}))],![(({1,3,4,5}, {1}),({0,1,3,4,5}, {1})),(({0,3,5,6}, {6}),({0,1,3,5,6}, {6})),(({0,1,4,6}, {5}),({0,1,2,4,6}, {5})),(({0,2,4,5,6}, {0}),({0,2,3,4,5,6}, {0})),(({1,2,3,6}, {3}),({1,2,3,4,6}, {3})),(({0,1,2,3,4}, {2}),({0,1,2,3,4,5}, {2})),(({0,1,2,5}, {4}),({0,1,2,5,6}, {4}))],![(({0}, {0,2,4,5,6}),({0}, {0,1,2,4,5,6})),(({1}, {1,2,3,4,5}),({1}, {1,2,3,4,5,6})),(({2}, {0,2,3,4}),({2}, {0,2,3,4,5})),(({3}, {1,2,3,6}),({3}, {0,1,2,3,6})),(({4}, {0,1,2,5}),({4}, {0,1,2,4,5})),(({5}, {0,1,4,6}),({5}, {0,1,3,4,6})),(({6}, {0,3,5,6}),({6}, {0,2,3,5,6}))],![(({1,3,4,5}, {1}),({0,1,3,4,5}, {1})),(({0,3,5,6}, {6}),({0,1,3,5,6}, {6})),(({0,1,4,6}, {5}),({0,1,2,4,6}, {5})),(({0,2,4,5,6}, {0}),({0,2,3,4,5,6}, {0})),(({0,1,2,5}, {4}),({0,1,2,4,5}, {4})),(({1,2,3,6}, {3}),({1,2,3,5,6}, {3})),(({0,1,2,3,4}, {2}),({0,1,2,3,4,6}, {2}))],![(({0}, {0,2,4,5,6}),({0}, {0,2,3,4,5,6})),(({1}, {1,2,3,4,5}),({1}, {0,1,2,3,4,5})),(({2}, {0,2,3,4}),({2}, {0,1,2,3,4})),(({3}, {1,2,3,6}),({3}, {1,2,3,4,6})),(({4}, {0,1,2,5}),({4}, {0,1,2,5,6})),(({5}, {0,1,4,6}),({5}, {0,1,4,5,6})),(({6}, {0,3,5,6}),({6}, {0,2,3,5,6}))],![(({1,2,3,6}, {3}),({0,1,2,3,6}, {3})),(({0,2,4,5,6}, {0}),({0,1,2,4,5,6}, {0})),(({1,3,4,5}, {1}),({1,2,3,4,5}, {1})),(({0,1,2,5}, {4}),({0,1,2,3,5}, {4})),(({0,3,5,6}, {6}),({0,3,4,5,6}, {6})),(({0,1,4,6}, {5}),({0,1,4,5,6}, {5})),(({0,1,2,3,4}, {2}),({0,1,2,3,4,6}, {2}))],![(({0}, {0,2,4,5,6}),({0}, {0,2,3,4,5,6})),(({1}, {1,2,3,4,5}),({1}, {0,1,2,3,4,5})),(({2}, {0,2,3,4}),({2}, {0,1,2,3,4})),(({3}, {1,2,3,6}),({3}, {1,2,3,5,6})),(({4}, {0,1,2,5}),({4}, {0,1,2,5,6})),(({5}, {0,1,4,6}),({5}, {0,1,2,4,6})),(({6}, {0,3,5,6}),({6}, {0,3,4,5,6}))],![(({1,2,3,6}, {3}),({0,1,2,3,6}, {3})),(({0,2,4,5,6}, {0}),({0,1,2,4,5,6}, {0})),(({1,3,4,5}, {1}),({1,2,3,4,5}, {1})),(({0,1,4,6}, {5}),({0,1,3,4,6}, {5})),(({0,3,5,6}, {6}),({0,3,4,5,6}, {6})),(({0,1,2,3,4}, {2}),({0,1,2,3,4,5}, {2})),(({0,1,2,5}, {4}),({0,1,2,5,6}, {4}))],![(({0}, {0,2,4,5,6}),({0}, {0,2,3,4,5,6})),(({1}, {1,2,3,4,5}),({1}, {0,1,2,3,4,5})),(({2}, {0,2,3,4}),({2}, {0,2,3,4,5})),(({3}, {1,2,3,6}),({3}, {1,2,3,4,6})),(({4}, {0,1,2,5}),({4}, {0,1,2,5,6})),(({5}, {0,1,4,6}),({5}, {0,1,2,4,6})),(({6}, {0,3,5,6}),({6}, {0,1,3,5,6}))],![(({1,2,3,6}, {3}),({0,1,2,3,6}, {3})),(({0,2,4,5,6}, {0}),({0,1,2,4,5,6}, {0})),(({0,1,4,6}, {5}),({0,1,2,4,6}, {5})),(({0,1,2,5}, {4}),({0,1,2,3,5}, {4})),(({0,3,5,6}, {6}),({0,3,4,5,6}, {6})),(({0,1,2,3,4}, {2}),({0,1,2,3,4,5}, {2})),(({1,3,4,5}, {1}),({1,3,4,5,6}, {1}))],![(({0}, {0,2,4,5,6}),({0}, {0,2,3,4,5,6})),(({1}, {1,2,3,4,5}),({1}, {0,1,2,3,4,5})),(({2}, {0,2,3,4}),({2}, {0,2,3,4,6})),(({3}, {1,2,3,6}),({3}, {1,2,3,5,6})),(({4}, {0,1,2,5}),({4}, {0,1,2,4,5})),(({5}, {0,1,4,6}),({5}, {0,1,2,4,6})),(({6}, {0,3,5,6}),({6}, {0,1,3,5,6}))],![(({1,2,3,6}, {3}),({0,1,2,3,6}, {3})),(({0,2,4,5,6}, {0}),({0,1,2,4,5,6}, {0})),(({0,3,5,6}, {6}),({0,2,3,5,6}, {6})),(({0,1,4,6}, {5}),({0,1,3,4,6}, {5})),(({0,1,2,5}, {4}),({0,1,2,4,5}, {4})),(({0,1,2,3,4}, {2}),({0,1,2,3,4,5}, {2})),(({1,3,4,5}, {1}),({1,3,4,5,6}, {1}))],![(({0}, {0,2,4,5,6}),({0}, {0,2,3,4,5,6})),(({1}, {1,2,3,4,5}),({1}, {1,2,3,4,5,6})),(({2}, {0,2,3,4}),({2}, {0,1,2,3,4})),(({3}, {1,2,3,6}),({3}, {0,1,2,3,6})),(({4}, {0,1,2,5}),({4}, {0,1,2,4,5})),(({5}, {0,1,4,6}),({5}, {0,1,4,5,6})),(({6}, {0,3,5,6}),({6}, {0,2,3,5,6}))],![(({1,2,3,6}, {3}),({0,1,2,3,6}, {3})),(({0,3,5,6}, {6}),({0,1,3,5,6}, {6})),(({1,3,4,5}, {1}),({1,2,3,4,5}, {1})),(({0,2,4,5,6}, {0}),({0,2,3,4,5,6}, {0})),(({0,1,2,5}, {4}),({0,1,2,4,5}, {4})),(({0,1,4,6}, {5}),({0,1,4,5,6}, {5})),(({0,1,2,3,4}, {2}),({0,1,2,3,4,6}, {2}))],![(({0}, {0,2,4,5,6}),({0}, {0,2,3,4,5,6})),(({1}, {1,2,3,4,5}),({1}, {1,2,3,4,5,6})),(({2}, {0,2,3,4}),({2}, {0,2,3,4,5})),(({3}, {1,2,3,6}),({3}, {0,1,2,3,6})),(({4}, {0,1,2,5}),({4}, {0,1,2,4,5})),(({5}, {0,1,4,6}),({5}, {0,1,2,4,6})),(({6}, {0,3,5,6}),({6}, {0,1,3,5,6}))],![(({1,2,3,6}, {3}),({0,1,2,3,6}, {3})),(({0,3,5,6}, {6}),({0,1,3,5,6}, {6})),(({0,1,4,6}, {5}),({0,1,2,4,6}, {5})),(({0,2,4,5,6}, {0}),({0,2,3,4,5,6}, {0})),(({0,1,2,5}, {4}),({0,1,2,4,5}, {4})),(({0,1,2,3,4}, {2}),({0,1,2,3,4,5}, {2})),(({1,3,4,5}, {1}),({1,3,4,5,6}, {1}))]]
private theorem p0 : ∀ r : V, ¬value (probes 0 r).1 ∧ value (probes 0 r).2 := by decide +kernel
private theorem q0 : ∀ (r : V) (i : I), lit i (probes 0 r).1 ≠ lit i (probes 0 r).2 → addr 0 i = r.val := by decide +kernel
private theorem p1 : ∀ r : V, ¬value (probes 1 r).1 ∧ value (probes 1 r).2 := by decide +kernel
private theorem q1 : ∀ (r : V) (i : I), lit i (probes 1 r).1 ≠ lit i (probes 1 r).2 → addr 1 i = r.val := by decide +kernel
private theorem p2 : ∀ r : V, ¬value (probes 2 r).1 ∧ value (probes 2 r).2 := by decide +kernel
private theorem q2 : ∀ (r : V) (i : I), lit i (probes 2 r).1 ≠ lit i (probes 2 r).2 → addr 2 i = r.val := by decide +kernel
private theorem p3 : ∀ r : V, ¬value (probes 3 r).1 ∧ value (probes 3 r).2 := by decide +kernel
private theorem q3 : ∀ (r : V) (i : I), lit i (probes 3 r).1 ≠ lit i (probes 3 r).2 → addr 3 i = r.val := by decide +kernel
private theorem p4 : ∀ r : V, ¬value (probes 4 r).1 ∧ value (probes 4 r).2 := by decide +kernel
private theorem q4 : ∀ (r : V) (i : I), lit i (probes 4 r).1 ≠ lit i (probes 4 r).2 → addr 4 i = r.val := by decide +kernel
private theorem p5 : ∀ r : V, ¬value (probes 5 r).1 ∧ value (probes 5 r).2 := by decide +kernel
private theorem q5 : ∀ (r : V) (i : I), lit i (probes 5 r).1 ≠ lit i (probes 5 r).2 → addr 5 i = r.val := by decide +kernel
private theorem p6 : ∀ r : V, ¬value (probes 6 r).1 ∧ value (probes 6 r).2 := by decide +kernel
private theorem q6 : ∀ (r : V) (i : I), lit i (probes 6 r).1 ≠ lit i (probes 6 r).2 → addr 6 i = r.val := by decide +kernel
private theorem p7 : ∀ r : V, ¬value (probes 7 r).1 ∧ value (probes 7 r).2 := by decide +kernel
private theorem q7 : ∀ (r : V) (i : I), lit i (probes 7 r).1 ≠ lit i (probes 7 r).2 → addr 7 i = r.val := by decide +kernel
private theorem p8 : ∀ r : V, ¬value (probes 8 r).1 ∧ value (probes 8 r).2 := by decide +kernel
private theorem q8 : ∀ (r : V) (i : I), lit i (probes 8 r).1 ≠ lit i (probes 8 r).2 → addr 8 i = r.val := by decide +kernel
private theorem p9 : ∀ r : V, ¬value (probes 9 r).1 ∧ value (probes 9 r).2 := by decide +kernel
private theorem q9 : ∀ (r : V) (i : I), lit i (probes 9 r).1 ≠ lit i (probes 9 r).2 → addr 9 i = r.val := by decide +kernel
private theorem p10 : ∀ r : V, ¬value (probes 10 r).1 ∧ value (probes 10 r).2 := by decide +kernel
private theorem q10 : ∀ (r : V) (i : I), lit i (probes 10 r).1 ≠ lit i (probes 10 r).2 → addr 10 i = r.val := by decide +kernel
private theorem p11 : ∀ r : V, ¬value (probes 11 r).1 ∧ value (probes 11 r).2 := by decide +kernel
private theorem q11 : ∀ (r : V) (i : I), lit i (probes 11 r).1 ≠ lit i (probes 11 r).2 → addr 11 i = r.val := by decide +kernel
private theorem p12 : ∀ r : V, ¬value (probes 12 r).1 ∧ value (probes 12 r).2 := by decide +kernel
private theorem q12 : ∀ (r : V) (i : I), lit i (probes 12 r).1 ≠ lit i (probes 12 r).2 → addr 12 i = r.val := by decide +kernel
private theorem p13 : ∀ r : V, ¬value (probes 13 r).1 ∧ value (probes 13 r).2 := by decide +kernel
private theorem q13 : ∀ (r : V) (i : I), lit i (probes 13 r).1 ≠ lit i (probes 13 r).2 → addr 13 i = r.val := by decide +kernel
private theorem p14 : ∀ r : V, ¬value (probes 14 r).1 ∧ value (probes 14 r).2 := by decide +kernel
private theorem q14 : ∀ (r : V) (i : I), lit i (probes 14 r).1 ≠ lit i (probes 14 r).2 → addr 14 i = r.val := by decide +kernel
private theorem p15 : ∀ r : V, ¬value (probes 15 r).1 ∧ value (probes 15 r).2 := by decide +kernel
private theorem q15 : ∀ (r : V) (i : I), lit i (probes 15 r).1 ≠ lit i (probes 15 r).2 → addr 15 i = r.val := by decide +kernel
private theorem p16 : ∀ r : V, ¬value (probes 16 r).1 ∧ value (probes 16 r).2 := by decide +kernel
private theorem q16 : ∀ (r : V) (i : I), lit i (probes 16 r).1 ≠ lit i (probes 16 r).2 → addr 16 i = r.val := by decide +kernel
private theorem p17 : ∀ r : V, ¬value (probes 17 r).1 ∧ value (probes 17 r).2 := by decide +kernel
private theorem q17 : ∀ (r : V) (i : I), lit i (probes 17 r).1 ≠ lit i (probes 17 r).2 → addr 17 i = r.val := by decide +kernel
private theorem p18 : ∀ r : V, ¬value (probes 18 r).1 ∧ value (probes 18 r).2 := by decide +kernel
private theorem q18 : ∀ (r : V) (i : I), lit i (probes 18 r).1 ≠ lit i (probes 18 r).2 → addr 18 i = r.val := by decide +kernel
private theorem p19 : ∀ r : V, ¬value (probes 19 r).1 ∧ value (probes 19 r).2 := by decide +kernel
private theorem q19 : ∀ (r : V) (i : I), lit i (probes 19 r).1 ≠ lit i (probes 19 r).2 → addr 19 i = r.val := by decide +kernel
private theorem p20 : ∀ r : V, ¬value (probes 20 r).1 ∧ value (probes 20 r).2 := by decide +kernel
private theorem q20 : ∀ (r : V) (i : I), lit i (probes 20 r).1 ≠ lit i (probes 20 r).2 → addr 20 i = r.val := by decide +kernel
private theorem p21 : ∀ r : V, ¬value (probes 21 r).1 ∧ value (probes 21 r).2 := by decide +kernel
private theorem q21 : ∀ (r : V) (i : I), lit i (probes 21 r).1 ≠ lit i (probes 21 r).2 → addr 21 i = r.val := by decide +kernel
private theorem p22 : ∀ r : V, ¬value (probes 22 r).1 ∧ value (probes 22 r).2 := by decide +kernel
private theorem q22 : ∀ (r : V) (i : I), lit i (probes 22 r).1 ≠ lit i (probes 22 r).2 → addr 22 i = r.val := by decide +kernel
private theorem p23 : ∀ r : V, ¬value (probes 23 r).1 ∧ value (probes 23 r).2 := by decide +kernel
private theorem q23 : ∀ (r : V) (i : I), lit i (probes 23 r).1 ≠ lit i (probes 23 r).2 → addr 23 i = r.val := by decide +kernel
theorem probeTruth (p : K) : ∀ r, ¬value (probes p r).1 ∧ value (probes p r).2 := by
  fin_cases p
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6
  · exact p7
  · exact p8
  · exact p9
  · exact p10
  · exact p11
  · exact p12
  · exact p13
  · exact p14
  · exact p15
  · exact p16
  · exact p17
  · exact p18
  · exact p19
  · exact p20
  · exact p21
  · exact p22
  · exact p23
theorem probeIndex (p : K) : ∀ r i, lit i (probes p r).1 ≠ lit i (probes p r).2 → addr p i = r.val := by
  fin_cases p
  · exact q0
  · exact q1
  · exact q2
  · exact q3
  · exact q4
  · exact q5
  · exact q6
  · exact q7
  · exact q8
  · exact q9
  · exact q10
  · exact q11
  · exact q12
  · exact q13
  · exact q14
  · exact q15
  · exact q16
  · exact q17
  · exact q18
  · exact q19
  · exact q20
  · exact q21
  · exact q22
  · exact q23
end PEqualNP.Outside.L_meta_9809.SensorAtlas
namespace PEqualNP.Outside.L_meta_9809.SensorAtlas
open Finset
def bits (f : V → I) (v : Obs) : Finset V := univ.filter fun j => lit (f j) v
theorem different (f : V → I) (D : Finset V → Prop) (h : ∀ x, D (bits f x) ↔ value x)
    (a b : Obs) (lo : ¬value a) (hi : value b) : ∃ j, lit (f j) a ≠ lit (f j) b := by
  classical
  by_contra! same
  have eq : bits f a = bits f b := by
    ext j
    simp only [bits,mem_filter,mem_univ,true_and,same]
  exact lo ((h a).mp (eq.symm ▸ (h b).mpr hi))

theorem addrSmall : ∀ p i, addr p i < 7 := by decide +kernel
def owner (p : K) (i : I) : V := ⟨addr p i,addrSmall p i⟩
theorem classifyIDs (f : V → I) (D : Finset V → Prop)
    (h : ∀ x, D (bits f x) ↔ value x) :
    (∀ j, (f j).val < 7) ∨ (∀ j, 7 ≤ (f j).val ∧ (f j).val < 14) := by
  classical
  have sur (p : K) : Function.Surjective (fun j => owner p (f j)) := by
    intro r
    obtain ⟨lo,hi⟩ := probeTruth p r
    obtain ⟨j,diff⟩ := different f D h _ _ lo hi
    exact ⟨j,Fin.ext (probeIndex p r (f j) diff)⟩
  have inj (p : K) : Function.Injective (fun j => owner p (f j)) :=
    Finite.injective_iff_surjective.mpr (sur p)
  choose pick hp using sur 0
  have pi : Function.Injective pick := by
    intro r s eq
    exact (hp r).symm.trans ((congrArg (fun j => owner 0 (f j)) eq).trans (hp s))
  have po : Function.Surjective pick := Finite.injective_iff_surjective.mp pi
  let g (r : V) := f (pick r)
  have gp (r : V) : g r ∈ group r := groups r _ (congrArg Fin.val (hp r))
  have comp (r s : V) (ne : r≠s) : compatible (g r) (g s)=true := by
    cases e : compatible (g r) (g s) with
    | true => rfl
    | false =>
      obtain ⟨p,eq⟩ := clash _ _ e
      exact False.elim (ne (pi (inj p (Fin.ext eq))))
  have bm := bank_mem g gp comp order (by decide +kernel)
  have ok := List.all_eq_true.mp atlas (order.map g) bm
  simp only [endpoint,Bool.or_eq_true] at ok
  rcases ok with (rows|cols)|bad
  · left
    intro j
    obtain ⟨r,rfl⟩ := po j
    exact of_decide_eq_true (List.all_eq_true.mp rows _ (List.mem_map.mpr ⟨r,all_index r,rfl⟩))
  · right
    intro j
    obtain ⟨r,rfl⟩ := po j
    exact of_decide_eq_true (List.all_eq_true.mp cols _ (List.mem_map.mpr ⟨r,all_index r,rfl⟩))
  · obtain ⟨t,ht,eq⟩ := List.any_eq_true.mp bad
    obtain ⟨lo,hi⟩ := cut_true t ht
    obtain ⟨j,hj⟩ := different f D h _ _ lo hi
    obtain ⟨r,rfl⟩ := po j
    exact False.elim (hj (beq_iff_eq.mp (List.all_eq_true.mp eq _ (List.mem_map.mpr ⟨r,all_index r,rfl⟩))))
end PEqualNP.Outside.L_meta_9809.SensorAtlas

namespace PEqualNP.Outside.L_meta_9809.PhysicalSensors
open SentinelBank AnyBank SevenSensors Finset
abbrev SA := SensorAtlas.I
theorem nb_ok : ∀ r, SensorAtlas.neigh r = nb r := by decide +kernel
theorem rowLabels : ∀ r, ∃ i : SA, SensorAtlas.left i={r} ∧ SensorAtlas.right i=nb r := by decide +kernel
theorem colLabels : ∀ c, ∃ i : SA, SensorAtlas.left i=dual nb c ∧ SensorAtlas.right i={c} := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem crossLabels : ∀ r c, c∈nb r →
    ∃ i : SA, SensorAtlas.left i=dual nb c ∧ SensorAtlas.right i=nb r := by decide +kernel
theorem rowsOnly : ∀ i : SA, i.val < 7 → ∃ r : V,
    SensorAtlas.left i={r} ∧ SensorAtlas.right i=nb r := by decide +kernel
theorem colsOnly : ∀ i : SA, 7 ≤ i.val → i.val < 14 → ∃ c : V,
    SensorAtlas.left i=dual nb c ∧ SensorAtlas.right i={c} := by decide +kernel

theorem exactSeven (A B : V → Finset V) (dec : Finset V → Prop)
    (h : ∀ R C, dec (active A B R C) ↔ target R C) :
    (∀ r, ∃ j, A j = {r} ∧ B j=nb r) ∨
    (∀ c, ∃ j, A j = dual nb c ∧ B j={c}) := by
  classical
  have enc (j : V) : ∃ i : SA, A j=SensorAtlas.left i ∧ B j=SensorAtlas.right i := by
    rcases featureOptions A B dec h j with ⟨r,a,b⟩|⟨c,a,b⟩|⟨r,c,edge,a,b⟩
    · obtain ⟨i,la,lb⟩ := rowLabels r
      exact ⟨i,a.trans la.symm,b.trans lb.symm⟩
    · obtain ⟨i,la,lb⟩ := colLabels c
      exact ⟨i,a.trans la.symm,b.trans lb.symm⟩
    · obtain ⟨i,la,lb⟩ := crossLabels r c edge
      exact ⟨i,a.trans la.symm,b.trans lb.symm⟩
  choose f af bf using enc
  have model (v : SensorAtlas.Obs) : dec (SensorAtlas.bits f v) ↔ SensorAtlas.value v := by
    have vs : SensorAtlas.bits f v = active A B v.1 v.2 := by
      ext i
      simp only [SensorAtlas.bits,active,SensorAtlas.lit,mem_filter,mem_univ,true_and,decide_eq_true_eq,af,bf]
    rw [vs,h]
    simp only [target,SensorAtlas.value,nb_ok]
  rcases SensorAtlas.classifyIDs f dec model with l|rr
  · left
    intro r
    obtain ⟨j,a,_,_⟩ := edgeFeature nb A B dec h r (mate r) (mate_ok r)
    obtain ⟨q,ea,eb⟩ := rowsOnly _ (l j)
    have aq := (af j).trans ea
    have eq : r=q := mem_singleton.mp (aq ▸ a)
    exact ⟨j,eq.symm ▸ aq,eq.symm ▸ (bf j).trans eb⟩
  · right
    intro c
    let r := colMatch 0 c
    have er : r ∈ dual nb c := (colOk 0).2 c
    obtain ⟨j,a,_,_⟩ := edgeFeature (dual nb) B A dec (flipped h) c r er
    obtain ⟨q,ea,eb⟩ := colsOnly _ (rr j).1 (rr j).2
    have bq := (bf j).trans eb
    have eq : c=q := mem_singleton.mp (bq ▸ a)
    exact ⟨j,eq.symm ▸ (af j).trans ea,eq.symm ▸ bq⟩
end PEqualNP.Outside.L_meta_9809.PhysicalSensors
