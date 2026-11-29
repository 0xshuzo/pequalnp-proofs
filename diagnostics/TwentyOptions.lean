import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9838.SentinelBank
open scoped BigOperators
abbrev V := Fin 20
abbrev Cell := V × V
def masks : Array Nat := #[131233,262466,524934,1293,2584,5170,10340,20680,41360,82720,165440,330880,661760,274945,549888,51203,102404,204810,409620,819240]
def nb (r : V) : Finset V := Finset.univ.filter fun c => (masks[r.val]!).testBit c.val
def cells : Finset Cell := Finset.univ.filter fun e => e.2 ∈ nb e.1
def mate (r : V) : V := ![7,6,19,0,4,5,2,12,8,14,17,10,11,9,13,1,15,16,18,3] r
theorem card95 : cells.card = 95 := by decide +kernel
theorem mate_ok : ∀ r, mate r ∈ nb r := by decide +kernel
theorem mate_inj : Function.Injective mate := by
  have h : ∀ r s, mate r = mate s → r = s := by decide +kernel
  exact fun _ _ => h _ _
set_option maxHeartbeats 1000000 in
theorem linear : ∀ r s : V, r ≠ s → ((nb r) ∩ (nb s)).card ≤ 1 := by decide +kernel

def active {k : Nat} (A B : Fin k → Finset V) (R C : Finset V) : Finset (Fin k) :=
  Finset.univ.filter fun j => (A j ∩ R).Nonempty ∧ (B j ∩ C).Nonempty
def target (R C : Finset V) := ∃ r ∈ R, ∃ c ∈ C, c ∈ nb r

end PEqualNP.Outside.L_meta_9838.SentinelBank
namespace PEqualNP.Outside.L_meta_9838.AnyBank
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
end PEqualNP.Outside.L_meta_9838.AnyBank
namespace PEqualNP.Outside.L_meta_9838.SevenSensors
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
def rowMatch : Fin 8 → V → V := ![![0,18,2,8,9,10,5,14,13,16,6,7,17,12,19,11,15,1,4,3], ![5,18,1,2,4,12,6,3,7,8,9,10,19,0,13,11,16,17,14,15], ![7,18,19,10,11,1,2,6,4,9,15,16,8,13,14,0,12,3,17,5], ![17,6,9,8,3,5,13,7,15,14,10,11,12,0,19,1,2,16,4,18], ![0,1,7,3,4,10,6,14,8,5,17,18,11,9,13,15,12,16,2,19], ![17,8,2,0,9,1,5,6,4,16,15,7,19,18,10,11,12,13,14,3], ![7,1,19,0,11,4,5,12,15,8,6,16,17,9,10,14,2,13,18,3], ![17,8,19,2,9,5,11,7,13,14,6,16,12,18,10,0,15,1,4,3]]
set_option maxHeartbeats 2000000 in
theorem rowOk (i : Fin 8) : valid nb (rowMatch i) := by
  have hi : ∀ k a b, rowMatch k a = rowMatch k b → a=b := by decide +kernel
  have he : ∀ k r, rowMatch k r ∈ nb r := by decide +kernel
  exact ⟨hi i,he i⟩
set_option maxHeartbeats 2000000 in
theorem rowFull : full nb := by
  have deck : ∀ r c, c ∈ nb r → ∃ i, rowMatch i r=c := by decide +kernel
  intro r c edge
  obtain ⟨i,ok⟩ := deck r c edge
  exact ⟨rowMatch i,rowOk i,ok⟩
def colMatch : Fin 8 → V → V := ![![0,17,2,19,18,6,10,11,3,4,5,15,13,8,7,16,9,12,1,14], ![13,2,3,7,4,0,6,8,9,10,11,15,5,14,18,19,16,17,1,12], ![15,5,6,17,8,19,7,0,12,9,3,4,16,13,14,10,11,18,1,2], ![13,15,16,4,18,5,1,7,3,2,10,11,12,6,9,8,17,0,19,14], ![0,1,18,3,4,9,6,2,8,13,5,12,16,14,7,15,17,10,11,19], ![3,5,2,19,8,6,7,11,1,4,14,15,16,17,18,10,9,0,13,12], ![3,1,16,19,5,6,10,0,9,13,14,4,7,17,15,8,11,12,18,2], ![15,17,3,19,18,5,10,7,1,4,14,6,12,8,9,16,11,0,13,2]]
set_option maxHeartbeats 2000000 in
theorem colOk (i : Fin 8) : valid (dual nb) (colMatch i) := by
  have hi : ∀ k a b, colMatch k a = colMatch k b → a=b := by decide +kernel
  have he : ∀ k r, colMatch k r ∈ (dual nb) r := by decide +kernel
  exact ⟨hi i,he i⟩
set_option maxHeartbeats 2000000 in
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
end PEqualNP.Outside.L_meta_9838.SevenSensors
