import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace PEqualNP.Outside.L_lib_25660

open Classical

abbrev V (n : Nat) := Fin n

noncomputable def edges {n} (G : SimpleGraph (V n)) :=
  (Finset.univ : Finset (V n × V n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)

noncomputable def leaves {n} (G : SimpleGraph (V n)) :=
  Finset.univ.filter (fun u => (Finset.univ.filter (fun v => G.Adj u v)).card = 1)

def pin {n} (C H : Finset (V n)) (u : V n) :=
  if u ∈ H then 2 else if u ∈ C then 1 else 0

def Legal {n} (G : SimpleGraph (V n)) (C H : Finset (V n)) (x : V n → V n → Nat) :=
  (∀ u v, G.Adj u v → x u v ≤ 2 ∧ 2 ≤ x u v + x v u) ∧
  (∀ u v z, G.Adj u v → G.Adj u z → v ≠ z → 2 ≤ x u v + x u z) ∧
  ∀ i ∈ leaves G, ∀ j, G.Adj i j → x i j = pin C H i

def Shape {n} (G : SimpleGraph (V n)) (U : Finset (V n)) (F : Finset (V n × V n)) :=
  F ⊆ (edges G).filter (fun e => e.1 ∈ U ∧ e.2 ∈ U) ∧ F.card + 1 = U.card ∧
  ∀ A : Finset (V n), A ⊆ U → A.Nonempty → A ≠ U →
    ∃ e ∈ F, (e.1 ∈ A ∧ e.2 ∉ A) ∨ (e.2 ∈ A ∧ e.1 ∉ A)

def Forest {n} (G : SimpleGraph (V n)) (C H : Finset (V n))
    (U : V n → Finset (V n)) (F : V n → Finset (V n × V n)) :=
  (∀ i ∈ H, i ∈ U i ∧ Disjoint (U i) (C.erase i) ∧ Shape G (U i) (F i)) ∧
  (∀ i ∈ H, ∀ j ∈ H, i ≠ j → Disjoint (U i) (U j))

def load {n} (H : Finset (V n)) (U : V n → Finset (V n))
    (F : V n → Finset (V n × V n)) (e : V n × V n) :=
  2 + (H.filter (fun i => e.1 ∈ U i ∧ e ∉ F i)).card +
    (H.filter (fun i => e.2 ∈ U i ∧ e ∉ F i)).card

private theorem upParent {n} {G : SimpleGraph (V n)} {U F} (s : Shape G U F)
    {r : V n} (hr : r ∈ U) :
    ∃ p : V n → V n, p r = r ∧
      ∀ e ∈ F, (p e.1 = e.2 ↔ p e.2 ≠ e.1) := by
  classical
  let good (A : Finset (V n)) (T : Finset (V n × V n)) (p : V n → V n) :=
    r ∈ A ∧ A ⊆ U ∧ T ⊆ F ∧ T.card + 1 = A.card ∧ p r = r ∧
    (∀ a ∈ A, p a ∈ A) ∧ ∀ e ∈ T,
      e.1 ∈ A ∧ e.2 ∈ A ∧ (p e.1 = e.2 ↔ p e.2 ≠ e.1)
  let rec grow (A T p) (h : good A T p) : ∃ q : V n → V n, q r = r ∧
      ∀ e ∈ F, (q e.1 = e.2 ↔ q e.2 ≠ e.1) := by
    obtain ⟨hra,ha,ht,hcard,hroot,hmap,hor⟩ := h
    by_cases heq : A = U
    · subst A
      have eqt : T = F := Finset.eq_of_subset_of_card_le ht (by have := s.2.1; omega)
      subst T
      exact ⟨p,hroot,fun e he => (hor e he).2.2⟩
    obtain ⟨e,he,hcross⟩ := s.2.2 A ha ⟨r,hra⟩ heq
    have ends := (Finset.mem_filter.mp (s.1 he)).2
    have step (b a : V n) (hb : b ∉ A) (hbU : b ∈ U) (haa : a ∈ A)
        (hab : e = (a,b) ∨ e = (b,a)) : ∃ q : V n → V n, q r = r ∧
        ∀ f ∈ F, (q f.1 = f.2 ↔ q f.2 ≠ f.1) := by
      let q := fun v => if v = b then a else p v
      have keep {v} (hv : v ∈ A) : q v = p v := by
        have ne : v ≠ b := fun eq => hb (eq ▸ hv)
        simp [q,ne]
      have hnT : e ∉ T := by
        intro h
        have ⟨hx,hy,_⟩ := hor _ h
        rcases hab with rfl | rfl <;> contradiction
      have hnew : good (insert b A) (insert e T) q := by
        refine ⟨Finset.mem_insert_of_mem hra, Finset.insert_subset hbU ha,
          Finset.insert_subset he ht, by simp [hb,hnT,hcard], (keep hra).trans hroot, ?_, ?_⟩
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · simp [q,haa]
          · rw [keep hv]; exact Finset.mem_insert_of_mem (hmap _ hv)
        · intro f hf
          rcases Finset.mem_insert.mp hf with rfl | hf
          · have nab : p a ≠ b := fun h => hb (h ▸ hmap a haa)
            have qb : q b = a := by simp [q]
            rcases hab with rfl | rfl <;> simp [haa,keep haa,qb,nab]
          · obtain ⟨hx,hy,hh⟩ := hor _ hf
            exact ⟨Finset.mem_insert_of_mem hx, Finset.mem_insert_of_mem hy, by rwa [keep hx,keep hy]⟩
      have hlt : A.card < U.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ha, heq⟩)
      exact grow _ _ _ hnew
    rcases hcross with ⟨h₁,h₂⟩ | ⟨h₂,h₁⟩
    · exact step _ _ h₂ ends.2 h₁ (Or.inl rfl)
    · exact step _ _ h₁ ends.1 h₂ (Or.inr rfl)
  termination_by U.card - A.card
  decreasing_by simp [Finset.card_insert_of_notMem hb]; omega
  exact grow {r} ∅ id (by simp [good,hr])

private theorem upUnique {n} {G : SimpleGraph (V n)} {u v z}
    (hu : u ∈ leaves G) (hv : G.Adj u v) (hz : G.Adj u z) : v = z := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hu).2
  have mem (t) (h : G.Adj u t) : t = a := Finset.mem_singleton.mp
    (ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  exact (mem _ hv).trans (mem _ hz).symm

private theorem upSeparate {n} (hn : 3 ≤ n) {G : SimpleGraph (V n)} (hg : G.Connected)
    {u v} (h : G.Adj u v) (hu : u ∈ leaves G) (hv : v ∈ leaves G) : False := by
  have stay {a b : V n} (p : G.Walk a b) (ha : a = u ∨ a = v) : b = u ∨ b = v := by
    induction p with
    | nil => exact ha
    | cons h' _ ih =>
      apply ih
      rcases ha with rfl | rfl
      · exact Or.inr (upUnique hu h' h)
      · exact Or.inl (upUnique hv h' h.symm)
  have sub : Finset.univ ⊆ ({u,v} : Finset (V n)) := by
    intro a _
    simpa using stay (hg u a).some (Or.inl rfl)
  have := Finset.card_le_card sub
  simp [V,h.ne] at this
  omega

theorem upper {n} (hn : 3 ≤ n) (G : SimpleGraph (V n)) (hg : G.Connected)
    (C H : Finset (V n)) (hc : H ⊆ C) (hl : C ⊆ leaves G)
    (U : V n → Finset (V n)) (F : V n → Finset (V n × V n)) (hf : Forest G C H U F) :
    ∃ x, Legal G C H x ∧ ∀ e ∈ edges G, x e.1 e.2 + x e.2 e.1 ≤ load H U F e := by
  classical
  choose p hp using fun (i : {i // i ∈ H}) => upParent (hf.1 i i.2).2.2 (hf.1 i i.2).1
  let inside (u : V n) := ∃ i ∈ H, u ∈ U i
  let down (u v : V n) := ∃ i : {i // i ∈ H}, u ∈ U i ∧ p i u = v ∧
    ((u,v) ∈ F i ∨ (v,u) ∈ F i)
  let y (u v : V n) := if down u v then 0 else if inside u then 2 else 1
  have unique {u i j} (hi : i ∈ H) (hj : j ∈ H) (a : u ∈ U i) (b : u ∈ U j) : i = j := by
    by_contra ne
    exact Finset.disjoint_left.mp (hf.2 i hi j hj ne) a b
  have din {u v} (h : down u v) : inside u := by
    obtain ⟨i,a,_⟩ := h
    exact ⟨i,i.2,a⟩
  have dpar {u v i} (hi : i ∈ H) (hu : u ∈ U i) (d : down u v) : p ⟨i,hi⟩ u = v := by
    obtain ⟨⟨j,hj⟩,a,b,_⟩ := d
    obtain rfl := unique hi hj hu a
    exact b
  have pair {u v z} (hne : v ≠ z) : 2 ≤ y u v + y u z := by
    by_cases a : down u v
    · obtain ⟨i,hi,hu⟩ := din a
      have b : ¬down u z := fun b => hne ((dpar hi hu a).symm.trans (dpar hi hu b))
      simp [y,a,b,din a]
    · by_cases b : down u z
      · simp [y,a,b,din b]
      · simp [y,a,b]; split_ifs <;> decide
  have ordered {u v : V n} (he : (u,v) ∈ edges G) :
      2 ≤ y u v + y v u ∧ y u v + y v u ≤ load H U F (u,v) := by
    by_cases tree : ∃ i ∈ H, (u,v) ∈ F i
    · obtain ⟨i,hi,heF⟩ := tree
      have ends := (Finset.mem_filter.mp ((hf.1 i hi).2.2.1 heF)).2
      have iu : inside u := ⟨i,hi,ends.1⟩
      have iv : inside v := ⟨i,hi,ends.2⟩
      have du : down u v ↔ p ⟨i,hi⟩ u = v :=
        ⟨dpar hi ends.1, fun h => ⟨⟨i,hi⟩,ends.1,h,Or.inl heF⟩⟩
      have dv : down v u ↔ p ⟨i,hi⟩ v = u :=
        ⟨dpar hi ends.2, fun h => ⟨⟨i,hi⟩,ends.2,h,Or.inr heF⟩⟩
      have hor := (hp ⟨i,hi⟩).2 (u,v) heF
      change p ⟨i,hi⟩ u = v ↔ p ⟨i,hi⟩ v ≠ u at hor
      by_cases a : p ⟨i,hi⟩ u = v
      · simp [y,du,dv,iv,a,hor.mp a,load]; omega
      · have b : p ⟨i,hi⟩ v = u := by tauto
        simp [y,du,dv,iu,a,b,load]; omega
    · have nor (i) (hi : i ∈ H) : (v,u) ∉ F i := by
        intro rev
        have lt₁ := (Finset.mem_filter.mp he).2.1
        have lt₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp ((hf.1 i hi).2.2.1 rev)).1).2.1
        exact (lt_asymm lt₁ lt₂)
      have nd : ¬ down u v ∧ ¬ down v u := by
        constructor <;> rintro ⟨i,_,_,a|a⟩
        · exact tree ⟨i,i.2,a⟩
        · exact nor i i.2 a
        · exact nor i i.2 a
        · exact tree ⟨i,i.2,a⟩
      have pos {a} (h : inside a) : 0 < (H.filter fun i => a ∈ U i ∧ (u,v) ∉ F i).card := by
        obtain ⟨i,hi,ha⟩ := h
        exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,ha,fun he' => tree ⟨i,hi,he'⟩⟩⟩
      simp only [y,nd.1,nd.2,ite_false,load]
      split_ifs <;> first | (have := pos (a := u); have := pos (a := v); grind) | omega
  let cold (u : V n) := u ∈ leaves G ∧ u ∉ C
  let x (u v : V n) := if cold u then 0 else if cold v then 2 else y u v
  have sep {u v} (ha : G.Adj u v) : u ∈ leaves G → v ∉ leaves G := upSeparate hn hg ha
  have adjust {u v} (ha : G.Adj u v) : x u v + x v u = 2 ∨ x u v + x v u = y u v + y v u := by
    have no : cold u → ¬cold v := fun a b => sep ha a.1 b.1
    unfold x; split_ifs <;> grind
  have base {u v} (ha : G.Adj u v) : 2 ≤ y u v + y v u := by
    rcases lt_or_gt_of_ne ha.ne with huv | hvu
    · exact (ordered (Finset.mem_filter.mpr ⟨Finset.mem_univ _,huv,ha⟩)).1
    · rw [Nat.add_comm]; exact (ordered (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvu,ha.symm⟩)).1
  refine ⟨x,⟨?_,?_,?_⟩,?_⟩
  · intro u v ha
    exact ⟨by unfold x y; split_ifs <;> decide, by rcases adjust ha with h | h <;> rw [h]; exact base ha⟩
  · intro u v z hv hz ne
    have a : ¬cold u := fun h => ne (upUnique h.1 hv hz)
    have := pair (u := u) ne
    simp only [x,a,ite_false]; split_ifs <;> omega
  · intro u hu v ha
    have nv : ¬cold v := fun h => sep ha hu h.1
    by_cases hh : u ∈ H
    · have huU := (hf.1 u hh).1
      have nd : ¬down u v := fun d => ha.ne ((hp ⟨u,hh⟩).1.symm.trans (dpar hh huU d))
      have iu : inside u := ⟨u,hh,huU⟩
      simp [x,nv,cold,hc hh,y,nd,iu,pin,hh]
    · by_cases cc : u ∈ C
      · have out : ¬inside u := by
          rintro ⟨i,hi,huU⟩
          exact Finset.disjoint_left.mp (hf.1 i hi).2.1 huU
            (Finset.mem_erase.mpr ⟨fun e => hh (e ▸ hi),cc⟩)
        have nd : ¬down u v := fun h => out (din h)
        simp [x,nv,cold,cc,y,nd,out,pin,hh]
      · simp [x,cold,hu,cc,pin,hh]
  · rintro ⟨u,v⟩ he
    have ha := (Finset.mem_filter.mp he).2.2
    rcases adjust ha with h | h <;> rw [h]
    · unfold load; omega
    · exact (ordered he).2

private def lowerEdge {n} (u v : V n) := if u < v then (u,v) else (v,u)

private theorem lowerSym {n} (u v : V n) : lowerEdge u v = lowerEdge v u := by
  rcases lt_trichotomy u v with h | rfl | h
  · simp [lowerEdge,h,not_lt_of_gt h]
  · rfl
  · simp [lowerEdge,h,not_lt_of_gt h]

private theorem lowerEnds {n} {u v : V n} :
    lowerEdge u v = (u,v) ∨ lowerEdge u v = (v,u) := by
  unfold lowerEdge
  split <;> simp

private theorem lowerShape {n} {G : SimpleGraph (V n)} {S T u v}
    (s : Shape G S T) (hu : u ∈ S) (hv : v ∉ S) (a : G.Adj u v) :
    Shape G (insert v S) (insert (lowerEdge u v) T) := by
  classical
  let e := lowerEdge u v
  have ends : e = (u,v) ∨ e = (v,u) := lowerEnds
  have memE : e ∈ edges G := by
    have hne := a.ne
    dsimp [e, lowerEdge, edges]
    split_ifs with h
    · simp [h, a]
    · simp [lt_of_le_of_ne (le_of_not_gt h) hne.symm, a.symm]
  have fresh : e ∉ T := by
    intro h
    have h' := (Finset.mem_filter.mp (s.1 h)).2
    rcases ends with h | h <;> simp_all
  change Shape G (insert v S) (insert e T)
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · apply Finset.mem_filter.mpr
      refine ⟨memE, ?_⟩
      rcases ends with h | h <;> simp [h, hu]
    · obtain ⟨hE, h₁, h₂⟩ := Finset.mem_filter.mp (s.1 hf)
      exact Finset.mem_filter.mpr ⟨hE, Finset.mem_insert_of_mem h₁, Finset.mem_insert_of_mem h₂⟩
  · rw [Finset.card_insert_of_notMem fresh, Finset.card_insert_of_notMem hv, s.2.1]
  · intro A hA hn hp
    by_cases hcross : (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A)
    · refine ⟨e, Finset.mem_insert_self .., ?_⟩
      rcases ends with h | h <;> simpa [h, or_comm] using hcross
    have memiff : u ∈ A ↔ v ∈ A := by tauto
    have hne : (A ∩ S).Nonempty := by
      obtain ⟨z,hz⟩ := hn
      rcases Finset.mem_insert.mp (hA hz) with rfl | hs
      · exact ⟨u, Finset.mem_inter.mpr ⟨memiff.mpr hz,hu⟩⟩
      · exact ⟨z, Finset.mem_inter.mpr ⟨hz,hs⟩⟩
    have hproper : A ∩ S ≠ S := by
      intro h
      have sub : S ⊆ A := by
        intro z hz
        exact (Finset.mem_inter.mp (by rwa [h] : z ∈ A ∩ S)).1
      exact hp (Finset.Subset.antisymm hA (Finset.insert_subset (memiff.mp (sub hu)) sub))
    obtain ⟨f,hf,cut⟩ := s.2.2 (A ∩ S) Finset.inter_subset_right hne hproper
    have ⟨h₁,h₂⟩ := (Finset.mem_filter.mp (s.1 hf)).2
    exact ⟨f, Finset.mem_insert_of_mem hf, by simpa [h₁,h₂] using cut⟩

private def lowerInv {n} (G : SimpleGraph (V n)) (H : Finset (V n))
    (x : V n → V n → Nat) (U : V n → Finset (V n)) (F : V n → Finset (V n × V n)) :=
  ∀ i ∈ H, ∀ u ∈ U i, ∀ v, G.Adj u v → x u v < 2 → lowerEdge u v ∈ F i

private theorem lowerGrow {n} {G : SimpleGraph (V n)} {C H x}
    (hl : C ⊆ leaves G) (hx : Legal G C H x) (U F)
    (fo : Forest G C H U F) (inv : lowerInv G H x U F)
    (i u v : V n) (hi : i ∈ H) (hu : u ∈ U i) (hv : ∀ j ∈ H, v ∉ U j)
    (a : G.Adj u v) (z : x v u = 0) :
    ∃ U' F', Forest G C H U' F' ∧ lowerInv G H x U' F' ∧
      H.biUnion U ⊂ H.biUnion U' := by
  classical
  let e := lowerEdge u v
  let U' := fun j => if j = i then insert v (U j) else U j
  let F' := fun j => if j = i then insert e (F j) else F j
  have bigger (j) : U j ⊆ U' j := by
    by_cases h : j = i <;> simp [U', h]
  have vc : v ∉ C := by
    intro h
    have hh := hx.2.2 v (hl h) u a.symm
    by_cases h' : v ∈ H <;> simp [pin,h,h',z] at hh
  refine ⟨U',F',⟨?_,?_⟩,?_,?_⟩
  · intro j hj
    obtain ⟨hr,hd,hs⟩ := fo.1 j hj
    by_cases h : j = i
    · subst j
      simp only [U', F', ite_true]
      exact ⟨Finset.mem_insert_of_mem hr, Finset.disjoint_left.mpr (by
        intro b hb hc
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact vc (Finset.mem_erase.mp hc).2
        · exact Finset.disjoint_left.mp hd hb hc),
        lowerShape hs hu (hv i hi) a⟩
    · simpa [U',F',h] using fo.1 j hj
  · intro j hj k hk hne
    have dis := Finset.disjoint_left.mp (fo.2 j hj k hk hne)
    apply Finset.disjoint_left.mpr
    intro b hb hc
    by_cases h : j = i <;> by_cases h' : k = i <;> simp_all only [U', ite_true, ite_false, Finset.mem_insert]
    all_goals grind
  · intro j hj b hb w aw hw
    by_cases h : j = i
    · subst j
      simp only [U', ite_true, Finset.mem_insert, eq_self] at hb
      simp only [F', ite_true, Finset.mem_insert, eq_self]
      rcases hb with rfl | hb
      · have eq : w = u := by
          by_contra ne
          have := hx.2.1 _ w u aw a.symm ne
          omega
        subst w
        exact Or.inl (lowerSym ..)
      · exact Or.inr (inv i hi b hb w aw hw)
    · simp [U',h] at hb
      simpa [F',h] using inv j hj b hb w aw hw
  · apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_,?_⟩
    · intro b hb
      obtain ⟨j,hj,hb⟩ := Finset.mem_biUnion.mp hb
      exact Finset.mem_biUnion.mpr ⟨j,hj,bigger j hb⟩
    · intro he
      have h : v ∈ H.biUnion U' := Finset.mem_biUnion.mpr ⟨i,hi,by simp [U']⟩
      obtain ⟨j,hj,hb⟩ := Finset.mem_biUnion.mp (he ▸ h : v ∈ H.biUnion U)
      exact hv j hj hb

private def lowerClosed {n} (G : SimpleGraph (V n)) (H : Finset (V n))
    (x : V n → V n → Nat) (U : V n → Finset (V n)) :=
  ∀ i ∈ H, ∀ u ∈ U i, ∀ v, G.Adj u v → x v u = 0 → ∃ j ∈ H, v ∈ U j

private theorem lowerSide {n} {G : SimpleGraph (V n)} {C H U F x}
    (fo : Forest G C H U F) (inv : lowerInv G H x U F)
    (cl : lowerClosed G H x U) {u v} (a : G.Adj u v) (e) (he : e = lowerEdge u v) :
    let d := (H.filter (fun i => u ∈ U i ∧ e ∉ F i)).card
    d ≤ 1 ∧ (0 < d → 2 ≤ x u v ∧ 1 ≤ x v u) := by
  classical
  dsimp only
  constructor
  · apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hui,_⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,huj,_⟩ := Finset.mem_filter.mp hj
    by_contra ne
    exact Finset.disjoint_left.mp (fo.2 i hi j hj ne) hui huj
  · intro hd
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hd
    obtain ⟨hi,hu,hf⟩ := Finset.mem_filter.mp hi
    constructor
    · by_contra! h
      exact hf (he ▸ inv i hi u hu v a h)
    · by_contra! h
      have z : x v u = 0 := by omega
      obtain ⟨j,hj,hv⟩ := cl i hi u hu v a z
      have hfj := inv j hj v hv u a.symm (by omega)
      rw [lowerSym v u, ← he] at hfj
      have ends := (Finset.mem_filter.mp ((fo.1 j hj).2.2.1 hfj)).2
      have huj : u ∈ U j := by
        rcases (lowerEnds (u := u) (v := v)) with h | h <;> simp_all
      by_cases eq : i = j
      · exact hf (eq ▸ hfj)
      · exact Finset.disjoint_left.mp (fo.2 i hi j hj eq) hu huj

private theorem lowerLoop {n} {G : SimpleGraph (V n)} {C H x}
    (hl : C ⊆ leaves G) (hx : Legal G C H x) (U F)
    (fo : Forest G C H U F) (inv : lowerInv G H x U F) :
    ∃ U' F', Forest G C H U' F' ∧ ∀ e ∈ edges G, load H U' F' e ≤ x e.1 e.2 + x e.2 e.1 := by
  classical
  by_cases cl : lowerClosed G H x U
  · refine ⟨U,F,fo,?_⟩
    intro ⟨u,v⟩ he
    obtain ⟨ltuv,a⟩ := (Finset.mem_filter.mp he).2
    have eq : (u,v) = lowerEdge u v := by simp [lowerEdge,ltuv]
    have h₁ := lowerSide fo inv cl a (u,v) eq
    have h₂ := lowerSide fo inv cl a.symm (u,v) (eq.trans (lowerSym ..))
    have h₃ := (hx.1 u v a).2
    unfold load
    dsimp only at h₁ h₂ ⊢
    omega
  · unfold lowerClosed at cl
    push Not at cl
    obtain ⟨i,hi,u,hu,v,a,z,hv⟩ := cl
    obtain ⟨U',F',fo',inv',hsub⟩ := lowerGrow hl hx U F fo inv i u v hi hu hv a z
    exact lowerLoop hl hx U' F' fo' inv'
termination_by n - (H.biUnion U).card
decreasing_by
  have hlt := Finset.card_lt_card hsub
  have hle := Finset.card_le_univ (H.biUnion U')
  simp [V] at hle
  omega

theorem lower {n} (hn : 3 ≤ n) (G : SimpleGraph (V n)) (hg : G.Connected)
    (C H : Finset (V n)) (hc : H ⊆ C) (hl : C ⊆ leaves G) (x : V n → V n → Nat)
    (hx : Legal G C H x) :
    ∃ U F, Forest G C H U F ∧ ∀ e ∈ edges G, load H U F e ≤ x e.1 e.2 + x e.2 e.1 := by
  classical
  clear hn hg
  apply lowerLoop hl hx (fun i => {i}) (fun _ => ∅)
  · constructor
    · intro i hi
      simp only [Finset.mem_singleton_self, true_and, Finset.disjoint_singleton_left,
        Finset.notMem_erase, Shape, Finset.empty_subset, Finset.card_empty, Finset.card_singleton,
        zero_add]
      refine ⟨not_false, ?_⟩
      intro A hA hnA hne
      obtain h | h := Finset.subset_singleton_iff.mp hA
      · exact (hnA.ne_empty h).elim
      · exact (hne h).elim
    · intro i hi j hj hij
      simpa using hij
  · intro i hi u hu v a h
    obtain rfl := Finset.mem_singleton.mp hu
    have he := hx.2.2 _ (hl (hc hi)) v a
    simp [pin,hi] at he
    omega

noncomputable def cost {n} (G : SimpleGraph (V n)) (w : V n × V n → Nat)
    (U : Finset (V n)) (F : Finset (V n × V n)) :=
  ∑ e ∈ edges G, if e ∈ F then 0 else
    w e * ((if e.1 ∈ U then 1 else 0) + (if e.2 ∈ U then 1 else 0))

private theorem totalCost {n} (G : SimpleGraph (V n)) (w : V n × V n → Nat)
    (H : Finset (V n)) (U : V n → Finset (V n)) (F : V n → Finset (V n × V n)) :
    ∑ e ∈ edges G, w e * load H U F e =
    2 * (∑ e ∈ edges G, w e) + ∑ i ∈ H, cost G w (U i) (F i) := by
  classical
  unfold cost
  rw [Finset.sum_comm (s := H), Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [load, Finset.card_filter, Nat.mul_add, Finset.mul_sum, Nat.add_assoc,
    Nat.mul_comm (w e) 2, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : e ∈ F i <;> by_cases a : e.1 ∈ U i <;> by_cases b : e.2 ∈ U i <;>
    simp [h, a, b]

private theorem singletonForest {n} (G : SimpleGraph (V n)) (C H : Finset (V n)) :
    Forest G C H (fun i => {i}) (fun _ => ∅) := by
  classical
  constructor
  · intro i _
    refine ⟨by simp, by simp, Finset.empty_subset _, by simp, ?_⟩
    intro A hA ha ne
    obtain ⟨j,hj⟩ := ha
    have hji : j = i := Finset.mem_singleton.mp (hA hj)
    exact (ne (Finset.Subset.antisymm hA (Finset.singleton_subset_iff.mpr (hji ▸ hj)))).elim
  · intro i _ j _ hij
    simpa using hij

private theorem assemble {n} (G : SimpleGraph (V n)) (w : V n × V n → Nat)
    (pos : ∀ e ∈ edges G, 0 < w e) (C H : Finset (V n))
    (up : ∀ U F, Forest G C H U F → ∃ x, Legal G C H x ∧
      ∀ e ∈ edges G, x e.1 e.2 + x e.2 e.1 ≤ load H U F e)
    (lo : ∀ x, Legal G C H x → ∃ U F, Forest G C H U F ∧
      ∀ e ∈ edges G, load H U F e ≤ x e.1 e.2 + x e.2 e.1) :
    let K := sInf {c : Nat | ∃ U F, Forest G C H U F ∧ c = ∑ i ∈ H, cost G w (U i) (F i)}
    let base := 2 * (∑ e ∈ edges G, w e)
    let fee := fun (x : V n → V n → Nat) => ∑ e ∈ edges G, w e * (x e.1 e.2 + x e.2 e.1)
    (∃ x, Legal G C H x ∧ fee x = base + K) ∧
    ∀ x, Legal G C H x → base + K ≤ fee x ∧
      (fee x = base + K → ∃ U F, Forest G C H U F ∧ (∑ i ∈ H, cost G w (U i) (F i)) = K ∧
        ∀ e ∈ edges G, x e.1 e.2 + x e.2 e.1 = load H U F e) := by
  classical
  intro K base fee
  suffices bounds : ∀ x, Legal G C H x → base + K ≤ fee x ∧
      (fee x = base + K → ∃ U F, Forest G C H U F ∧ (∑ i ∈ H, cost G w (U i) (F i)) = K ∧
        ∀ e ∈ edges G, x e.1 e.2 + x e.2 e.1 = load H U F e) by
    obtain ⟨U,F,hf,hk⟩ := Nat.sInf_mem (s := {c : Nat |
        ∃ U F, Forest G C H U F ∧ c = ∑ i ∈ H, cost G w (U i) (F i)})
      ⟨_, _, _, singletonForest G C H, rfl⟩
    obtain ⟨x,hx,he⟩ := up U F hf
    have hsum : fee x ≤ ∑ e ∈ edges G, w e * load H U F e :=
      Finset.sum_le_sum fun e h => Nat.mul_le_mul_left _ (he e h)
    rw [totalCost, ← hk] at hsum
    exact ⟨⟨x,hx,le_antisymm hsum (bounds x hx).1⟩,bounds⟩
  intro x hx
  obtain ⟨U,F,hf,he⟩ := lo x hx
  have hk : K ≤ ∑ i ∈ H, cost G w (U i) (F i) := Nat.sInf_le ⟨U,F,hf,rfl⟩
  have le (e) (h : e ∈ edges G) := Nat.mul_le_mul_left (w e) (he e h)
  have hs : ∑ e ∈ edges G, w e * load H U F e ≤ fee x := Finset.sum_le_sum le
  rw [totalCost] at hs
  change base + _ ≤ _ at hs
  refine ⟨by omega, fun eq => ⟨U,F,hf,by omega,?_⟩⟩
  intro e h
  apply Eq.symm
  by_contra hn
  have strict := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne (he e h) hn) (pos e h)
  have bad : ∑ e ∈ edges G, w e * load H U F e < fee x := Finset.sum_lt_sum le ⟨e,h,strict⟩
  rw [totalCost] at bad
  change base + _ < _ at bad
  omega

end PEqualNP.Outside.L_lib_25660

open PEqualNP.Outside.L_lib_25660

theorem PEqualNP.Outside.L_lib_25660 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat), 3 ≤ n → ∀ (G : SimpleGraph (Fin n)), G.Connected →
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)
  let degree := fun u : Fin n => (Finset.univ.filter (fun v => G.Adj u v)).card
  let L := Finset.univ.filter (fun u => degree u = 1)
  ∀ (w : Fin n × Fin n → Nat), (∀ e ∈ E, 0 < w e) →
    let W := ∑ e ∈ E, w e
    let legal := fun (q : Nat) (h : Fin n → Nat) (x : Fin n → Fin n → Nat) =>
      (∀ u v, G.Adj u v → x u v ≤ q ∧ q ≤ x u v + x v u) ∧
      (∀ u v z, G.Adj u v → G.Adj u z → v ≠ z → q ≤ x u v + x u z) ∧
      ∀ i ∈ L, ∀ j, G.Adj i j → x i j = h i
    let fee := fun (x : Fin n → Fin n → Nat) => ∑ e ∈ E, w e * (x e.1 e.2 + x e.2 e.1)
    let internal := fun (U : Finset (Fin n)) => E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)
    let shape := fun (U : Finset (Fin n)) (F : Finset (Fin n × Fin n)) =>
      F ⊆ internal U ∧ F.card + 1 = U.card ∧
      ∀ (A : Finset (Fin n)), A ⊆ U → A.Nonempty → A ≠ U →
        ∃ e ∈ F, (e.1 ∈ A ∧ e.2 ∉ A) ∨ (e.2 ∈ A ∧ e.1 ∉ A)
    let toll := fun (U : Finset (Fin n)) (F : Finset (Fin n × Fin n)) =>
      ∑ e ∈ E, if e ∈ F then 0 else
        w e * ((if e.1 ∈ U then 1 else 0) + (if e.2 ∈ U then 1 else 0))
    ∀ (C H : Finset (Fin n)), H ⊆ C → C ⊆ L →
      let h := fun i => if i ∈ H then 2 else if i ∈ C then 1 else 0
      let forest := fun (U : Fin n → Finset (Fin n)) (F : Fin n → Finset (Fin n × Fin n)) =>
        (∀ i ∈ H, i ∈ U i ∧ Disjoint (U i) (C.erase i) ∧ shape (U i) (F i)) ∧
        (∀ i ∈ H, ∀ j ∈ H, i ≠ j → Disjoint (U i) (U j))
      let K := sInf {c : Nat | ∃ U F, forest U F ∧ c = ∑ i ∈ H, toll (U i) (F i)}
      (∃ x, legal 2 h x ∧ fee x = 2*W+K) ∧
      ∀ x, legal 2 h x → 2*W+K ≤ fee x ∧
        (fee x = 2*W+K → ∃ U F, forest U F ∧ (∑ i ∈ H, toll (U i) (F i)) = K ∧
          ∀ e ∈ E, x e.1 e.2 + x e.2 e.1 = 2 +
            (H.filter (fun i => e.1 ∈ U i ∧ e ∉ F i)).card +
            (H.filter (fun i => e.2 ∈ U i ∧ e ∉ F i)).card)) := by
  classical
  intro n hn G hg E degree L w pos W legal fee internal shape toll C H hc hl h forest K
  have eId : E = edges G := by unfold E edges; congr!
  have lId : L = leaves G := by unfold L degree leaves; congr!
  have fId (U F) : forest U F ↔ Forest G C H U F := by
    unfold forest Forest shape Shape internal
    rw [eId]
    congr!
  have cId (U F) : toll U F = cost G w U F := by
    unfold toll cost
    rw [eId]
    congr!
  have kId : K = sInf {c : Nat | ∃ U F, Forest G C H U F ∧ c = ∑ i ∈ H, cost G w (U i) (F i)} := by
    simp only [K, fId, cId]
  have good (x) : legal 2 h x ↔ Legal G C H x := by
    unfold legal Legal h pin
    rw [lId]
    congr!
  letI (p : Prop) : Decidable p := Classical.propDecidable p
  have loadId (U : V n → Finset (V n)) (F : V n → Finset (V n × V n)) (e : V n × V n) :
      2 + (H.filter (fun i => e.1 ∈ U i ∧ e ∉ F i)).card +
        (H.filter (fun i => e.2 ∈ U i ∧ e ∉ F i)).card = load H U F e := by
    unfold load
    congr!
  simp only [good, fId, cId, kId, fee, W, eId, loadId]
  apply assemble G w (eId ▸ pos) C H
  · exact upper hn G hg C H hc (lId ▸ hl)
  · exact lower hn G hg C H hc (lId ▸ hl)
