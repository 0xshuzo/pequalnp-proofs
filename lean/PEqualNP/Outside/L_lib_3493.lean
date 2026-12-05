import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3493_aux

open Finset
noncomputable section

def tri (n : Nat) : Nat := n*(n-1)/2

theorem tri_add (n : Nat) : tri (n+1) = tri n + n := by
  simp only [tri, ← Nat.choose_two_right]
  simpa only [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ' n 1

theorem triMono : Monotone tri := monotone_nat_of_le_succ fun n => by rw [tri_add]; omega

abbrev Word (v : Nat) := Fin (tri v) → Bool
abbrev Ordered (v : Nat) := {ij : Fin v × Fin v // ij.1 < ij.2}

def idx (v : Nat) (p : Ordered v) : Fin (tri v) :=
  ⟨tri p.val.2.val + p.val.1.val, by
    have h := p.property
    change p.val.1.val < p.val.2.val at h
    have hm := triMono (show p.val.2.val+1 ≤ v from p.val.2.isLt)
    rw [tri_add] at hm
    omega⟩

theorem idx_inj (v : Nat) : Function.Injective (idx v) := by
  intro p q h
  have eq : tri p.val.2.val + p.val.1.val = tri q.val.2.val + q.val.1.val :=
    congrArg Fin.val h
  have hp : p.val.1.val < p.val.2.val := p.property
  have hq : q.val.1.val < q.val.2.val := q.property
  have eb : p.val.2.val = q.val.2.val := by
    rcases lt_trichotomy p.val.2.val q.val.2.val with h | h | h
    · have hh := triMono (show p.val.2.val+1 ≤ q.val.2.val by omega)
      rw [tri_add] at hh
      omega
    · exact h
    · have hh := triMono (show q.val.2.val+1 ≤ p.val.2.val by omega)
      rw [tri_add] at hh
      omega
  rw [eb] at eq
  exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext eb))

theorem tri_range (v k : Nat) (h : k < tri v) :
    ∃ a b : Nat, a < b ∧ b < v ∧ tri b + a = k := by
  induction v with
  | zero => simp [tri] at h
  | succ v ih =>
    by_cases h' : k < tri v
    · obtain ⟨a,b,hab,hb,he⟩ := ih h'
      exact ⟨a,b,hab,by omega,he⟩
    · rw [tri_add] at h
      exact ⟨k-tri v,v,by omega,by omega,by omega⟩

theorem idx_surj (v : Nat) : Function.Surjective (idx v) := by
  intro t
  obtain ⟨a,b,h,hv,he⟩ := tri_range v t.val t.isLt
  exact ⟨⟨(⟨a,by omega⟩, ⟨b,hv⟩), h⟩, Fin.ext he⟩

def indexing (v : Nat) : Ordered v ≃ Fin (tri v) :=
  Equiv.ofBijective (idx v) ⟨idx_inj v, idx_surj v⟩

def edge (v : Nat) (i : Fin (tri v)) : Sym2 (Fin v) :=
  let p := (indexing v).symm i
  s(p.val.1, p.val.2)

theorem idxEdge {v : Nat} {a b : Fin v} (h : a < b) :
    edge v (idx v ⟨(a,b),h⟩) = s(a,b) := by
  change edge v (indexing v ⟨(a,b),h⟩) = _
  simp [edge]

theorem edge_inj (v : Nat) : Function.Injective (edge v) := by
  intro i j h
  let p := (indexing v).symm i
  let q := (indexing v).symm j
  change s(p.val.1,p.val.2) = s(q.val.1,q.val.2) at h
  apply (indexing v).symm.injective
  apply Subtype.ext
  rcases Sym2.mk_eq_mk_iff.mp h with h | h
  · exact h
  · have hp := p.property
    have hq := q.property
    rw [h] at hp
    exact (lt_asymm hq hp).elim

theorem edge_not_diag (v : Nat) (i : Fin (tri v)) : ¬ (edge v i).IsDiag := by
  change ¬s(((indexing v).symm i).val.1, ((indexing v).symm i).val.2).IsDiag
  rw [Sym2.mk_isDiag_iff]
  exact ((indexing v).symm i).property.ne

def supp {n : Nat} (x : Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun e => x e = true

theorem suppCard {n : Nat} (x : Fin n → Bool) :
    (supp x).card = (List.ofFn x).count true := by
  induction n with
  | zero => simp [supp]
  | succ n ih =>
    rw [supp, Fin.card_filter_univ_succ', List.ofFn_succ, List.count_cons]
    have e : ({e : Fin n | x e.succ = true} : Finset (Fin n)).card =
        (List.ofFn (fun e : Fin n => x e.succ)).count true := ih _
    rw [e]
    cases x 0 <;> simp [add_comm]

def graph {v : Nat} (x : Word v) : SimpleGraph (Fin v) :=
  SimpleGraph.fromEdgeSet (edge v '' (↑(supp x) : Set (Fin (tri v))))

theorem graphEdges {v : Nat} (x : Word v) :
    (graph x).edgeSet = edge v '' (↑(supp x) : Set (Fin (tri v))) := by
  rw [graph, SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  constructor
  · exact fun h => h.1
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,edge_not_diag v i⟩

theorem graphCount {v : Nat} (x : Word v) :
    (graph x).edgeSet.ncard = (List.ofFn x).count true := by
  rw [graphEdges, Set.ncard_image_of_injective _ (edge_inj v), Set.ncard_coe_finset, suppCard]

theorem graphAdj {v : Nat} (x : Word v) {a b : Fin v} (h : a < b) :
    (graph x).Adj a b ↔ ∀ e : Fin (tri v), e.val = tri b.val + a.val → x e = true := by
  let j := idx v ⟨(a,b),h⟩
  have ej : edge v j = s(a,b) := idxEdge h
  change s(a,b) ∈ (graph x).edgeSet ↔ _
  rw [graphEdges, ← ej]
  constructor
  · rintro ⟨i, hi, eq⟩ e he
    have ij := edge_inj v eq
    have je : e = j := Fin.ext he
    subst i
    subst e
    exact (mem_filter.mp hi).2
  · intro h'
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, h' j rfl⟩, rfl⟩

def triangle {v : Nat} (G : SimpleGraph (Fin v)) : Prop :=
  ∃ a b c, a < b ∧ b < c ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c

theorem sorted {v : Nat} {G : SimpleGraph (Fin v)} {a b c : Fin v}
    (h₁ : G.Adj a b) (h₂ : G.Adj a c) (h₃ : G.Adj b c) : triangle G := by
  rcases lt_or_gt_of_ne h₁.ne with hab | hba
  · rcases lt_or_gt_of_ne h₃.ne with hbc | hcb
    · exact ⟨a,b,c,hab,hbc,h₁,h₂,h₃⟩
    · rcases lt_or_gt_of_ne h₂.ne with hac | hca
      · exact ⟨a,c,b,hac,hcb,h₂,h₁,h₃.symm⟩
      · exact ⟨c,a,b,hca,hab,h₂.symm,h₃.symm,h₁⟩
  · rcases lt_or_gt_of_ne h₂.ne with hac | hca
    · exact ⟨b,a,c,hba,hac,h₁.symm,h₃,h₂⟩
    · rcases lt_or_gt_of_ne h₃.ne with hbc | hcb
      · exact ⟨b,c,a,hbc,hca,h₃,h₁.symm,h₂.symm⟩
      · exact ⟨c,b,a,hcb,hba,h₃.symm,h₂.symm,h₁.symm⟩

theorem smallForest {v : Nat} {G : SimpleGraph (Fin v)}
    (hc : G.edgeSet.ncard ≤ 3) (ht : ¬ triangle G) : G.IsAcyclic := by
  classical
  intro a w h
  have h₁ := h.isTrail.length_le_card_edgeFinset
  have h₂ := h.three_le_length
  have h₃ : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset]
  have len : w.length = 3 := by omega
  have ab := w.adj_getVert_succ (i := 0) (by omega)
  have bc := w.adj_getVert_succ (i := 1) (by omega)
  have ca := w.adj_getVert_succ (i := 2) (by omega)
  rw [SimpleGraph.Walk.getVert_zero] at ab
  rw [show 2+1 = w.length by omega, SimpleGraph.Walk.getVert_length] at ca
  exact ht (sorted ab ca.symm bc)

def code {v : Nat} (G : SimpleGraph (Fin v)) : Word v := by
  classical
  exact fun i => decide (edge v i ∈ G.edgeSet)

theorem graphCode {v : Nat} (G : SimpleGraph (Fin v)) : graph (code G) = G := by
  apply SimpleGraph.edgeSet_injective
  rw [graphEdges]
  apply Set.Subset.antisymm
  · rintro _ ⟨i,hi,rfl⟩
    simpa [code] using (mem_filter.mp hi).2
  · intro z
    refine Sym2.inductionOn z ?_
    intro a b hab
    have adj : G.Adj a b := hab
    have ne : a ≠ b := adj.ne
    rcases lt_or_gt_of_ne ne with h | h
    · refine ⟨idx v ⟨(a,b),h⟩, ?_, idxEdge h⟩
      exact mem_filter.mpr ⟨mem_univ _, by simp [code, idxEdge h, hab]⟩
    · refine ⟨idx v ⟨(b,a),h⟩, ?_, (idxEdge h).trans Sym2.eq_swap⟩
      have hs : s(b,a) ∈ G.edgeSet := adj.symm
      exact mem_filter.mpr ⟨mem_univ _, by simp [code, idxEdge h, hs]⟩

theorem graph_mono {v : Nat} {x y : Word v} (h : supp x ⊆ supp y) :
    graph x ≤ graph y := by
  intro a b hab
  change s(a,b) ∈ (graph y).edgeSet
  change s(a,b) ∈ (graph x).edgeSet at hab
  rw [graphEdges] at hab ⊢
  obtain ⟨i,hi,he⟩ := hab
  exact ⟨i,h hi,he⟩

theorem padForest {v : Nat} (hv : 4 ≤ v) {x : Word v}
    (hx : (graph x).IsAcyclic) (hc : (List.ofFn x).count true ≤ 3) :
    ∃ y : Word v, supp x ⊆ supp y ∧ (graph y).IsAcyclic ∧ (List.ofFn y).count true = 3 := by
  classical
  have : Nonempty (Fin v) := ⟨⟨0,by omega⟩⟩
  obtain ⟨T,leT,_,hT⟩ := SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic
    (show graph x ≤ ⊤ from le_top) hx
  have hs : supp x ⊆ supp (code T) := by
    intro i hi
    have he : edge v i ∈ (graph x).edgeSet := by rw [graphEdges]; exact ⟨i,hi,rfl⟩
    have h' := SimpleGraph.edgeSet_mono leT he
    exact mem_filter.mpr ⟨mem_univ _, by simp [code, h']⟩
  have ht : (supp (code T)).card + 1 = v := by
    rw [suppCard, ← graphCount, graphCode, ← SimpleGraph.coe_edgeFinset T, Set.ncard_coe_finset]
    simpa using hT.card_edgeFinset
  obtain ⟨U,hU,hUT,h3⟩ :=
    exists_subsuperset_card_eq hs (by rwa [suppCard]) (show 3 ≤ (supp (code T)).card by omega)
  let y : Word v := fun i => decide (i ∈ U)
  have hy : supp y = U := by ext i; simp [supp,y]
  have hle : graph y ≤ T := by
    rw [← graphCode T]
    apply graph_mono
    rwa [hy]
  exact ⟨y, by rwa [hy], hT.isAcyclic.anti hle, by rw [← suppCard, hy, h3]⟩

def good {v : Nat} (G : SimpleGraph (Fin v)) (c : Fin v → Bool) : Prop :=
  ∀ a b, G.Adj a b → c a ≠ c b

def cuts {v : Nat} (G : SimpleGraph (Fin v)) : Finset (Fin v → Bool) := by
  classical
  exact univ.filter (fun c => good G c)

def badCuts {v : Nat} (G : SimpleGraph (Fin v)) : Finset (Fin v → Bool) := by
  classical
  exact univ.filter (fun c => ¬ good G c)

theorem binary_inj : ∀ a b : Fin 2, (decide (a = 1) : Bool) = decide (b = 1) → a = b := by
  decide +kernel

theorem cutLower {v : Nat} (G : SimpleGraph (Fin v)) (hg : G.IsAcyclic)
    (he : G.edgeSet.ncard = 3) : 2^(v-3) ≤ (cuts G).card := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨c,hc⟩ := hg.isBipartite
  let base (u : Fin v) : Bool := decide (c u = 1)
  have hbase : good G base := fun a b h e => hc h (binary_inj _ _ e)
  let f (d : G.ConnectedComponent → Bool) : ↥(cuts G) :=
    ⟨fun a => xor (base a) (d (G.connectedComponentMk a)), by
      unfold cuts
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro a b hab
      have cc : G.connectedComponentMk a = G.connectedComponentMk b :=
        SimpleGraph.ConnectedComponent.sound hab.reachable
      change xor (base a) (d (G.connectedComponentMk a)) ≠
        xor (base b) (d (G.connectedComponentMk b))
      rw [cc]
      have h := hbase a b hab
      cases d (G.connectedComponentMk b) <;> simpa using h⟩
  have hi : Function.Injective f := by
    intro a b eq
    funext i
    revert i
    rw [SimpleGraph.ConnectedComponent.forall]
    intro u
    have eu := congrFun (congrArg Subtype.val eq) u
    change xor (base u) (a (G.connectedComponentMk u)) = xor (base u) (b (G.connectedComponentMk u)) at eu
    cases hb : base u <;> simpa [hb] using eu
  have hn := hg.ncard_edgeSet_add_card_connectedComponent
  rw [he, Nat.card_fin, Nat.card_eq_fintype_card] at hn
  have hfin : Fintype.card G.ConnectedComponent = v-3 := by omega
  have h := Fintype.card_le_of_injective f hi
  rwa [Fintype.card_fun, Fintype.card_bool, hfin, Fintype.card_coe] at h

theorem powV {v : Nat} (h : 3 ≤ v) : 2^v = 8*2^(v-3) := by
  calc
    2^v = 2^(3+(v-3)) := by congr 1; omega
    _ = _ := by rw [pow_add]; rfl

theorem badUpper {v : Nat} (hv : 3 ≤ v) (G : SimpleGraph (Fin v))
    (hf : G.IsAcyclic) (he : G.edgeSet.ncard = 3) : (badCuts G).card ≤ 7*2^(v-3) := by
  have ge := cutLower G hf he
  have eq : (cuts G).card + (badCuts G).card = 2^v := by
    unfold cuts badCuts
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_pi_const, Fintype.card_bool]
  rw [powV hv] at eq
  omega

theorem supp_inj (n : Nat) : Function.Injective (supp (n := n)) := by
  intro x y h
  funext e
  apply Bool.eq_iff_iff.mpr
  simpa [supp] using Iff.of_eq (congrArg (fun S : Finset (Fin n) => e ∈ S) h)

theorem pickCuts {v m : Nat} (hv : 3 ≤ v) (hm : (tri v).choose 3 * 7^m < 8^m) :
    ∃ cs : Fin m → (Fin v → Bool), ∀ x : Word v,
      (graph x).IsAcyclic → (List.ofFn x).count true = 3 → ∃ i, good (graph x) (cs i) := by
  classical
  let forests : Finset (Word v) := univ.filter (fun x => (graph x).IsAcyclic ∧ (List.ofFn x).count true = 3)
  have hc : forests.card ≤ (tri v).choose 3 := by
    have hQ : ((univ : Finset (Fin (tri v))).powersetCard 3).card = (tri v).choose 3 := by simp
    rw [← card_image_of_injective forests (supp_inj _), ← hQ]
    apply card_le_card
    rintro _ hx
    obtain ⟨x,hxf,rfl⟩ := mem_image.mp hx
    exact mem_powersetCard.mpr ⟨subset_univ _, (suppCard x).trans (mem_filter.mp hxf).2.2⟩
  let fails (x : Word v) : Finset (Fin m → Fin v → Bool) :=
    univ.filter fun a => ∀ i, ¬ good (graph x) (a i)
  have hf (x : Word v) (hx : x ∈ forests) :
      (fails x).card ≤ (7*2^(v-3))^m := by
    have hu := badUpper hv (graph x) (mem_filter.mp hx).2.1
      ((graphCount x).trans (mem_filter.mp hx).2.2)
    let send (a : ↥(fails x)) (i : Fin m) : ↥(badCuts (graph x)) :=
      ⟨a.val i, by
        unfold badCuts
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp a.property).2 i⟩⟩
    have hsend : Function.Injective send := fun a b h =>
      Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
    have h := Fintype.card_le_of_injective send hsend
    rw [Fintype.card_coe, Fintype.card_pi_const, Fintype.card_coe] at h
    exact h.trans (by gcongr)
  let excluded := forests.biUnion fails
  have upper : excluded.card ≤ (tri v).choose 3 * (7*2^(v-3))^m := calc
    _ ≤ ∑ x ∈ forests, (fails x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ forests, (7*2^(v-3))^m := sum_le_sum hf
    _ ≤ _ := by simp only [sum_const, Nat.nsmul_eq_mul]; gcongr
  have small : excluded.card < (univ : Finset (Fin m → Fin v → Bool)).card := by
    rw [card_univ, Fintype.card_pi_const, Fintype.card_pi_const, Fintype.card_bool]
    refine upper.trans_lt ?_
    rw [powV hv, mul_pow, mul_pow, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hm (by positivity)
  obtain ⟨cs,_,hn⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨cs,?_⟩
  intro x ha ht
  by_contra! h
  exact hn (mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,ha,ht⟩,
    mem_filter.mpr ⟨mem_univ _,h⟩⟩)

def chain {W : Type} [DecidableEq W] (a : Finset W) :
    List (Finset W) → List (Finset W × Finset W)
  | [] => []
  | p :: ps => (a,p) :: chain (a ∩ p) ps

theorem chainLen {W : Type} [DecidableEq W] (a : Finset W) (ps : List (Finset W)) :
    (chain a ps).length = ps.length := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => simp [chain, ih]

theorem chainSub {W : Type} [DecidableEq W] {a U : Finset W} {ps : List (Finset W)}
    (ha : a ⊆ U) (hp : ∀ p ∈ ps, p ⊆ U) :
    ∀ pq ∈ chain a ps, pq.1 ⊆ U ∧ pq.2 ⊆ U := by
  induction ps generalizing a with
  | nil => simp [chain]
  | cons p ps ih =>
    intro q hq
    rw [chain, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨ha,hp p (by simp)⟩
    · exact ih (inter_subset_left.trans ha) (fun t ht => hp t (by simp [ht])) q hq

theorem closeMem {W : Type} [DecidableEq W] {a : Finset W} {ps : List (Finset W)} {z : W} :
    z ∈ ps.foldl (· ∩ ·) a ↔ z ∈ a ∧ ∀ p ∈ ps, z ∈ p := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih => simp [ih, and_assoc]

theorem splitChain {W : Type} [DecidableEq W] {a : Finset W} {ps : List (Finset W)}
    (F : Finset W → Prop) (ha : F a) (hp : ∀ p ∈ ps, F p)
    (hno : ¬ F (ps.foldl (· ∩ ·) a)) :
    ∃ pq ∈ chain a ps, F pq.1 ∧ F pq.2 ∧ ¬ F (pq.1 ∩ pq.2) := by
  induction ps generalizing a with
  | nil => exact (hno ha).elim
  | cons p ps ih =>
    by_cases H : F (a ∩ p)
    · obtain ⟨pq,hpq,ha,hb,hc⟩ := ih H (fun q hq => hp q (by simp [hq])) hno
      exact ⟨pq,by simp [chain,hpq],ha,hb,hc⟩
    · exact ⟨(a,p), by simp [chain], ha, hp p (by simp), H⟩

theorem twoSame : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c := by decide +kernel

theorem kill {v m : Nat} (hv : 4 ≤ v) (hm : (tri v).choose 3 * 7^m < 8^m)
    (A : Finset (Word v))
    (hA : ∀ x, x ∈ A ↔ 3 < (List.ofFn x).count true ∨
      (List.ofFn x).count true = 3 ∧ triangle (graph x)) :
    ∃ P : List (Finset (Word v) × Finset (Word v)),
      P.length ≤ m-1 ∧ (∀ p ∈ P, p.1 ⊆ Aᶜ ∧ p.2 ⊆ Aᶜ) ∧
      ∀ y ∈ A, ∀ F : Finset (Word v) → Prop,
        (∀ S T, F S → S ⊆ T → T ⊆ Aᶜ → F T) → ¬ F ∅ →
        (∀ i : Fin (tri v), y i = true →
          F ((univ.filter fun x : Word v => x i = true) \ A)) →
        (∀ j : Fin (tri v), j.val+1 ≤ (List.ofFn y).count true →
          F ((univ.filter fun x : Word v => j.val+1 ≤ (List.ofFn x).count true) \ A)) →
        ∃ p ∈ P, F p.1 ∧ F p.2 ∧ ¬ F (p.1 ∩ p.2) := by
  classical
  obtain ⟨cs,hcs⟩ := pickCuts (show 3 ≤ v by omega) hm
  have covered (x : Word v) (hx : x ∉ A) : ∃ i, good (graph x) (cs i) := by
    have hc : (List.ofFn x).count true ≤ 3 := by
      by_contra! h
      exact hx ((hA x).mpr (.inl h))
    have htri : ¬ triangle (graph x) := by
      intro h
      obtain ⟨a,b,c,ab,bc,gab,gac,gbc⟩ := h
      let e := idx v ⟨(a,b),ab⟩
      let f := idx v ⟨(a,c),ab.trans bc⟩
      let g := idx v ⟨(b,c),bc⟩
      have nef : e ≠ f := by
        intro h
        have he := congrArg (fun i : Ordered v => i.val.2) (idx_inj v h)
        exact bc.ne he
      have neg : e ≠ g := by
        intro h
        have he := congrArg (fun i : Ordered v => i.val.2) (idx_inj v h)
        exact bc.ne he
      have nfg : f ≠ g := by
        intro h
        have he := congrArg (fun i : Ordered v => i.val.1) (idx_inj v h)
        exact ab.ne he
      have low : ({e,f,g} : Finset (Fin (tri v))) ⊆ supp x := by
        intro i hi
        rcases (by simpa using hi : i = e ∨ i = f ∨ i = g) with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _,(graphAdj x ab).mp gab e rfl⟩
        · exact mem_filter.mpr ⟨mem_univ _,(graphAdj x (ab.trans bc)).mp gac f rfl⟩
        · exact mem_filter.mpr ⟨mem_univ _,(graphAdj x bc).mp gbc g rfl⟩
      have hge := card_le_card low
      have hc3 : ({e,f,g} : Finset (Fin (tri v))).card = 3 := by simp [nef,neg,nfg]
      rw [hc3,suppCard] at hge
      exact hx ((hA x).mpr (.inr ⟨by omega,⟨a,b,c,ab,bc,gab,gac,gbc⟩⟩))
    obtain ⟨y,hs,ha,hy⟩ := padForest hv (smallForest (by rwa [graphCount]) htri) hc
    obtain ⟨i,hi⟩ := hcs y ha hy
    exact ⟨i,fun a b e => hi a b (graph_mono hs e)⟩
  let reject (i : Fin m) : Finset (Word v) := Aᶜ.filter fun x => ¬ good (graph x) (cs i)
  let ms := List.ofFn reject
  have sub (p : Finset (Word v)) (hp : p ∈ ms) : p ⊆ Aᶜ := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact filter_subset _ _
  have hpM : ms ≠ [] := by
    intro h
    have he : (fun _ : Fin (tri v) => false) ∉ A := by
      rw [hA]
      have hz : (List.ofFn (fun _ : Fin (tri v) => false)).count true = 0 := by
        rw [← suppCard]
        simp [supp]
      simp only [hz, Nat.not_lt_zero, false_or]
      rintro ⟨h, _⟩
      omega
    obtain ⟨i,hi⟩ := covered _ he
    have hh := congrArg List.length h
    simp [ms] at hh
    exact Fin.elim0 (hh ▸ i)
  obtain ⟨s,ss,eq⟩ := List.exists_cons_of_ne_nil hpM
  have len : ss.length + 1 = m := by
    have hh := congrArg List.length eq
    simpa [ms] using hh.symm
  have hs : s ∈ ms := by simp [eq]
  have hs' (p : Finset (Word v)) (h : p ∈ ss) : p ∈ ms := by simp [eq,h]
  have closed : ss.foldl (· ∩ ·) s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x h
    have hx := closeMem.mp h
    have hn : x ∉ A := by simpa using sub s hs hx.1
    obtain ⟨i,hi⟩ := covered x hn
    have hj : reject i ∈ ms := List.mem_ofFn.mpr ⟨i,rfl⟩
    rw [eq,List.mem_cons] at hj
    have hh : x ∈ reject i := hj.elim (fun h => h ▸ hx.1) (hx.2 _)
    exact (mem_filter.mp hh).2 hi
  refine ⟨chain s ss, by rw [chainLen]; omega, chainSub (sub s hs) (fun p h => sub p (hs' p h)), ?_⟩
  intro y hy F hMono hEmpty hEdge hThreshold
  rcases (hA y).mp hy with high | ⟨_,a,b,c,ab,bc,gab,gac,gbc⟩
  · have cnt := List.count_le_length (a := true) (l := List.ofFn y)
    simp only [List.length_ofFn] at cnt
    let j : Fin (tri v) := ⟨3,by omega⟩
    have hz := hThreshold j (show 4 ≤ (List.ofFn y).count true from high)
    have he : (univ.filter (fun x : Word v => j.val+1 ≤ (List.ofFn x).count true) \ A) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,ha⟩ := mem_sdiff.mp hx
      exact ha ((hA x).mpr (.inl (mem_filter.mp hx).2))
    rw [he] at hz
    exact (hEmpty hz).elim
  · have cert (i : Fin m) (u w : Fin v) (h : u < w) (adj : (graph y).Adj u w)
        (same : cs i u = cs i w) : F (reject i) := by
      let e := idx v ⟨(u,w),h⟩
      have on : y e = true := (graphAdj y h).mp adj e rfl
      refine hMono _ _ (hEdge e on) ?_ (filter_subset _ _)
      intro x hx
      obtain ⟨hx,hnot⟩ := mem_sdiff.mp hx
      refine mem_filter.mpr ⟨by simpa using hnot,?_⟩
      intro goodx
      have ax : (graph x).Adj u w := (graphAdj x h).mpr fun j hj => by
        have eqj : j = e := Fin.ext hj
        rw [eqj]
        exact (mem_filter.mp hx).2
      exact goodx u w ax same
    have holds (p : Finset (Word v)) (hp : p ∈ ms) : F p := by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
      rcases twoSame (cs i a) (cs i b) (cs i c) with h | h | h
      · exact cert i a b ab gab h
      · exact cert i a c (ab.trans bc) gac h
      · exact cert i b c bc gbc h
    exact splitChain F (holds s hs) (fun p h => holds p (hs' p h)) (closed.symm ▸ hEmpty)

end
end PEqualNP.Outside.L_lib_3493_aux

theorem PEqualNP.Outside.L_lib_3493 :
    ∀ v : ℕ, 4 ≤ v → ∀ A : Finset (Fin (v * (v - 1) / 2) → Bool),
  (∀ x : Fin (v * (v - 1) / 2) → Bool, x ∈ A ↔
    (3 < (List.ofFn x).count true ∨
      ((List.ofFn x).count true = 3 ∧
        ∃ i j k : Fin v, i < j ∧ j < k ∧
          (∀ e : Fin (v * (v - 1) / 2), e.val = j.val * (j.val - 1) / 2 + i.val → x e = true) ∧
          (∀ e : Fin (v * (v - 1) / 2), e.val = k.val * (k.val - 1) / 2 + i.val → x e = true) ∧
          (∀ e : Fin (v * (v - 1) / 2), e.val = k.val * (k.val - 1) / 2 + j.val → x e = true)))) →
  ∀ m : ℕ, (v * (v - 1) / 2).choose 3 * 7 ^ m < 8 ^ m →
  ∃ P : List (Finset (Fin (v * (v - 1) / 2) → Bool) × Finset (Fin (v * (v - 1) / 2) → Bool)),
    P.length ≤ m - 1 ∧ (∀ p ∈ P, p.1 ⊆ Aᶜ ∧ p.2 ⊆ Aᶜ) ∧
    ∀ y ∈ A, ∀ F : Finset (Fin (v * (v - 1) / 2) → Bool) → Prop,
      (∃ S, F S) → (∀ S, F S → S ⊆ Aᶜ) → (∀ S T, F S → S ⊆ T → T ⊆ Aᶜ → F T) → ¬ F ∅ →
      (∀ i : Fin (v * (v - 1) / 2), y i = true →
        F ((Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => x i = true) \ A)) →
      (∀ j : Fin (v * (v - 1) / 2), j.val + 1 ≤ (List.ofFn y).count true →
        F ((Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => j.val + 1 ≤ (List.ofFn x).count true) \ A)) →
      ∃ p ∈ P, F p.1 ∧ F p.2 ∧ ¬ F (p.1 ∩ p.2) := by
  intro v hv A ha m hm
  have form (x : Fin (v * (v - 1) / 2) → Bool) :
      x ∈ A ↔ 3 < (List.ofFn x).count true ∨
        (List.ofFn x).count true = 3 ∧ PEqualNP.Outside.L_lib_3493_aux.triangle
          (PEqualNP.Outside.L_lib_3493_aux.graph x) := by
    rw [ha]
    apply or_congr Iff.rfl
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨i,j,k,ij,jk,a,b,c⟩
      exact ⟨i,j,k,ij,jk,(PEqualNP.Outside.L_lib_3493_aux.graphAdj x ij).mpr a,
        (PEqualNP.Outside.L_lib_3493_aux.graphAdj x (ij.trans jk)).mpr b,
        (PEqualNP.Outside.L_lib_3493_aux.graphAdj x jk).mpr c⟩
    · rintro ⟨i,j,k,ij,jk,a,b,c⟩
      exact ⟨i,j,k,ij,jk,(PEqualNP.Outside.L_lib_3493_aux.graphAdj x ij).mp a,
        (PEqualNP.Outside.L_lib_3493_aux.graphAdj x (ij.trans jk)).mp b,
        (PEqualNP.Outside.L_lib_3493_aux.graphAdj x jk).mp c⟩
  obtain ⟨P,hlen,hsub,hkill⟩ := PEqualNP.Outside.L_lib_3493_aux.kill hv hm A form
  exact ⟨P, hlen, hsub, fun y hy F _ _ mono no edge threshold =>
    hkill y hy F mono no edge threshold⟩
