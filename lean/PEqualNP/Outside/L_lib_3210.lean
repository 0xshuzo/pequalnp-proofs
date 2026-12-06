import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

namespace PEqualNP.Outside.L_lib_3210

open Finset SimpleGraph

abbrev Proper {V : Type} (G : SimpleGraph V) (f : V → Fin 3) :=
  ∀ i j, G.Adj i j → f i ≠ f j

abbrev Shatter {V : Type} (H : SimpleGraph V) :=
  ∀ S : SimpleGraph V, S ≤ H → ∃ G : SimpleGraph V,
    (∃ f, Proper G f) ∧ ∀ x y, H.Adj x y →
      ((∃ f, Proper G f ∧ f x = f y) ↔ ¬ S.Adj x y)

abbrev Free {V : Type} (H : SimpleGraph V) (T : Finset V) :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, H.Adj a b → H.Adj b c → ¬ H.Adj c a

theorem obstruction {V : Type} {H : SimpleGraph V} (hs : Shatter H)
    {a b t x y : V} (hab : H.Adj a b) (hta : t ≠ a) (htb : t ≠ b)
    (ax : H.Adj a x) (bx : H.Adj b x) (tx : H.Adj t x)
    (ay : H.Adj a y) (by' : H.Adj b y) (ty : H.Adj t y) : x = y := by
  classical
  by_contra hxy
  let D : Set (Sym2 V) := {s(t, y)}
  obtain ⟨G, _, hG⟩ := hs (H.deleteEdges D) (H.deleteEdges_le D)
  have hd : ¬ (H.deleteEdges D).Adj t y := by simp [SimpleGraph.deleteEdges_adj, D]
  obtain ⟨f, hf, he⟩ := (hG t y ty).2 hd
  have force {i j : V} (hij : H.Adj i j) (h : s(i,j) ≠ s(t,y)) : f i ≠ f j := by
    intro e
    exact ((hG i j hij).1 ⟨f, hf, e⟩) ((SimpleGraph.deleteEdges_adj).2 ⟨hij, h⟩)
  have ea := ay.ne
  have eb := by'.ne
  have et := tx.ne
  have h₁ := force hab (by simp; tauto)
  have h₂ := force ax (by simp; tauto)
  have h₃ := force bx (by simp; tauto)
  have h₄ := force ay (by simp; tauto)
  have h₅ := force by' (by simp; tauto)
  have h₆ := force tx (by simp; tauto)
  omega

theorem count_three {V : Type} (T : Finset V) (P Q R : V → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R] :
    (T.filter P).card + (T.filter Q).card + (T.filter R).card ≤ T.card +
      (T.filter (fun i => P i ∧ Q i)).card + (T.filter (fun i => Q i ∧ R i)).card +
      (T.filter (fun i => R i ∧ P i)).card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    by_cases hp : P i <;> by_cases hq : Q i <;> by_cases hr : R i <;>
      simp [Finset.filter_insert, hp, hq, hr, hi] <;> omega

theorem degree {V : Type} {H : SimpleGraph V} [DecidableRel H.Adj]
    (hs : Shatter H) (T : Finset V) (hn : ¬ Free H T) :
    ∃ v ∈ T, 3 * (T.filter (H.Adj v)).card ≤ T.card + 6 := by
  classical
  unfold Free at hn
  push Not at hn
  obtain ⟨a,ha,b,hb,c,hc,hab,hbc,hca⟩ := hn
  let common := fun p q => (T.filter (fun i => H.Adj p i ∧ H.Adj q i)).card
  have small (u v w : V) (hu : u ∈ T) (hv : v ∈ T) (hw : w ∈ T)
      (huv : common u v ≤ 2) (hvw : common v w ≤ 2) (hwu : common w u ≤ 2) :
      ∃ z ∈ T, 3 * (T.filter (H.Adj z)).card ≤ T.card + 6 := by
    dsimp [common] at huv hvw hwu
    have := count_three T (H.Adj u) (H.Adj v) (H.Adj w)
    by_contra! hn
    have := hn u hu
    have := hn v hv
    have := hn w hw
    omega
  by_cases hall : ∀ p q, H.Adj p q → common p q ≤ 2
  · exact small a b c ha hb hc (hall _ _ hab) (hall _ _ hbc) (hall _ _ hca)
  push Not at hall
  obtain ⟨p,q,hpq,hm⟩ := hall
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp hm
  simp only [Finset.mem_filter] at hi hj hk
  have aux {u w : V} (hu : H.Adj p u ∧ H.Adj q u) (hw : H.Adj p w ∧ H.Adj q w)
      (huw : u ≠ w) : common u w ≤ 2 := by
    have sub : T.filter (fun z => H.Adj u z ∧ H.Adj w z) ⊆ {p,q} := by
      intro z hz
      obtain ⟨_, hzu, hzw⟩ := Finset.mem_filter.mp hz
      by_contra hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact huw (obstruction hs hpq hn.1 hn.2 hu.1 hu.2 hzu.symm hw.1 hw.2 hzw.symm)
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  exact small i j k hi.1 hj.1 hk.1 (aux hi.2 hj.2 hij)
    (aux hj.2 hk.2 hjk) (aux hk.2 hi.2 hik.symm)

variable {n : Nat} (H : SimpleGraph (Fin n))

noncomputable def edges (T : Finset (Fin n)) : Finset (Sym2 (Fin n)) := by
  classical exact H.edgeFinset.filter (fun e => e.toFinset ⊆ T)

theorem erase_le (T : Finset (Fin n)) (v : Fin n) [DecidableRel H.Adj] :
    (edges H T).card ≤ (edges H (T.erase v)).card + (T.filter (H.Adj v)).card := by
  classical
  let N := T.filter (H.Adj v)
  have sub : edges H T ⊆ edges H (T.erase v) ∪ N.image (fun w => s(v,w)) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp [edges, N, Finset.mem_image, Finset.subset_iff]
      grind [SimpleGraph.adj_symm, Sym2.eq_swap]
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

theorem free_clique {V : Type} (G : SimpleGraph V)
    (h : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) : G.CliqueFree 3 := by
  intro s hs
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp (show 2 < s.card by rw [hs.card_eq]; decide)
  exact h _ _ _ (hs.isClique ha hb hab) (hs.isClique hb hc hbc) (hs.isClique hc ha hac.symm)

theorem free_bound (T : Finset (Fin n)) (h : Free H T) :
    (edges H T).card ≤ T.card ^ 2 / 4 := by
  classical
  have cf := free_clique (H.induce (↑T : Set (Fin n)))
    (fun a b c => h a a.property b b.property c c.property)
  simpa [edges, H.card_filter_edgeFinset_toFinset_subset, turanNumber_two] using
    (cf.card_edgeFinset_le (r := 2))

def cap : Nat → Nat
  | 0 => 0
  | k+1 => if k+1 ≤ 21 then max ((k+1)^2/4) (cap k + min k ((k+7)/3))
           else (k+1)^2/4

theorem cap_ge (k : Nat) : k^2/4 ≤ cap k := by
  cases k with
  | zero => decide
  | succ k => simp only [cap]; split <;> omega

theorem cap_strict (k : Nat) (h : 22 ≤ k+1) :
    cap k + (k+7)/3 < (k+1)^2/4 := by
  by_cases hk : k = 21
  · subst k; decide
  have he : cap k = k^2/4 := by
    cases k with
    | zero => omega
    | succ k => rw [cap, ite_eq_right (by omega)]
  rw [he]
  rw [show (k+1)^2 = k^2 + 2*k + 1 by ring]
  omega

theorem peel (hs : Shatter H) (S : Finset (Fin n)) :
    (∃ T, Free H T ∧ T.card ≤ S.card ∧
      12*(edges H S).card + (S.card-T.card)*(S.card+T.card) ≤
        3*S.card^2 + 26*(S.card-T.card)) ∧
    (edges H S).card ≤ cap S.card ∧
    (22 ≤ S.card → (edges H S).card = S.card^2/4 → Free H S) := by
  classical
  by_cases hf : Free H S
  · have h := free_bound H S hf
    exact ⟨⟨S,hf,le_rfl,by simp; omega⟩,h.trans (cap_ge _),fun _ _ => hf⟩
  obtain ⟨v,hv,hd⟩ := degree hs S hf
  let R := S.erase v
  have hR : S.card = R.card+1 := by
    simp [R, card_erase_of_mem hv, Nat.sub_add_cancel (card_pos.mpr ⟨v,hv⟩)]
  have he := erase_le H S v
  change _ ≤ (edges H R).card + _ at he
  obtain ⟨⟨T,ht,hle,hi⟩,hm,_⟩ := peel hs R
  have hd' : (S.filter (H.Adj v)).card ≤ R.card := by
    apply card_le_card
    intro w hw
    obtain ⟨hw,ha⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨ha.ne.symm,hw⟩
  rw [hR] at hd ⊢
  constructor
  · refine ⟨T,ht,by omega,?_⟩
    have e : R.card + 1 - T.card = R.card - T.card + 1 := by omega
    rw [e]
    have e' : R.card - T.card + T.card = R.card := Nat.sub_add_cancel hle
    nlinarith
  constructor
  · by_cases hh : 22 ≤ R.card+1
    · exact (by have := cap_strict R.card hh; have := cap_ge (R.card+1); omega)
    · rw [cap, ite_eq_left (by omega)]
      omega
  · intro hh
    have := cap_strict R.card hh
    omega
termination_by S.card
decreasing_by change R.card < S.card; omega

abbrev Cut (A : Finset (Fin n)) :=
  ∀ i j, H.Adj i j ↔ (i ∈ A ∧ j ∉ A) ∨ (j ∈ A ∧ i ∉ A)

abbrev Balanced := ∃ A, A.card = n/2 ∧ Cut H A

theorem cut_shatter {A : Finset (Fin n)} (h : Cut H A) : Shatter H := by
  classical
  intro S hS
  let base := fun i : Fin n => if i ∈ A then (0 : Fin 3) else 1
  have hb : Proper S base := by
    intro i j hij
    rcases (h i j).mp (hS hij) with ⟨hi,hj⟩ | ⟨hj,hi⟩ <;> simp [base,hi,hj]
  refine ⟨S,⟨base,hb⟩,?_⟩
  intro x y _
  constructor
  · rintro ⟨f,hf,he⟩ ha
    exact hf x y ha he
  · intro hn
    let f := fun i => if i = x ∨ i = y then (2 : Fin 3) else base i
    refine ⟨f,?_,by simp [f]⟩
    intro i j hij
    have hd := hb i j hij
    have hi : base i ≠ 2 := by simp [base]; split <;> decide
    have hj : base j ≠ 2 := by simp [base]; split <;> decide
    have hji := hij.symm
    have := hij.ne
    dsimp only [f]
    grind

theorem balanced_count [DecidableRel H.Adj] (hb : Balanced H) :
    H.edgeFinset.card = n^2/4 := by
  classical
  obtain ⟨A,ha,h⟩ := hb
  have cnt : (A ×ˢ Aᶜ).card = H.edgeFinset.card := by
    apply card_bij (fun (p : Fin n × Fin n) _ => s(p.1,p.2))
    · rintro ⟨a,b⟩ hp
      simp at hp
      exact mem_edgeFinset.mpr ((h a b).mpr (.inl hp))
    · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
      simp at hp hq he
      grind
    · intro e
      induction e using Sym2.inductionOn with
      | _ a b =>
        intro he
        rcases (h a b).mp (mem_edgeFinset.mp he) with ⟨ha,hb⟩ | ⟨hb,ha⟩
        · exact ⟨(a,b), by simp [ha,hb],rfl⟩
        · exact ⟨(b,a), by simp [ha,hb],Sym2.eq_swap⟩
  rw [← cnt, card_product, card_compl, Fintype.card_fin, ha]
  obtain ⟨k,rfl⟩ | ⟨k,rfl⟩ := n.even_or_odd
  · rw [show (k+k)/2 = k by omega, show k+k-k=k by omega,
      show (k+k)^2 = k*k*4 by ring, Nat.mul_div_cancel _ (by decide)]
  · rw [show (2*k+1)/2 = k by omega, show 2*k+1-k=k+1 by omega,
      show (2*k+1)^2 = 1 + k*(k+1)*4 by ring, Nat.add_mul_div_right _ _ (by decide)]
    simp

theorem iso_balanced (e : H ≃g turanGraph n 2) : Balanced H := by
  classical
  let oddV : Fin (n/2) ↪ Fin n :=
    ⟨fun i => ⟨2*i.val+1,by omega⟩,fun i j hij => Fin.ext (by
      have := congrArg Fin.val hij
      dsimp at this
      omega)⟩
  let A := univ.map (oddV.trans e.toEquiv.symm.toEmbedding)
  refine ⟨A,by simp [A],?_⟩
  have mem (i : Fin n) : i ∈ A ↔ (e i).val % 2 = 1 := by
    constructor
    · rintro hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      change (e.toEquiv (e.toEquiv.symm (oddV j))).val % 2 = 1
      rw [Equiv.apply_symm_apply]
      change (2*j.val+1)%2 = 1
      omega
    · intro hi
      refine mem_map.mpr ⟨⟨(e i).val/2,by omega⟩,mem_univ _,?_⟩
      apply e.injective
      change e.toEquiv (e.toEquiv.symm _) = e i
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      change 2*((e i).val/2)+1 = (e i).val
      omega
  intro i j
  rw [← e.map_rel_iff, turanGraph_adj, mem, mem]
  omega

theorem extremal [DecidableRel H.Adj] (hf : Free H univ)
    (he : H.edgeFinset.card = n^2/4) : Balanced H := by
  classical
  have hm : H.IsTuranMaximal 2 := by
    refine ⟨free_clique H (fun a b c => hf a (mem_univ _) b (mem_univ _) c (mem_univ _)),?_⟩
    intro G _ hG
    rw [he]
    simpa [turanNumber_two] using hG.card_edgeFinset_le
  have iso := hm.nonempty_iso_turanGraph
  rw [Fintype.card_fin] at iso
  exact iso_balanced H iso.some

end PEqualNP.Outside.L_lib_3210

theorem PEqualNP.Outside.L_lib_3210 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat,
  let V := Fin n
  let U := (Finset.univ : Finset V)
  let proper := fun (G : SimpleGraph V) (f : V → Fin 3) =>
    ∀ i j : V, G.Adj i j → f i ≠ f j
  let shatter := fun H : SimpleGraph V =>
    ∀ S : SimpleGraph V, S ≤ H → ∃ G : SimpleGraph V,
      (∃ f : V → Fin 3, proper G f) ∧ ∀ x y : V, H.Adj x y →
        ((∃ f : V → Fin 3, proper G f ∧ f x = f y) ↔ ¬ S.Adj x y)
  let triFree := fun (H : SimpleGraph V) (T : Finset V) =>
    ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, H.Adj a b → H.Adj b c → ¬ H.Adj c a
  let balanced := fun H : SimpleGraph V => ∃ A : Finset V,
    A.card = n / 2 ∧ ∀ i j : V,
      H.Adj i j ↔ (i ∈ A ∧ j ∉ A) ∨ (j ∈ A ∧ i ∉ A)
  (∀ H : SimpleGraph V, shatter H →
    let m := H.edgeFinset.card
    (∃ T : Finset V, triFree H T ∧
      12 * m + (n - T.card) * (n + T.card) ≤ 3 * n ^ 2 + 26 * (n - T.card)) ∧
    (22 ≤ n → m ≤ n ^ 2 / 4 ∧ (m = n ^ 2 / 4 ↔ balanced H))) ∧
  ∃ H : SimpleGraph V, shatter H ∧ balanced H ∧ H.edgeFinset.card = n ^ 2 / 4) := by
  classical
  intro n V U proper shatter triFree balanced
  constructor
  · intro H hs
    obtain ⟨⟨T,ht,_,hi⟩,hm,he⟩ := L_lib_3210.peel H hs Finset.univ
    simp [L_lib_3210.edges] at hi hm he
    refine ⟨⟨T,ht,hi⟩,?_⟩
    intro hn
    have hc : L_lib_3210.cap n = n^2/4 := by
      cases n with
      | zero => omega
      | succ k => rw [L_lib_3210.cap, ite_eq_right (by omega)]
    exact ⟨hc ▸ hm,fun h => L_lib_3210.extremal H (he hn h) h,L_lib_3210.balanced_count H⟩
  · let H := SimpleGraph.turanGraph n 2
    letI : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
    have hb := L_lib_3210.iso_balanced H SimpleGraph.Iso.refl
    exact ⟨H,L_lib_3210.cut_shatter H hb.choose_spec.2,hb,L_lib_3210.balanced_count H hb⟩
