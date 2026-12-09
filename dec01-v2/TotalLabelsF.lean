import Mathlib

namespace MatchingRectangleFloor.PairProfiles

/-- Two profiles suffice for an injection if equalities on opposite sides cannot
emanate from the same vertex towards two different neighbors. Use the first
member of each left fiber on the left and send its remaining members right. -/
theorem count {V A B : Type} [LinearOrder V] [Fintype V] [Fintype A] [Fintype B]
    (left : V → A) (right : V → B)
    (fork : ∀ v w z, v≠w → v≠z → left v=left w → right v=right z → w=z) :
    Fintype.card V ≤ Fintype.card A + Fintype.card B := by
  classical
  let later := fun v : V => ∃ u, u<v ∧ left u=left v
  let key := fun v : V => if later v then Sum.inr (right v) else Sum.inl (left v)
  have uniq : Function.Injective key := by
    intro v w same
    by_cases sv : later v
    · by_cases sw : later w
      · have rb : right v=right w := by simpa [key,sv,sw] using same
        by_contra vne
        obtain ⟨u,uv,ua⟩ := sv
        obtain ⟨z,zw,za⟩ := sw
        have uw := fork v u w (ne_of_gt uv) vne ua.symm rb
        have zv := fork w z v (ne_of_gt zw) (Ne.symm vne) za.symm rb.symm
        exact (lt_asymm (uw ▸ uv)) (zv ▸ zw)
      · simp [key,sv,sw] at same
    · by_cases sw : later w
      · simp [key,sv,sw] at same
      · have la : left v=left w := by simpa [key,sv,sw] using same
        rcases lt_trichotomy v w with vw | eq | wv
        · exact False.elim (sw ⟨v,vw,la⟩)
        · exact eq
        · exact False.elim (sv ⟨w,wv,la.symm⟩)
  simpa only [Fintype.card_sum] using Fintype.card_le_of_injective key uniq

/-- Each pair of prescribed distinct vertices may be sent to arbitrary distinct images. -/
theorem perm_two {V : Type} [DecidableEq V] {a b x y : V} (hab : a≠b) (hxy : x≠y) :
    ∃ π : Equiv.Perm V, π a=x ∧ π b=y := by
  let σ := Equiv.swap a x
  have sax : σ a=x := Equiv.swap_apply_left a x
  have bs : x≠σ b := fun eq => hab (σ.injective (sax.trans eq))
  refine ⟨σ.trans (Equiv.swap (σ b) y),?_,?_⟩
  · change Equiv.swap (σ b) y (σ a)=x
    rw [sax,Equiv.swap_apply_of_ne_of_ne bs hxy]
  · exact Equiv.swap_apply_left _ _

end MatchingRectangleFloor.PairProfiles

namespace MatchingRectangleFloor.PairProfiles
open Finset
abbrev V (m : ℕ) := Fin m
abbrev Col (m : ℕ) := Finset (V m) × Finset (V m)
abbrev Legal {m : ℕ} (p : Col m) := p.1.card+p.2.card = m+1

structure Game (m : ℕ) (L : Type) where
  leaf : Equiv.Perm (V m) → Col m → L
  ans : L → V m
  rect : ∀ π σ p q, Legal p → Legal q → leaf π p=leaf σ q → leaf π q=leaf π p
  correct : ∀ π p, Legal p → ans (leaf π p) ∈ p.1 ∧ π (ans (leaf π p))∈p.2

namespace Game
variable {m : ℕ} {L : Type} [Fintype L] [DecidableEq L] (G : Game m L)

def single (w : V m) : Col m := (univ,{w})
def pairCol (a b v : V m) : Col m := ({a,b},univ.erase v)

theorem legal_single (w : V m) : Legal (single w) := by simp [Legal,single]
theorem legal_omit {a b : V m} (ab : a≠b) (v : V m) : Legal (pairCol a b v) := by
  have pos := v.isLt
  simp [Legal,pairCol,ab] <;> omega

def main (j w : V m) := G.leaf (Equiv.swap j w) (single w)
def fiber (j : V m) : Finset L := univ.filter (fun l => G.ans l=j)
def extra (j : V m) : Finset L := G.fiber j \ univ.image (G.main j)

theorem image_single (π : Equiv.Perm (V m)) (v : V m) :
    π (G.ans (G.leaf π (single v)))=v :=
  mem_singleton.mp (G.correct π (single v) (legal_single v)).2

theorem ans_main (j w : V m) : G.ans (G.main j w)=j := by
  apply (Equiv.swap j w).injective
  change Equiv.swap j w (G.ans (G.leaf (Equiv.swap j w) (single w)))=_
  rw [G.image_single,Equiv.swap_apply_left]

theorem image_main {j w : V m} {p : Col m} (legal : Legal p) (π : Equiv.Perm (V m))
    (eq : G.leaf π p = G.main j w) : π j = w := by
  have crossed := G.rect π (Equiv.swap j w) p (single w) legal (legal_single w) eq
  have img := G.image_single π w
  rw [crossed,eq,G.ans_main] at img
  exact img

theorem main_inj (j : V m) : Function.Injective (G.main j) := by
  intro u v eq
  have img := G.image_main (legal_single u) (Equiv.swap j u) eq
  simpa using img

theorem fiber_card (j : V m) : (G.fiber j).card=m+(G.extra j).card := by
  have sub : univ.image (G.main j) ⊆ G.fiber j := by
    intro l mem; obtain ⟨w,_,rfl⟩ := mem_image.mp mem
    simp [fiber,G.ans_main]
  have span : (univ.image (G.main j)).card=m := by
    rw [card_image_of_injective _ (G.main_inj j)];simp
  have d := card_sdiff_of_subset sub
  have lower := card_le_card sub
  change _ = _ + (G.fiber j \ univ.image (G.main j)).card
  omega

theorem normal {j : V m} {π : Equiv.Perm (V m)} {p : Col m} (lg : Legal p)
    (out : G.ans (G.leaf π p)=j) (ordinary : G.leaf π p ∉ G.extra j) :
    G.leaf π p=G.main j (π j) := by
  have member : G.leaf π p∈G.fiber j := by simpa [fiber] using out
  have inside : G.leaf π p∈univ.image (G.main j) := by
    by_contra absent
    exact ordinary (mem_sdiff.mpr ⟨member,absent⟩)
  obtain ⟨w,_,eq⟩ := mem_image.mp inside
  rw [G.image_main lg π eq.symm]
  exact eq.symm

noncomputable def origin (a : V m) (l : L) : V m := by
  classical
  exact if h : ∃ w, ∃ π, G.leaf π (single w)=l then h.choose else a

theorem origin_spec (a w : V m) (π : Equiv.Perm (V m)) :
    G.origin a (G.leaf π (single w))=w := by
  classical
  let l := G.leaf π (single w)
  have ex : ∃ z, ∃ σ, G.leaf σ (single z)=l := ⟨w,π,rfl⟩
  change G.origin a l=w
  simp only [origin,dif_pos ex]
  obtain ⟨σ,eq⟩ := ex.choose_spec
  have cross := G.rect π σ (single w) (single ex.choose) (legal_single w) (legal_single _) eq.symm
  have first := G.image_single π ex.choose
  rw [cross,G.image_single] at first
  exact first.symm

noncomputable def bad (a b : V m) : Finset (V m) :=
  ((G.extra a) ∪ (G.extra b)).image (G.origin a)

theorem rigid {a b j w : V m} (key : j=a ∨ j=b) (ok : w∉G.bad a b)
    (π : Equiv.Perm (V m)) (val : π j=w) :
    G.leaf π (single w)=G.main j w := by
  have out := π.injective ((G.image_single π w).trans val.symm)
  have ordinary : G.leaf π (single w) ∉ G.extra j := by
    intro hit
    have mem : G.leaf π (single w) ∈ G.extra a ∪ G.extra b := by
      rcases key with rfl | rfl
      · exact mem_union_left _ hit
      · exact mem_union_right _ hit
    exact ok (mem_image.mpr ⟨_,mem,G.origin_spec a w π⟩)
  simpa [val] using G.normal (legal_single w) out ordinary

noncomputable def profile (a b j v : V m) : Finset {l // l ∈ G.extra j} := by
  classical
  exact univ.filter (fun l => ∃ π, G.leaf π (pairCol a b v)=l.val)

theorem forced {a b v w j : V m} (ab : a≠b) (π : Equiv.Perm (V m))
    (same : G.profile a b j v=G.profile a b j w)
    (atv : G.ans (G.leaf π (pairCol a b v))=j) (atw : G.ans (G.leaf π (pairCol a b w))≠j) :
    G.leaf π (pairCol a b v)=G.main j (π j) := by
  classical
  apply G.normal (legal_omit ab v) atv
  intro extra
  let l : {l // l∈G.extra j} := ⟨_,extra⟩
  have yes : l∈G.profile a b j v := by
    simpa [profile] using (show ∃ σ, G.leaf σ (pairCol a b v)=l.val from ⟨π,rfl⟩)
  rw [same] at yes
  obtain ⟨σ,eq⟩ : ∃ σ, G.leaf σ (pairCol a b w)=l.val := by simpa [profile] using yes
  have crossed := G.rect π σ (pairCol a b v) (pairCol a b w) (legal_omit ab _) (legal_omit ab _) eq.symm
  exact atw ((congrArg G.ans crossed).trans atv)

theorem exits {a b : V m} (ab : a≠b) (π : Equiv.Perm (V m)) :
    G.ans (G.leaf π (pairCol a b (π a)))=b ∧ G.ans (G.leaf π (pairCol a b (π b)))=a := by
  constructor
  · have c := G.correct π (pairCol a b (π a)) (legal_omit ab _)
    have ans : G.ans (G.leaf π (pairCol a b (π a)))=a ∨ G.ans (G.leaf π (pairCol a b (π a)))=b := by simpa [pairCol] using c.1
    apply ans.resolve_left
    intro e
    have no := (mem_erase.mp c.2).1
    exact no (congrArg π e)
  · have c := G.correct π (pairCol a b (π b)) (legal_omit ab _)
    have ans : G.ans (G.leaf π (pairCol a b (π b)))=a ∨ G.ans (G.leaf π (pairCol a b (π b)))=b := by simpa [pairCol] using c.1
    apply ans.resolve_right
    intro e
    exact (mem_erase.mp c.2).1 (congrArg π e)

theorem no_fork {a b v w z : V m} (ab : a≠b) (vw : v≠w) (vz : v≠z)
    (ow : w∉G.bad a b) (oz : z∉G.bad a b)
    (la : G.profile a b a v=G.profile a b a w)
    (rb : G.profile a b b v=G.profile a b b z) : w=z := by
  by_contra wz
  obtain ⟨π,pw,pv⟩ := perm_two ab (Ne.symm vw)
  obtain ⟨σ,sv,sz⟩ := perm_two ab vz
  obtain ⟨τ,tw,tz⟩ := perm_two ab wz
  have ep := G.exits ab π
  have es := G.exits ab σ
  rw [pw,pv] at ep
  rw [sv,sz] at es
  have aa := G.forced ab π la ep.2 (fun eq => ab (eq.symm.trans ep.1))
  have bb := G.forced ab σ rb es.1 (fun eq => ab (es.2.symm.trans eq))
  rw [pw] at aa
  rw [sz] at bb
  have ta := G.rigid (Or.inl rfl) ow τ tw
  have tb := G.rigid (Or.inr rfl) oz τ tz
  have ca := G.rect τ π (single w) (pairCol a b v) (legal_single w) (legal_omit ab v) (ta.trans aa.symm)
  have cb := G.rect τ σ (single z) (pairCol a b v) (legal_single z) (legal_omit ab v) (tb.trans bb.symm)
  exact ab ((G.ans_main a w).symm.trans ((congrArg G.ans ((ca.trans ta).symm.trans (cb.trans tb))).trans (G.ans_main b z)))

/-- Each pair of outputs forces a logarithmic number of labels beyond
the singleton-image labels. The two profiles are priced separately. -/
theorem individual_profiles {a b : V m} (ab : a≠b) :
    m ≤ (G.extra a).card+(G.extra b).card+2^(G.extra a).card+2^(G.extra b).card := by
  classical
  let S := (G.bad a b)ᶜ
  let left := fun v : S => G.profile a b a v
  let right := fun v : S => G.profile a b b v
  have bound := count left right (by
    intro v w z vw vz la rb
    apply Subtype.ext
    apply G.no_fork ab (fun eq => vw (Subtype.ext eq)) (fun eq => vz (Subtype.ext eq)) _ _ la rb
    · exact mem_compl.mp w.property
    · exact mem_compl.mp z.property)
  have size : S.card ≤ 2^(G.extra a).card+2^(G.extra b).card := by simpa using bound
  have limit : (G.bad a b).card ≤ (G.extra a).card+(G.extra b).card :=
    card_image_le.trans (card_union_le _ _)
  have rem : S.card=m-(G.bad a b).card := by simp [S,card_compl]
  omega

end Game
end MatchingRectangleFloor.PairProfiles

namespace MatchingRectangleFloor.PairProfiles.Game
open Finset
variable {m : ℕ} {L : Type} [Fintype L] [DecidableEq L] (G : Game m L)

/-- At most one output can have h or fewer surplus labels when the image set
exceeds the two profile capacities. -/
theorem rare_small (h : ℕ) (large : 2 * h + 2 ^ (h + 1) < m)
    (a b : V m) (sa : (G.extra a).card≤h) (sb : (G.extra b).card≤h) : a=b := by
  by_contra ab
  have bound := G.individual_profiles ab
  have pa := Nat.pow_le_pow_right (by decide : 0<2) sa
  have pb := Nat.pow_le_pow_right (by decide : 0<2) sb
  rw [pow_succ] at large
  omega

/-- At every finite scale, all but one output contribute logarithmically many
labels beyond their m mandatory singleton-image labels. -/
theorem total_labels (G : Game m L) (h : ℕ) (large : 2 * h + 2 ^ (h + 1) < m) :
    m*m + (m-1)*(h+1) ≤ Fintype.card L := by
  classical
  have pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) large
  have chosen : ∃ a : V m, ∀ b : V m, b≠a → h+1≤(G.extra b).card := by
    by_cases small : ∃ a : V m, (G.extra a).card≤h
    · obtain ⟨a,sa⟩ := small
      refine ⟨a,fun b ba => ?_⟩
      by_contra low
      exact ba (G.rare_small h large b a (by omega) sa)
    · refine ⟨⟨0,pos⟩,fun b _ => ?_⟩
      by_contra low
      exact small ⟨b,by omega⟩
  obtain ⟨a,other⟩ := chosen
  have part := Finset.card_eq_sum_card_fiberwise (f := G.ans) (s := (univ : Finset L)) (t := (univ : Finset (V m)))
    (fun l _ => Finset.mem_univ (G.ans l))
  have count : Fintype.card L=m*m+∑ j : V m,(G.extra j).card := by
    change (univ : Finset L).card=_ 
    rw [part]
    change (∑ j : V m,(G.fiber j).card)=_
    simp only [G.fiber_card,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  have estimate : (∑ _j ∈ univ.erase a,(h+1)) ≤ ∑ j ∈ univ.erase a,(G.extra j).card := by
    apply sum_le_sum
    intro b hb
    exact other b (mem_erase.mp hb).1
  have num : (univ.erase a).card=m-1 := by simp
  simp only [sum_const,num,nsmul_eq_mul,Nat.cast_id] at estimate
  have tot := Finset.sum_erase_add univ (fun j => (G.extra j).card) (mem_univ a)
  omega

end MatchingRectangleFloor.PairProfiles.Game
