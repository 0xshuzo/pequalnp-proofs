import PEqualNP.Outside.L_meta_971

namespace PEqualNP.Outside.L_meta_971_aux
variable {n : ℕ} {G : Fin n → Fin n → Prop} {D : Dag}
theorem partial_exits (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D)
    {pos : Fin n → ℕ × Bool} (hpos : k4_Pos n G D pos) (T J H : Finset (Fin n))
    (A : Fin n → Finset (Fin n))
    (incl : H ⊆ T) (hJ : ∀ i ∈ J, i ∈ ineligSet n D ∧ (∃ a ∈ T, G i a) ∧ ∀ f ∈ H, ∃ a ∈ A f, G i a)
    (hA : ∀ f ∈ H, (∀ a ∈ A f, ∀ b ∈ A f, ¬ G a b) ∧ T.erase f ⊆ A f ∧ ∃ a ∈ A f, G f a) :
    J.card + H.card ≤ (exitArcs n D (carrierT n D T)).card := by
  classical
  obtain ⟨hsub, hcard⟩ := k4_exits_ge hpos T J (fun i hi => ⟨(hJ i hi).1, (hJ i hi).2.1⟩)
  have hex : ∀ f ∈ H, ∃ e : ℕ × Bool, e.1 < D.length ∧ tag D e.1 = true ∧
      f ∈ supp n D (src D e) ∧ f ∉ supp n D (n + e.1) ∧ Disjoint (supp n D (src D e)) (A f) := by
    intro f hf
    obtain ⟨j, s, h1, h2, h4, h5, h6⟩ := sem_exposure hG hS hC (A f) (hA f hf).1 f (hA f hf).2.2
    exact ⟨(j, s), h1, h2, h4, h5, h6⟩
  choose! w hw using hex
  have hinj : Set.InjOn w H := by
    intro f hf g hg hfg
    by_contra hne
    exact Finset.disjoint_left.1 (hw f hf).2.2.2.2 (hfg ▸ (hw g hg).2.2.1)
      ((hA f hf).2.1 (Finset.mem_erase.2 ⟨fun h => hne h.symm, incl hg⟩))
  have hdis : Disjoint (J.image pos) (H.image w) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he1
    obtain ⟨f, hf, hfe⟩ := Finset.mem_image.1 he2
    obtain ⟨a, ha, hia⟩ := (hJ i hi).2.2 f hf
    exact Finset.disjoint_left.1 (hw f hf).2.2.2.2
      (hfe ▸ (hpos.1 i (hJ i hi).1).2.2.1 a hia) ha
  have hsub2 : H.image w ⊆ exitArcs n D (carrierT n D T) := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨h1, h2, h4, h5, h6⟩ := hw f hf
    refine k4_mem_exit.2 ⟨h1, ⟨f, Finset.mem_inter.2 ⟨h4, incl hf⟩⟩, ?_⟩
    rintro ⟨g, hg⟩
    rw [Finset.mem_inter] at hg
    have hgs : g ∈ supp n D (src D (w f)) := sem_supp_and_sub hS h1 h2 (w f).2 hg.1
    exact Finset.disjoint_left.1 h6 hgs
      ((hA f hf).2.1 (Finset.mem_erase.2 ⟨fun h => h5 (h ▸ hg.1), hg.2⟩))
  have := Finset.card_le_card (Finset.union_subset hsub hsub2)
  rw [Finset.card_union_of_disjoint hdis, hcard, Finset.card_image_of_injOn hinj] at this
  exact this


end PEqualNP.Outside.L_meta_971_aux
namespace Merge9800
open PEqualNP.Outside.L_meta_971_aux
variable {n : ℕ} {D : Dag}

theorem step (hS : Strict n D) {P : Finset (Fin n)} {x : Fin n} (hx : x∉P)
    {w : ℕ} (xw : x∈supp n D w) (pw : (supp n D w ∩ P).Nonempty) :
    (merges n D (carrierT n D P)).card < (merges n D (carrierT n D (insert x P))).card := by
  classical
  let mixed (v : ℕ) := x∈supp n D v ∧ (supp n D v ∩ P).Nonempty
  have existsMixed : ∃v,mixed v := ⟨w,xw,pw⟩
  have spec := Nat.find_spec existsMixed
  have minimal : ∀ v, v < Nat.find existsMixed → ¬mixed v := fun v hv => Nat.find_min existsMixed hv
  generalize Nat.find existsMixed = q at spec minimal
  obtain ⟨qx,qp⟩ := spec
  have qbound := sem_supp_lt qx
  have qlarge : n≤q := by
    by_contra! h
    have hinput : supp n D q = {⟨q,h⟩} := supp_input D ⟨q,h⟩
    obtain ⟨p,hp⟩ := qp
    obtain ⟨pm,pp⟩ := Finset.mem_inter.mp hp
    rw [hinput,Finset.mem_singleton] at pm qx
    exact hx ((qx.trans pm.symm).symm ▸ pp)
  obtain ⟨j,rfl⟩ : ∃j,q=n+j := ⟨q-n,by omega⟩
  have hj : j<D.length := by omega
  obtain ⟨al,bl,-⟩ := hS j hj
  obtain ⟨y,hy⟩ := qp
  obtain ⟨qy,yp⟩ := Finset.mem_inter.mp hy
  have lift {v : ℕ} (hv : v∈carrierT n D P) : v∈carrierT n D (insert x P) := by
    obtain ⟨a,ha⟩ := k4_mem_carrier.mp hv
    obtain ⟨am,ap⟩ := Finset.mem_inter.mp ha
    exact k4_mem_carrier.mpr ⟨a,Finset.mem_inter.mpr ⟨am,Finset.mem_insert_of_mem ap⟩⟩
  have sub : merges n D (carrierT n D P) ⊆ merges n D (carrierT n D (insert x P)) := by
    intro k hk
    obtain ⟨hr,out,oa,ob⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hr,lift out,lift oa,lift ob⟩
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩)
  intro eqm
  have consume (a b : ℕ) (ha : a<n+j) (hb : b<n+j)
      (xa : x∈supp n D a) (yb : y∈supp n D b) :
      a∈carrierT n D (insert x P) ∧ b∈carrierT n D (insert x P) ∧ a∉carrierT n D P := by
    exact ⟨k4_mem_carrier.mpr ⟨x,Finset.mem_inter.mpr ⟨xa,Finset.mem_insert_self _ _⟩⟩,
      k4_mem_carrier.mpr ⟨y,Finset.mem_inter.mpr ⟨yb,Finset.mem_insert_of_mem yp⟩⟩,
      fun hp => minimal a ha ⟨xa,k4_mem_carrier.mp hp⟩⟩
  have out : n+j ∈ carrierT n D (insert x P) := k4_mem_carrier.mpr
    ⟨x,Finset.mem_inter.mpr ⟨qx,Finset.mem_insert_self _ _⟩⟩
  have joined (aa : opA D j∈carrierT n D (insert x P)) (bb : opB D j∈carrierT n D (insert x P)) :
      opA D j∈carrierT n D P ∧ opB D j∈carrierT n D P := by
    have hk : j∈merges n D (carrierT n D (insert x P)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,out,aa,bb⟩
    rw [←eqm] at hk
    exact (Finset.mem_filter.mp hk).2.2
  cases ht : tag D j
  · rw [sem_supp_or hS hj ht,Finset.mem_union] at qx qy
    rcases qx with xa|xb <;> rcases qy with ya|yb
    · exact minimal _ al ⟨xa,y,Finset.mem_inter.mpr ⟨ya,yp⟩⟩
    · obtain ⟨a,b,na⟩ := consume _ _ al bl xa yb
      exact na (joined a b).1
    · obtain ⟨b,a,nb⟩ := consume _ _ bl al xb ya
      exact nb (joined a b).2
    · exact minimal _ bl ⟨xb,y,Finset.mem_inter.mpr ⟨yb,yp⟩⟩
  · rw [sem_supp_and hS hj ht,Finset.mem_inter] at qx qy
    exact minimal _ al ⟨qx.1,y,Finset.mem_inter.mpr ⟨qy.1,yp⟩⟩

theorem support_price (hS : Strict n D) (P : Finset (Fin n)) (w : ℕ) (h : P ⊆ supp n D w) :
    P.card ≤ (merges n D (carrierT n D P)).card+1 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x P hx ih =>
    have sub : P ⊆ supp n D w := fun v hv => h (Finset.mem_insert_of_mem hv)
    by_cases ne : P.Nonempty
    · obtain ⟨y,hy⟩ := ne
      have more := step hS hx (h (Finset.mem_insert_self _ _)) ⟨y,Finset.mem_inter.mpr ⟨sub hy,hy⟩⟩
      have prev := ih sub
      rw [Finset.card_insert_of_notMem hx]
      omega
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      simp [empty]
end Merge9800

namespace PEqualNP.Outside.L_meta_9792.GeneralPanel
open PEqualNP.Outside.L_meta_971_aux
variable {n : Nat} {G : Fin n → Fin n → Prop} [DecidableRel G]
def nbr (G : Fin n → Fin n → Prop) [DecidableRel G] (v : (Fin n)) := Finset.univ.filter fun i => G v i

def Data (G : Fin n → Fin n → Prop) (Z T U H : Finset (Fin n)) (A : (Fin n) → Finset (Fin n)) : Prop :=
  H ⊆ T ∧ (∀i∈Z,i∉U → (∃a∈T,G i a) ∧ ∀ f∈H,∃a∈A f,G i a) ∧
  ∀ f∈H, (∀ a∈A f,∀ b∈A f,¬G a b) ∧ T.erase f ⊆ A f ∧ ∃ a∈A f,G f a
def every (S : Finset (Fin n)) (p : Fin n → Bool) :=
  (List.finRange n).all fun i => if i ∈ S then p i else true
def someEntry (S : Finset (Fin n)) (p : Fin n → Bool) :=
  (List.finRange n).any fun i => decide (i ∈ S) && p i
theorem every_ok {S : Finset (Fin n)} {p : Fin n → Bool} (h : every S p=true)
    {i : Fin n} (mem : i ∈ S) : p i = true := by
  have z := List.all_eq_true.mp h i (by simp)
  simpa [mem] using z
theorem some_ok {S : Finset (Fin n)} {p : Fin n → Bool} (h : someEntry S p=true) :
    ∃ i∈S, p i=true := by
  obtain ⟨i,_,z⟩ := List.any_eq_true.mp h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp z
  exact ⟨i, of_decide_eq_true a,b⟩

def dataBit (G : Fin n → Fin n → Prop) [DecidableRel G] (Z T U H : Finset (Fin n))
    (A : Fin n → Finset (Fin n)) :=
  decide (H ⊆ T) && ((every Z fun i =>
    if i ∈ U then true else
      (someEntry T fun a => decide (G i a)) && every H (fun f =>
        someEntry (A f) (fun a => decide (G i a)))) &&
    every H (fun f => (every (A f) fun a => every (A f) (fun b => !decide (G a b))) &&
      (decide (T.erase f ⊆ A f) && someEntry (A f) (fun a => decide (G f a)))))

theorem dataBit_ok {G : Fin n → Fin n → Prop} [DecidableRel G] {Z T U H : Finset (Fin n)}
    {A : Fin n → Finset (Fin n)} (h : dataBit G Z T U H A=true) : Data G Z T U H A := by
  obtain ⟨sub,rest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨rows,cols⟩ := Bool.and_eq_true_iff.mp rest
  refine ⟨of_decide_eq_true sub,?_,?_⟩
  · intro i hz miss
    have q := every_ok rows hz
    simp only [miss,if_false] at q
    obtain ⟨can,visible⟩ := Bool.and_eq_true_iff.mp q
    obtain ⟨a,ha,edge⟩ := some_ok can
    refine ⟨⟨a,ha,of_decide_eq_true edge⟩,?_⟩
    intro f hf
    obtain ⟨b,hb,edge⟩ := some_ok (every_ok visible hf)
    exact ⟨b,hb,of_decide_eq_true edge⟩
  · intro f hf
    obtain ⟨ind,rest⟩ := Bool.and_eq_true_iff.mp (every_ok cols hf)
    obtain ⟨sub,occ⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨v,hv,edge⟩ := some_ok occ
    refine ⟨?_,of_decide_eq_true sub,⟨v,hv,of_decide_eq_true edge⟩⟩
    intro a ha b hb e
    have no := every_ok (every_ok ind ha) hb
    simpa [e] using no

inductive Good (G : Fin n → Fin n → Prop) [DecidableRel G] (k : ℕ) : Finset (Fin n) → Prop where
 | done (Z T U H : Finset (Fin n)) (A : (Fin n) → Finset (Fin n)) (data : Data G Z T U H A)
     (price : U.card+2*T.card ≤ k+H.card) : Good G k Z
 | pivot (Z T U H : Finset (Fin n)) (A : (Fin n) → Finset (Fin n)) (z : (Fin n)) (data : Data G Z T U H A)
     (price : U.card+2*T.card+1 ≤ k+H.card+(nbr G z ∩ T).card)
     (child : Good G k (Z.erase z)) : Good G k Z


def atlas (B : Nat → Finset (Fin n)) : List (Nat × Nat) → Fin n → Finset (Fin n)
 | [],_ => ∅
 | (a,b)::rest,i => if i.val=a then B b else atlas B rest i

theorem directRow (G : Fin n→Fin n→Prop) [DecidableRel G] (B : Nat→Finset (Fin n))
    (k z t u h : Nat) (xs : List (Nat×Nat))
    (ok : dataBit G (B z) (B t) (B u) (B h) (atlas B xs)=true ∧ (B u).card+2*(B t).card≤k+(B h).card) :
    Good G k (B z) :=
  .done _ _ _ _ _ (dataBit_ok ok.1) ok.2

theorem pivotRow (G : Fin n→Fin n→Prop) [DecidableRel G] (B : Nat→Finset (Fin n))
    (k z t u h : Nat) (xs : List (Nat×Nat)) (p : Fin n) (c : Nat)
    (ok : dataBit G (B z) (B t) (B u) (B h) (atlas B xs)=true ∧
       (B u).card+2*(B t).card+1≤k+(B h).card+(nbr G p ∩ B t).card ∧ (B z).erase p=B c)
    (pr : Good G k (B c)) : Good G k (B z) :=
  .pivot _ _ _ _ _ p (dataBit_ok ok.1) ok.2.1 (ok.2.2.symm ▸ pr)
theorem merges_mono {D : Dag} {T P : Finset (Fin n)} (h : P ⊆ T) :
    merges n D (carrierT n D P) ⊆ merges n D (carrierT n D T) := by
  have lift {w : ℕ} (hw : w∈carrierT n D P) : w∈carrierT n D T := by
    obtain ⟨v,hv⟩ := k4_mem_carrier.mp hw
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hv
    exact k4_mem_carrier.mpr ⟨v,Finset.mem_inter.mpr ⟨a,h b⟩⟩
  intro j hj
  obtain ⟨hr,out,a,b⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hr,lift out,lift a,lift b⟩

theorem charge {D : Dag} (hG : sem_Gr G) (live : StrictLive n D) (sem : sem_Comp n G D)
    {Z T U H : Finset (Fin n)} {A : (Fin n) → Finset (Fin n)} (inc : ineligSet n D ⊆ Z) (dat : Data G Z T U H A) :
    2*n-1+Bzero n D+H.card+(merges n D (carrierT n D T)).card ≤ D.length+U.card+2*T.card := by
  classical
  let I := ineligSet n D
  let E := eligSet n D
  have total : I.card+E.card=n := by
    simpa [I,ineligSet,E] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E)
  obtain ⟨pos,hp⟩ := k4_assigned hG live sem
  obtain ⟨b,hb⟩ := sem_exists_pureBranch hG live.1 sem
  have bal := k4_budget hG live sem b hb T
  change _+_+E.card≤_ at bal
  have ex := partial_exits hG live.1 sem hp T (I \ U) H A dat.1 (by
    intro i hi
    obtain ⟨hi,hu⟩ := Finset.mem_sdiff.mp hi
    exact ⟨hi,dat.2.1 i (inc hi) hu⟩) dat.2.2
  have ij : I ⊆ (I \ U) ∪ U := by
    intro i hi
    by_cases hu : i∈U
    · exact Finset.mem_union_right _ hu
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hu⟩)
  have si := (Finset.card_le_card ij).trans (Finset.card_union_le _ _)
  have raw := surplus_identity live
  have plus := totalSurplus_split n D
  have starts := (live.1 0 (List.length_pos_iff.mpr live.2.2)).1
  have positive : 0 < n := by omega
  omega

theorem panelBound {k : ℕ} {Z : Finset (Fin n)} {D : Dag} (hG : sem_Gr G) (live : StrictLive n D)
    (sem : sem_Comp n G D) (inc : ineligSet n D ⊆ Z) (valid : Good G k Z) : 2*n-1+Bzero n D≤D.length+k := by
  classical
  induction valid with
  | done Z T U H A dat price =>
    have c := charge hG live sem inc dat
    omega
  | pivot Z T U H A z dat price child ih =>
    by_cases hz : z∈ineligSet n D
    · have c := charge hG live sem inc dat
      obtain ⟨pos,hp⟩ := k4_assigned hG live sem
      have prop : nbr G z ∩ T ⊆ supp n D (src D (pos z)) := by
        intro a ha
        exact (hp.1 z hz).2.2.1 a (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
      have m := Merge9800.support_price live.1 (nbr G z ∩ T) (src D (pos z)) prop
      have incl := Finset.card_le_card (merges_mono (D:=D) (Finset.inter_subset_right : nbr G z ∩ T ⊆ T))
      omega
    · exact ih (fun i hi => Finset.mem_erase.mpr ⟨fun e => hz (e ▸ hi),inc hi⟩)

def mask (G : Fin n → Fin n → Prop) [DecidableRel G] (T : Finset (Fin n)) (i : Fin n) :=
  T.filter (G i)
def masks (G : Fin n → Fin n → Prop) [DecidableRel G] (T J : Finset (Fin n)) :=
  (J.image (mask G T)).filter (fun s=>2≤s.card)
def produced (n : Nat) (D : Dag) (T : Finset (Fin n)) :=
  (merges n D (carrierT n D T)).image (fun j=>supp n D (n+j) ∩ T)
theorem witnessMask {D : Dag} (strict : Strict n D)
    (B T : Finset (Fin n)) (sub : T ⊆ B) (i : Fin n) (w : Nat)
    (exactAt : ∀ a∈B,(a∈supp n D w ↔ G i a)) (large : 2 ≤ (mask G T i).card) :
    mask G T i ∈ produced n D T := by
  have eq : supp n D w ∩ T = mask G T i := by
    ext a
    simp only [Finset.mem_inter, mask, Finset.mem_filter]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨k,(exactAt a (sub k)).mp h⟩
    · rintro ⟨k,h⟩
      exact ⟨(exactAt a (sub k)).mpr h,k⟩
  obtain ⟨j,hj,hv⟩ := k4_mask_gate strict T w (eq.symm ▸ large)
  exact Finset.mem_image.mpr ⟨j,hj,hv.trans eq⟩
theorem maskZero {D : Dag} (graph : sem_Gr G) (live : StrictLive n D) (sem : sem_Comp n G D)
    (zero : Bzero n D=0) (B T J : Finset (Fin n)) (stable : ∀ a∈B,∀ b∈B,¬G a b)
    (sub : T ⊆ B) (inc : J ⊆ ineligSet n D) :
    (masks G T J).card ≤ (merges n D (carrierT n D T)).card := by
  classical
  have cover : masks G T J ⊆ produced n D T := by
    intro m mem
    obtain ⟨pair,large⟩ := Finset.mem_filter.mp mem
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp pair
    obtain ⟨j,s,-,-,-,eq⟩ := sem_exact_nbhd graph live.1 sem B stable
      (sem_noempty_chain_out graph live sem zero (inc hi))
    exact witnessMask live.1 B T sub i _ eq large
  exact (Finset.card_le_card cover).trans Finset.card_image_le

theorem maskOne {D : Dag} (graph : sem_Gr G) (live : StrictLive n D) (sem : sem_Comp n G D)
    (one : Bzero n D ≤ 1) (B T J : Finset (Fin n)) (stable : ∀ a∈B,∀ b∈B,¬G a b)
    (sub : T ⊆ B) (inc : J ⊆ ineligSet n D) (allNeighbors : ∀ i∈J,∀ a,G i a → a∈B) :
    (masks G T J).card ≤ (merges n D (carrierT n D T)).card+1 := by
  classical
  have cover : ∀ a ∈ masks G T J,∀ b ∈ masks G T J,a ≠ b →
      a ∈ produced n D T ∨ b ∈ produced n D T := by
    intro a ha b hb neq
    obtain ⟨ia,la⟩ := Finset.mem_filter.mp ha
    obtain ⟨ib,lb⟩ := Finset.mem_filter.mp hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ia
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ib
    have ki : k≠i := fun e => neq (congrArg (mask G T) e.symm)
    obtain ⟨v,kv,off⟩ := graph.2.2.1 _ _ ki
    rcases sem_shared_empty graph live sem one B stable (inc hi) (inc hk)
      ⟨v,allNeighbors k hk v kv,kv,off⟩ with ⟨j,s,-,-,-,eq⟩|⟨j,s,-,-,-,eq⟩
    · exact Or.inl (witnessMask live.1 B T sub i _ eq la)
    · exact Or.inr (witnessMask live.1 B T sub k _ eq lb)
  obtain ⟨Z,-,count,pr⟩ := sem_all_but_one (masks G T J) (fun m=>m∈produced n D T) cover
  have l : Z.card ≤ (produced n D T).card := Finset.card_le_card pr
  have h : (produced n D T).card ≤ (merges n D (carrierT n D T)).card := Finset.card_image_le
  omega


end PEqualNP.Outside.L_meta_9792.GeneralPanel
namespace Geometry9792
set_option maxHeartbeats 0
set_option maxRecDepth 20000
abbrev V := Fin 24
abbrev R := Fin 30
abbrev L := Fin 11
abbrev J := Fin 4
def adj : Array Nat := #[0xa08000,0x410000,0x822000,0x46000,0x8c000,0x11a000,0x234000,0x468000,0x8d0000,0x1a0000,0x340000,0x682000,0xd04000,0x82c,0x1058,0xb1,0x162,0x2c4,0x588,0xb10,0x1620,0xc41,0x1882,0x1105]

def G (u v : V) := ((adj[u.val]?).getD 0).testBit v.val = true
instance (u v : V) : Decidable (G u v) := by unfold G; infer_instance
def left (u : V) := u.val < 13
instance (v : V) : Decidable (left v) := by unfold left; infer_instance

structure Valid (f : V → V) : Prop where
  inj : Function.Injective f
  side : ∀ v, left (f v) ↔ left v
  adj : ∀ u v, G (f u) (f v) ↔ G u v

theorem validId : Valid id := ⟨fun _ _ h => h,fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩
theorem validComp {f g : V → V} (hf : Valid f) (hg : Valid g) : Valid (g ∘ f) :=
  ⟨hg.inj.comp hf.inj,fun v => (hg.side (f v)).trans (hf.side v),
   fun u v => (hg.adj (f u) (f v)).trans (hf.adj u v)⟩
def generators : Array Nat := #[0x9,0x1,0x2,0x0,0x4,0x8,0x5,0xb,0x6,0x3,0xa,0xc,0x7,0x17,0xf,0x13,0x10,0xd,0x15,0xe,0x12,0x14,0x16,0x11,0x4,0x1,0x3,0xa,0x9,0x8,0x5,0xb,0x6,0x2,0x0,0x7,0xc,0x12,0x14,0x13,0x10,0xd,0x15,0x11,0x17,0xf,0x16,0xe,0x9,0x1,0xa,0x3,0x4,0x8,0x6,0xb,0x5,0x0,0x2,0x7,0xc,0x12,0xe,0x13,0x10,0x15,0xd,0xf,0x17,0x11,0x16,0x14,0x9,0x1,0x2,0x3,0x4,0xb,0xc,0x8,0x7,0x0,0xa,0x5,0x6,0xd,0xe,0x13,0x16,0x17,0x12,0xf,0x15,0x14,0x10,0x11]

def generator (j : J) (i : V) : V := Fin.ofNat 24 ((generators[j.val*24+i.val]?).getD 0)
theorem genInj : ∀ j : J, ∀ u v : V, generator j u = generator j v → u=v := by decide +kernel
theorem genSide : ∀ j : J, ∀ v : V, left (generator j v) ↔ left v := by decide +kernel
theorem genAdj : ∀ j : J, ∀ u v : V, G (generator j u) (generator j v) ↔ G u v := by decide +kernel
theorem genValid (j : J) : Valid (generator j) :=
  ⟨fun _ _ h => genInj j _ _ h,genSide j,genAdj j⟩

def walk : List J → (V → V)
  | [] => id
  | j::js => generator j ∘ walk js
theorem walkValid (w : List J) : Valid (walk w) := by
  induction w with
  | nil => exact validId
  | cons j js ih => exact validComp ih (genValid j)
def paths : Array (List J) := #[[1, 2, 0, 1],[1, 1, 0, 0],[1, 1, 2],[0, 0],[1],[2, 1, 2],[0, 1],[1, 0, 2],[0, 0, 1, 0],[3],[0, 0],[1, 2, 0, 1],[],[1, 1, 2],[1, 2, 0, 1],[1, 0, 0],[1, 0, 1, 0, 0],[3],[1, 0, 2],[1, 0, 1, 3],[3],[1, 0],[],[],[0, 1, 0],[],[2, 1, 0],[1, 0, 1, 0, 0],[3],[1, 0, 0],[2, 0, 1],[3],[3, 1, 1, 2, 0],[1, 1, 2],[0, 1, 0],[1, 1, 2],[1, 1, 2],[],[2, 1],[1, 1, 2],[0, 1, 0, 3],[0, 1, 0],[0, 3, 1, 0],[1, 1, 2],[0, 1, 0],[0, 1, 0],[0, 1, 0],[0, 0],[],[0, 0],[1, 0],[1, 0, 1, 3],[0, 1, 0],[0, 1, 0, 3],[0, 0],[1, 2, 0, 1],[1, 1, 0, 0],[1, 1, 2],[0, 0],[1],[2, 1, 2],[0, 1],[1, 0, 2],[0, 0, 1, 0],[0, 0],[0, 0],[1, 2, 0, 1],[],[1, 1, 2],[1, 2, 0, 1],[1, 0, 0],[1, 0, 1, 0, 0],[0, 0],[1, 0, 2],[0, 1, 0],[1, 2, 0, 1],[1, 0],[],[],[0, 0],[],[2, 1, 0, 1],[1, 0, 1, 0, 0],[2],[1, 0, 2],[0, 0, 1, 0],[],[1, 0, 1, 0, 0],[1, 1, 2],[0, 0],[1, 1, 2],[1, 1, 2],[1, 1, 2],[2, 1],[1, 1, 2],[0, 0],[2, 1],[0, 0],[0, 0],[],[],[],[1, 1, 2],[],[2, 1, 2],[1, 0, 3, 1],[1, 0, 1, 3],[1, 1, 2],[3, 0],[1, 0],[],[],[],[1, 0],[],[0, 0],[1, 0],[1, 0, 1, 3],[1, 0, 1, 3],[3, 0],[1, 0],[1, 1, 2],[0],[],[],[],[1, 0],[2, 0],[0, 1, 2],[1],[1, 1, 2],[2, 1],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[0, 0],[1, 0, 1, 0, 0],[0, 0],[0, 0],[2, 0, 1, 0],[2, 0, 1, 0],[2, 0, 1, 0],[1, 0, 1, 0, 0],[2, 0, 1, 0],[0, 1],[2, 0],[2],[2],[1, 0],[2, 1, 2],[1, 0, 1, 0, 0],[1, 0],[1, 0],[1, 0],[1, 0],[2, 1, 2],[1, 0, 1, 0, 0],[2, 1, 2],[0, 0],[1, 0, 1, 0, 0],[2, 1, 2],[1, 0, 1, 0, 0],[1, 0],[1, 0],[1, 0],[1, 0],[2, 1, 2],[1, 0, 1, 0, 0],[2, 1, 2],[0, 0],[1, 0, 1, 0, 0],[2, 1, 0, 1],[2, 1, 0, 1],[1, 0],[2, 1, 0, 1],[2, 1, 0, 1],[1, 0, 1, 0, 0],[2, 1, 0, 1],[1, 0, 1, 0, 0],[0, 0],[2, 1, 0, 1],[1, 0],[1, 1, 2],[1, 0],[1, 1, 2],[1, 1, 2],[1, 1, 2],[2, 1, 2],[1, 1, 2],[0, 0],[2, 1, 2],[1, 0],[1, 0],[2],[0, 0],[2],[2, 1, 2],[2, 1, 2],[2],[2],[3],[2, 1, 2],[3],[3],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[0, 0],[1, 0, 1, 0, 0],[0, 0],[2, 1, 2],[0, 0],[2, 1, 2],[2, 1, 2],[2, 1, 2],[2, 1, 2],[2, 1, 2],[0, 0],[2, 1, 2],[0, 0],[0, 0],[2, 1, 2],[0, 0],[2, 1, 2],[2, 1, 2],[2, 1, 2],[2, 1, 2],[2, 1, 2],[0, 0],[2, 1, 2],[0, 0],[0, 0],[1, 2, 0, 1],[1, 1, 0, 0],[1, 1, 2],[0, 0],[1],[2, 1, 2],[0, 1],[1, 0, 2],[0, 0, 1, 0],[0, 0],[0, 0],[1, 2, 0, 1],[],[0, 0],[1, 2, 0, 1],[1, 0, 0],[1, 0, 1, 0, 0],[2, 1, 0, 1],[2, 1, 2],[1, 2, 0, 1],[1, 2, 0, 1],[1, 0],[],[],[0, 0],[],[2, 1, 0, 1],[1, 0, 1, 0, 0],[2, 1, 0, 1],[1, 0, 1, 0, 0],[0, 0],[],[0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[0, 0],[1, 0, 1, 0, 0],[0, 0],[2, 1, 0, 1],[2, 1, 0, 1],[1, 0],[2, 1, 0, 1],[2, 1, 0, 1],[1, 0, 1, 0, 0],[2, 1, 0, 1],[1, 0, 1, 0, 0],[0, 0],[2, 1, 0, 1],[1, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[1, 0, 1, 0, 0],[0, 0],[1, 0, 1, 0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0],[0, 0]]
def action (k : Nat) := walk ((paths[k]?).getD [])
theorem actionValid (k : Nat) : Valid (action k) := walkValid _
noncomputable def perm (k : Nat) : V ≃ V :=
  Equiv.ofBijective (action k) ⟨(actionValid k).inj,Finite.injective_iff_surjective.mp (actionValid k).inj⟩
def zoneData : Array Nat := #[0x1fff,0x37d3,0x6783,0xb742,0xe702,0x11e9d,0x13691,0x16681,0x1b600,0x2b502,0x2e502,0x39c08,0x46203,0x5ca04,0x69802,0x79800,0xa6403,0xbb400,0xcb042,0x1e6003,0x2eb002,0x2fb000,0x41061d,0x412611,0x416601,0x456201,0x4b6401,0x5f6001,0xbee002,0xffe000]

def switches : Array Nat := #[0x1,0x1,0x1,0x5,0x1,0x1,0x1,0x1,0x1,0x5,0x1,0x1,0x2,0x3,0x6,0x2,0x2,0x3,0x3,0x3,0x6,0x2,0x2,0x2,0x4,0x7,0x4,0xc,0x4,0x9,0x9,0x7,0x4,0x3,0x4,0x3,0x8,0x9,0x9,0x9,0xe,0x9,0xb,0x4,0x4,0x4,0x4,0x1a,0xa,0x13,0x13,0x14,0xa,0xd,0x10,0x6,0x6,0x6,0x5,0x6,0x6,0x6,0x6,0x6,0x16,0x6,0x6,0x7,0x8,0x6,0x7,0x7,0xb,0x8,0xb,0x17,0x7,0x7,0x7,0x1a,0x7,0x1a,0x19,0xd,0x11,0x11,0x18,0xd,0x8,0x1a,0x8,0x8,0x11,0x11,0x11,0x1d,0x11,0x1a,0x1a,0x9,0xa,0x9,0x11,0x9,0x14,0xa,0x14,0x12,0x11,0x13,0xa,0xa,0xa,0x1b,0xa,0x1c,0x13,0x14,0x14,0x11,0x13,0x11,0x11,0xb,0xb,0xb,0xf,0xd,0x11,0x11,0x1a,0xd,0xc,0xc,0x13,0x19,0x13,0xc,0x13,0x13,0x13,0x19,0x13,0x1b,0xd,0xd,0xd,0x15,0xd,0x1b,0x11,0x1a,0x1a,0x11,0x14,0x14,0xe,0xf,0xe,0xe,0x14,0x14,0x14,0x1d,0x14,0x15,0x15,0xf,0xf,0xf,0xf,0x15,0x15,0x15,0x1d,0x15,0x10,0x10,0x13,0x1a,0x10,0x13,0x10,0x13,0x1c,0x1a,0x13,0x11,0x1b,0x11,0x11,0x11,0x15,0x11,0x1d,0x15,0x1b,0x1b,0x12,0x1c,0x12,0x15,0x14,0x12,0x12,0x14,0x14,0x15,0x14,0x13,0x13,0x1c,0x1b,0x13,0x13,0x13,0x13,0x1c,0x1b,0x1c,0x14,0x1c,0x14,0x15,0x14,0x14,0x14,0x1c,0x14,0x1d,0x1c,0x15,0x1d,0x15,0x15,0x15,0x15,0x15,0x1d,0x15,0x1d,0x1d,0x17,0x17,0x17,0x16,0x17,0x17,0x17,0x17,0x17,0x16,0x17,0x17,0x18,0x1a,0x17,0x18,0x18,0x1a,0x1a,0x1a,0x17,0x18,0x18,0x18,0x1a,0x18,0x1a,0x19,0x1a,0x1b,0x1b,0x18,0x1a,0x19,0x19,0x1b,0x19,0x1b,0x19,0x1b,0x1b,0x1b,0x19,0x1b,0x1a,0x1a,0x1b,0x1a,0x1a,0x1b,0x1a,0x1b,0x1d,0x1a,0x1b,0x1b,0x1b,0x1d,0x1b,0x1b,0x1b,0x1b,0x1b,0x1d,0x1b,0x1d,0x1c,0x1c,0x1c,0x1d,0x1c,0x1c,0x1c,0x1c,0x1c,0x1d,0x1c,0x1d,0x1d,0x1d,0x1d,0x1d,0x1d,0x1d,0x1d,0x1d,0x1d,0x1d]

def members (m : Nat) : Finset V := Finset.univ.filter fun x=>m.testBit x.val
def zone (r : R) : Finset V := members ((zoneData[r.val]?).getD 0)
def line (x : L) : V := ⟨13+x.val,by omega⟩
def label (r : R) (x : L) := r.val*11+x.val
def nextR (r : R) (x : L) : R := Fin.ofNat 30 ((switches[label r x]?).getD 0)
def stored (r : R) (v : V) : Bool := ((zoneData[r.val]?).getD 0).testBit v.val
theorem memZone (r : R) (v : V) : v ∈ zone r ↔ stored r v = true := by simp [zone,members,stored]

def transOK (r : R) (x : L) (v : V) : Bool :=
  !(v == line x || (stored r v && !(decide (left v) && decide (G v (line x))))) ||
    stored (nextR r x) (action (label r x) v)
theorem tr0 : ∀ x : L,∀ v : V,transOK 0 x v=true := by decide +kernel
theorem tr1 : ∀ x : L,∀ v : V,transOK 1 x v=true := by decide +kernel
theorem tr2 : ∀ x : L,∀ v : V,transOK 2 x v=true := by decide +kernel
theorem tr3 : ∀ x : L,∀ v : V,transOK 3 x v=true := by decide +kernel
theorem tr4 : ∀ x : L,∀ v : V,transOK 4 x v=true := by decide +kernel
theorem tr5 : ∀ x : L,∀ v : V,transOK 5 x v=true := by decide +kernel
theorem tr6 : ∀ x : L,∀ v : V,transOK 6 x v=true := by decide +kernel
theorem tr7 : ∀ x : L,∀ v : V,transOK 7 x v=true := by decide +kernel
theorem tr8 : ∀ x : L,∀ v : V,transOK 8 x v=true := by decide +kernel
theorem tr9 : ∀ x : L,∀ v : V,transOK 9 x v=true := by decide +kernel
theorem tr10 : ∀ x : L,∀ v : V,transOK 10 x v=true := by decide +kernel
theorem tr11 : ∀ x : L,∀ v : V,transOK 11 x v=true := by decide +kernel
theorem tr12 : ∀ x : L,∀ v : V,transOK 12 x v=true := by decide +kernel
theorem tr13 : ∀ x : L,∀ v : V,transOK 13 x v=true := by decide +kernel
theorem tr14 : ∀ x : L,∀ v : V,transOK 14 x v=true := by decide +kernel
theorem tr15 : ∀ x : L,∀ v : V,transOK 15 x v=true := by decide +kernel
theorem tr16 : ∀ x : L,∀ v : V,transOK 16 x v=true := by decide +kernel
theorem tr17 : ∀ x : L,∀ v : V,transOK 17 x v=true := by decide +kernel
theorem tr18 : ∀ x : L,∀ v : V,transOK 18 x v=true := by decide +kernel
theorem tr19 : ∀ x : L,∀ v : V,transOK 19 x v=true := by decide +kernel
theorem tr20 : ∀ x : L,∀ v : V,transOK 20 x v=true := by decide +kernel
theorem tr21 : ∀ x : L,∀ v : V,transOK 21 x v=true := by decide +kernel
theorem tr22 : ∀ x : L,∀ v : V,transOK 22 x v=true := by decide +kernel
theorem tr23 : ∀ x : L,∀ v : V,transOK 23 x v=true := by decide +kernel
theorem tr24 : ∀ x : L,∀ v : V,transOK 24 x v=true := by decide +kernel
theorem tr25 : ∀ x : L,∀ v : V,transOK 25 x v=true := by decide +kernel
theorem tr26 : ∀ x : L,∀ v : V,transOK 26 x v=true := by decide +kernel
theorem tr27 : ∀ x : L,∀ v : V,transOK 27 x v=true := by decide +kernel
theorem tr28 : ∀ x : L,∀ v : V,transOK 28 x v=true := by decide +kernel
theorem tr29 : ∀ x : L,∀ v : V,transOK 29 x v=true := by decide +kernel
theorem transitions (r : R) (x : L) (v : V) :
    v = line x ∨ (v ∈ zone r ∧ ¬ (left v ∧ G v (line x))) →
    action (label r x) v ∈ zone (nextR r x) := by
  intro h
  have ok : transOK r x v = true := by
    fin_cases r <;> first
      | exact tr0 x v
      | exact tr1 x v
      | exact tr2 x v
      | exact tr3 x v
      | exact tr4 x v
      | exact tr5 x v
      | exact tr6 x v
      | exact tr7 x v
      | exact tr8 x v
      | exact tr9 x v
      | exact tr10 x v
      | exact tr11 x v
      | exact tr12 x v
      | exact tr13 x v
      | exact tr14 x v
      | exact tr15 x v
      | exact tr16 x v
      | exact tr17 x v
      | exact tr18 x v
      | exact tr19 x v
      | exact tr20 x v
      | exact tr21 x v
      | exact tr22 x v
      | exact tr23 x v
      | exact tr24 x v
      | exact tr25 x v
      | exact tr26 x v
      | exact tr27 x v
      | exact tr28 x v
      | exact tr29 x v
  apply (memZone _ _).mpr
  have premise : (v == line x || (stored r v && !(decide (left v) && decide (G v (line x))))) = true := by
    rcases h with h | ⟨h,h2⟩
    · simp [h]
    · by_cases hl : left v
      · have hg : ¬G v (line x) := fun g => h2 ⟨hl,g⟩
        simp [(memZone r v).mp h,hl,hg]
      · simp [(memZone r v).mp h,hl]
  simpa only [transOK,premise,Bool.not_true,Bool.false_or] using ok

theorem starts : ∀ v : V, left v → stored 0 v = true := by decide +kernel
def Envelope (I : Finset V) := ∃ r : R, ∃ e : V ≃ V, Valid e ∧ ∀ v∈I,e v∈zone r
theorem build (P Q : Finset V) (pts : ∀v∈P,left v) (ls : ∀v∈Q,¬left v)
    (none : ∀a∈P,∀b∈Q,¬G a b) : Envelope (P ∪ Q) := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    refine ⟨0,Equiv.refl V,validId,?_⟩
    intro v hv
    exact (memZone _ _).mpr (starts v (pts v (by simpa using hv)))
  | @insert w Q hw ih =>
    obtain ⟨r,e,good,env⟩ := ih (fun v hv => ls v (Finset.mem_insert_of_mem hv))
      (fun a ha b hb => none a ha b (Finset.mem_insert_of_mem hb))
    have right : ¬left (e w) := fun hl => ls w (Finset.mem_insert_self _ _) ((good.side _).mp hl)
    have low : 13≤(e w).val := by simpa [left] using right
    let l : L := ⟨(e w).val-13,by have := (e w).isLt; omega⟩
    have el : e w = line l := Fin.ext (by dsimp [line,l]; omega)
    let k := label r l
    refine ⟨nextR r l,e.trans (perm k), @validComp (fun x => e x) (action k) good (actionValid k),?_⟩
    intro v hv
    change action (label r l) (e v) ∈ zone (nextR r l)
    apply transitions
    rcases Finset.mem_union.mp hv with pv | qv
    · right
      refine ⟨env v (Finset.mem_union_left _ pv),?_⟩
      rintro ⟨_,a⟩
      exact none v pv w (Finset.mem_insert_self _ _) ((good.adj v w).mp (by simpa only [el] using a))
    · rcases Finset.mem_insert.mp qv with h | q
      · subst v
        exact Or.inl el
      · exact Or.inr ⟨env v (Finset.mem_union_right _ q),fun hh =>
          ls v (Finset.mem_insert_of_mem q) ((good.side v).mp hh.1)⟩

theorem envelope {I : Finset V} (ind : ∀i∈I,∀j∈I,¬G i j) : Envelope I := by
  classical
  let P := I.filter left
  let Q := I.filter fun v => ¬left v
  have union : P∪Q=I := by ext i; simp [P,Q]; tauto
  rw [←union]
  exact build P Q (fun _ h => (Finset.mem_filter.mp h).2)
    (fun _ h => (Finset.mem_filter.mp h).2)
    (fun _ h _ h' => ind _ (Finset.mem_filter.mp h).1 _ (Finset.mem_filter.mp h').1)

end Geometry9792
namespace Budget9792
open Geometry9792 PEqualNP.Outside.L_meta_971_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def nbr (v : V) := Finset.univ.filter fun i => G v i

def Data (Z T U H : Finset V) (A : V → Finset V) : Prop :=
  H ⊆ T ∧ (∀i∈Z,i∉U → (∃a∈T,G i a) ∧ ∀ f∈H,∃a∈A f,G i a) ∧
  ∀ f∈H, (∀ a∈A f,∀ b∈A f,¬G a b) ∧ T.erase f ⊆ A f ∧ ∃ a∈A f,G f a
def every (S : Finset V) (f : V → Bool) : Bool :=
  (List.finRange 24).all fun i => if i∈S then f i else true
def someIn (S : Finset V) (f : V → Bool) : Bool :=
  (List.finRange 24).any fun i => decide (i∈S) && f i
theorem every_true (S : Finset V) (f : V → Bool) :
    every S f=true ↔ ∀i∈S,f i=true := by
  simp [every,List.all_eq_true]
  constructor
  · intro h i hi
    exact (h i).resolve_left (fun h => h hi)
  · intro h i
    by_cases hi : i∈S
    · exact Or.inr (h i hi)
    · exact Or.inl hi
theorem someIn_true (S : Finset V) (f : V → Bool) :
    someIn S f=true ↔ ∃i∈S,f i=true := by
  simp [someIn,List.any_eq_true]

def verifies (Z T U H : Finset V) (A : V → Finset V) : Bool :=
  every H (fun f => decide (f∈T)) &&
  (every Z (fun i => if i∈U then true else
    someIn T (fun a => decide (G i a)) &&
    every H (fun f => someIn (A f) (fun a => decide (G i a)))) &&
   every H (fun f => every (A f) (fun a => every (A f) (fun b => !(decide (G a b)))) &&
     (every (T.erase f) (fun a => decide (a∈A f)) && someIn (A f) (fun a => decide (G f a)))))

theorem verifies_sound {Z T U H : Finset V} {A : V → Finset V} (h : verifies Z T U H A = true) :
    Data Z T U H A := by
  simp only [verifies,Bool.and_eq_true,every_true,someIn_true] at h
  obtain ⟨sub,cover,expose⟩ := h
  refine ⟨fun i hi => of_decide_eq_true (sub i hi),?_,?_⟩
  · intro i hi hu
    have h0 := cover i hi
    simp only [hu,if_false,Bool.and_eq_true,every_true,someIn_true,decide_eq_true_eq] at h0
    exact h0
  · intro f hf
    have h0 := expose f hf
    simp at h0
    refine ⟨h0.1,?_,h0.2.2⟩
    intro j hj
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    exact h0.2.1 j ne mem

inductive Good (k : ℕ) : Finset V → Prop where
 | done (Z T U H : Finset V) (A : V → Finset V) (data : Data Z T U H A)
     (price : U.card+2*T.card ≤ k+H.card) : Good k Z
 | pivot (Z T U H : Finset V) (A : V → Finset V) (z : V) (data : Data Z T U H A)
     (price : U.card+2*T.card+1 ≤ k+H.card+(nbr z ∩ T).card)
     (child : Good k (Z.erase z)) : Good k Z

theorem merges_mono {D : Dag} {T P : Finset V} (h : P ⊆ T) :
    merges 24 D (carrierT 24 D P) ⊆ merges 24 D (carrierT 24 D T) := by
  have lift {w : ℕ} (hw : w∈carrierT 24 D P) : w∈carrierT 24 D T := by
    obtain ⟨v,hv⟩ := k4_mem_carrier.mp hw
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hv
    exact k4_mem_carrier.mpr ⟨v,Finset.mem_inter.mpr ⟨a,h b⟩⟩
  intro j hj
  obtain ⟨hr,out,a,b⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hr,lift out,lift a,lift b⟩

theorem charge {D : Dag} (hG : sem_Gr G) (live : StrictLive 24 D) (sem : sem_Comp 24 G D)
    {Z T U H : Finset V} {A : V → Finset V} (inc : ineligSet 24 D ⊆ Z) (dat : Data Z T U H A) :
    47+Bzero 24 D+H.card+(merges 24 D (carrierT 24 D T)).card ≤ D.length+U.card+2*T.card := by
  classical
  let I := ineligSet 24 D
  let E := eligSet 24 D
  have total : I.card+E.card=24 := by
    simpa [I,ineligSet,E] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E)
  obtain ⟨pos,hp⟩ := k4_assigned hG live sem
  obtain ⟨b,hb⟩ := sem_exists_pureBranch hG live.1 sem
  have bal := k4_budget hG live sem b hb T
  change _+_+E.card≤_ at bal
  have ex := partial_exits hG live.1 sem hp T (I \ U) H A dat.1 (by
    intro i hi
    obtain ⟨hi,hu⟩ := Finset.mem_sdiff.mp hi
    exact ⟨hi,dat.2.1 i (inc hi) hu⟩) dat.2.2
  have ij : I ⊆ (I \ U) ∪ U := by
    intro i hi
    by_cases hu : i∈U
    · exact Finset.mem_union_right _ hu
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hu⟩)
  have si := (Finset.card_le_card ij).trans (Finset.card_union_le _ _)
  have raw := surplus_identity live
  have plus := totalSurplus_split 24 D
  omega

theorem panelBound {k : ℕ} {Z : Finset V} {D : Dag} (hG : sem_Gr G) (live : StrictLive 24 D)
    (sem : sem_Comp 24 G D) (inc : ineligSet 24 D ⊆ Z) (valid : Good k Z) : 47+Bzero 24 D≤D.length+k := by
  classical
  induction valid with
  | done Z T U H A dat price =>
    have c := charge hG live sem inc dat
    omega
  | pivot Z T U H A z dat price child ih =>
    by_cases hz : z∈ineligSet 24 D
    · have c := charge hG live sem inc dat
      obtain ⟨pos,hp⟩ := k4_assigned hG live sem
      have prop : nbr z ∩ T ⊆ supp 24 D (src D (pos z)) := by
        intro a ha
        exact (hp.1 z hz).2.2.1 a (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
      have m := Merge9800.support_price live.1 (nbr z ∩ T) (src D (pos z)) prop
      have incl := Finset.card_le_card (merges_mono (D:=D) (Finset.inter_subset_right : nbr z ∩ T ⊆ T))
      omega
    · exact ih (fun i hi => Finset.mem_erase.mpr ⟨fun e => hz (e ▸ hi),inc hi⟩)
def zdata : Array Nat := #[0xa702,0x14681,0x1b600,0x2c502,0x39408,0x46203,0x58a04,0x69802,0x79800,0xc9042,0x454201,0xe702,0x16681,0x2b502,0x2e502,0x39c08,0x5ca04,0xa6403,0xbb400,0xcb042,0x1e4003,0x1e6002,0x2e3002,0x410615,0x412611,0x416601,0x456201,0x496401,0x5a6001,0xbc6000,0x168f,0x3783,0x6783,0xb742,0x11e15,0x13691,0x1e6003,0x2eb002,0x2fb000,0x41061d,0x4b6401,0x5e6001,0x9e6002,0xbe6000,0x169f,0x37c3,0x11e95,0x5f6001,0xbe6002,0xbee000,0x1e9f,0x37d3,0x11e9d,0xbee002,0xfee000,0x1f9f,0xffe000,0x1fdf,0x1fff]
def tdata : Array Nat := #[0x20,0x40,0x100000,0x10,0x20,0x8,0x20,0x400000,0x80,0x10,0x8,0x18,0x28,0x800004,0xc,0x600000,0x18,0x200008,0x20,0x28,0x208,0x208,0x800,0x28000,0x200020,0x200008,0x28,0x800,0x800,0x100,0x60000,0x140000,0x40008,0x10020,0x180000,0x8020,0x2c,0x81,0x60,0x46000,0x44,0x88,0x104,0x44,0xc000,0x30000,0x28000,0x60,0x840,0xa0,0x482000,0x8c000,0x46000,0xa1,0x1880,0x8c0000,0x160,0x234000,0x11a000]
def udata : Array Nat := #[0x702,0x681,0x1a000,0x20502,0x21408,0x203,0x40a04,0x68000,0x11800,0x41042,0x410201,0x702,0x681,0x8402,0x8502,0x38008,0x10a04,0xa0002,0xa1400,0x81042,0x3,0x2,0x61002,0x410400,0x400210,0x410200,0x400201,0x14401,0x124001,0x306000,0x1003,0x2003,0x203,0x1600,0x10005,0x1600,0x80003,0x83002,0xc1000,0x410201,0x480401,0x180001,0x104002,0x1c0000,0x606,0x3401,0x11c00,0x4c0001,0x940002,0xa84000,0x401,0x2402,0x10201,0x84002,0x0,0x2,0x400000,0x0,0x0]
def hdata : Array Nat := #[0x20,0x40,0x100000,0x10,0x20,0x0,0x20,0x400000,0x80,0x10,0x8,0x18,0x28,0x800004,0xc,0x600000,0x18,0x200008,0x20,0x28,0x8,0x0,0x800,0x28000,0x200020,0x200008,0x20,0x800,0x800,0x100,0x60000,0x140000,0x40008,0x10020,0x180000,0x8020,0x24,0x81,0x60,0x46000,0x44,0x80,0x100,0x40,0xc000,0x30000,0x28000,0x60,0x840,0xa0,0x82000,0x8c000,0x46000,0xa0,0x0,0x0,0x0,0x10000,0x0]
def adata : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x11e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x21d3b,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x64823,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x814ef,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x16681,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x40077d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4fa7,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x41a77,0x814ef,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x41a77,0x0,0x9f4e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x800efa,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x14e85,0x0,0x0,0x800efa,0x41a77,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x440275,0x2043a6,0x0,0x0,0x0,0x0,0x37d3,0x814ef,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x241236,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10894e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1009df,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4fa7,0x0,0x11e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x40077d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x224122,0x0,0x8b442,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x20930e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x840a72,0x0,0x0,0x0,0x0,0x0,0x241236,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10894e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x9f4e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2013be,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2013be,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xc3043,0x122113,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11880c,0x0,0x64823,0x0,0x0,0x0,0x0,0x0,0x0,0x41a77,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11880c,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x444225,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x106183,0xc4027,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x9f4e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x224122,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x800efa,0x0,0x0,0x9f4e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x800efa,0x0,0x0,0x0,0x0,0x0,0x0,0x40077d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1009df,0x4fa7,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x64823,0x4b242,0x0,0x0,0x0,0x106183,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x800efa,0x0,0x0,0x0,0x2013be,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x9f4e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10a142,0x224122,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x460031,0x9940c,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x224122,0x0,0x8b442,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x9f4e,0x2013be,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11e9d,0x0,0x0,0x0,0x0,0x40077d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11e9d,0x0,0x40077d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4a4421,0x0,0x0,0x0,0x0,0x0,0x426501,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x38800e,0x2c4026,0x0,0x0,0x0,0x14c806,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xe4023,0x1c2043,0x0,0x0,0x0,0x126103,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11e9d,0x0,0x40077d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xee4020,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
def zset (i : Nat) := members ((zdata[i]?).getD 0)
def tset (i : Nat) := members ((tdata[i]?).getD 0)
def uset (i : Nat) := members ((udata[i]?).getD 0)
def hset (i : Nat) := members ((hdata[i]?).getD 0)
def aset (i : Nat) (f : V) := members ((adata[i*24+f.val]?).getD 0)
theorem nd0 : Data (zset 0) (tset 0) (uset 0) (hset 0) (aset 0) := verifies_sound (by decide +kernel)
theorem ng0 : Good 5 (zset 0) := .done _ _ _ _ _ nd0 (by decide +kernel)
theorem nd1 : Data (zset 1) (tset 1) (uset 1) (hset 1) (aset 1) := verifies_sound (by decide +kernel)
theorem ng1 : Good 5 (zset 1) := .done _ _ _ _ _ nd1 (by decide +kernel)
theorem nd2 : Data (zset 2) (tset 2) (uset 2) (hset 2) (aset 2) := verifies_sound (by decide +kernel)
theorem ng2 : Good 5 (zset 2) := .done _ _ _ _ _ nd2 (by decide +kernel)
theorem nd3 : Data (zset 3) (tset 3) (uset 3) (hset 3) (aset 3) := verifies_sound (by decide +kernel)
theorem ng3 : Good 5 (zset 3) := .done _ _ _ _ _ nd3 (by decide +kernel)
theorem nd4 : Data (zset 4) (tset 4) (uset 4) (hset 4) (aset 4) := verifies_sound (by decide +kernel)
theorem ng4 : Good 5 (zset 4) := .done _ _ _ _ _ nd4 (by decide +kernel)
theorem nd5 : Data (zset 5) (tset 5) (uset 5) (hset 5) (aset 5) := verifies_sound (by decide +kernel)
theorem ng5 : Good 5 (zset 5) := .done _ _ _ _ _ nd5 (by decide +kernel)
theorem nd6 : Data (zset 6) (tset 6) (uset 6) (hset 6) (aset 6) := verifies_sound (by decide +kernel)
theorem ng6 : Good 5 (zset 6) := .done _ _ _ _ _ nd6 (by decide +kernel)
theorem nd7 : Data (zset 7) (tset 7) (uset 7) (hset 7) (aset 7) := verifies_sound (by decide +kernel)
theorem ng7 : Good 5 (zset 7) := .done _ _ _ _ _ nd7 (by decide +kernel)
theorem nd8 : Data (zset 8) (tset 8) (uset 8) (hset 8) (aset 8) := verifies_sound (by decide +kernel)
theorem ng8 : Good 5 (zset 8) := .done _ _ _ _ _ nd8 (by decide +kernel)
theorem nd9 : Data (zset 9) (tset 9) (uset 9) (hset 9) (aset 9) := verifies_sound (by decide +kernel)
theorem ng9 : Good 5 (zset 9) := .done _ _ _ _ _ nd9 (by decide +kernel)
theorem nd10 : Data (zset 10) (tset 10) (uset 10) (hset 10) (aset 10) := verifies_sound (by decide +kernel)
theorem ng10 : Good 5 (zset 10) := .done _ _ _ _ _ nd10 (by decide +kernel)
theorem nd11 : Data (zset 11) (tset 11) (uset 11) (hset 11) (aset 11) := verifies_sound (by decide +kernel)
theorem ng11 : Good 5 (zset 11) := by
  have eq : (zset 11).erase 14=zset 0 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 nd11 (by decide +kernel) (eq.symm ▸ ng0)
theorem nd12 : Data (zset 12) (tset 12) (uset 12) (hset 12) (aset 12) := verifies_sound (by decide +kernel)
theorem ng12 : Good 5 (zset 12) := by
  have eq : (zset 12).erase 13=zset 1 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd12 (by decide +kernel) (eq.symm ▸ ng1)
theorem nd13 : Data (zset 13) (tset 13) (uset 13) (hset 13) (aset 13) := verifies_sound (by decide +kernel)
theorem ng13 : Good 5 (zset 13) := .done _ _ _ _ _ nd13 (by decide +kernel)
theorem nd14 : Data (zset 14) (tset 14) (uset 14) (hset 14) (aset 14) := verifies_sound (by decide +kernel)
theorem ng14 : Good 5 (zset 14) := by
  have eq : (zset 14).erase 13=zset 3 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd14 (by decide +kernel) (eq.symm ▸ ng3)
theorem nd15 : Data (zset 15) (tset 15) (uset 15) (hset 15) (aset 15) := verifies_sound (by decide +kernel)
theorem ng15 : Good 5 (zset 15) := by
  have eq : (zset 15).erase 11=zset 4 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 nd15 (by decide +kernel) (eq.symm ▸ ng4)
theorem nd16 : Data (zset 16) (tset 16) (uset 16) (hset 16) (aset 16) := verifies_sound (by decide +kernel)
theorem ng16 : Good 5 (zset 16) := by
  have eq : (zset 16).erase 14=zset 6 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 nd16 (by decide +kernel) (eq.symm ▸ ng6)
theorem nd17 : Data (zset 17) (tset 17) (uset 17) (hset 17) (aset 17) := verifies_sound (by decide +kernel)
theorem ng17 : Good 5 (zset 17) := .done _ _ _ _ _ nd17 (by decide +kernel)
theorem nd18 : Data (zset 18) (tset 18) (uset 18) (hset 18) (aset 18) := verifies_sound (by decide +kernel)
theorem ng18 : Good 5 (zset 18) := .done _ _ _ _ _ nd18 (by decide +kernel)
theorem nd19 : Data (zset 19) (tset 19) (uset 19) (hset 19) (aset 19) := verifies_sound (by decide +kernel)
theorem ng19 : Good 5 (zset 19) := by
  have eq : (zset 19).erase 13=zset 9 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd19 (by decide +kernel) (eq.symm ▸ ng9)
theorem nd20 : Data (zset 20) (tset 20) (uset 20) (hset 20) (aset 20) := verifies_sound (by decide +kernel)
theorem ng20 : Good 5 (zset 20) := .done _ _ _ _ _ nd20 (by decide +kernel)
theorem nd21 : Data (zset 21) (tset 21) (uset 21) (hset 21) (aset 21) := verifies_sound (by decide +kernel)
theorem ng21 : Good 5 (zset 21) := .done _ _ _ _ _ nd21 (by decide +kernel)
theorem nd22 : Data (zset 22) (tset 22) (uset 22) (hset 22) (aset 22) := verifies_sound (by decide +kernel)
theorem ng22 : Good 5 (zset 22) := .done _ _ _ _ _ nd22 (by decide +kernel)
theorem nd23 : Data (zset 23) (tset 23) (uset 23) (hset 23) (aset 23) := verifies_sound (by decide +kernel)
theorem ng23 : Good 5 (zset 23) := .done _ _ _ _ _ nd23 (by decide +kernel)
theorem nd24 : Data (zset 24) (tset 24) (uset 24) (hset 24) (aset 24) := verifies_sound (by decide +kernel)
theorem ng24 : Good 5 (zset 24) := .done _ _ _ _ _ nd24 (by decide +kernel)
theorem nd25 : Data (zset 25) (tset 25) (uset 25) (hset 25) (aset 25) := verifies_sound (by decide +kernel)
theorem ng25 : Good 5 (zset 25) := .done _ _ _ _ _ nd25 (by decide +kernel)
theorem nd26 : Data (zset 26) (tset 26) (uset 26) (hset 26) (aset 26) := verifies_sound (by decide +kernel)
theorem ng26 : Good 5 (zset 26) := by
  have eq : (zset 26).erase 13=zset 10 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd26 (by decide +kernel) (eq.symm ▸ ng10)
theorem nd27 : Data (zset 27) (tset 27) (uset 27) (hset 27) (aset 27) := verifies_sound (by decide +kernel)
theorem ng27 : Good 5 (zset 27) := .done _ _ _ _ _ nd27 (by decide +kernel)
theorem nd28 : Data (zset 28) (tset 28) (uset 28) (hset 28) (aset 28) := verifies_sound (by decide +kernel)
theorem ng28 : Good 5 (zset 28) := .done _ _ _ _ _ nd28 (by decide +kernel)
theorem nd29 : Data (zset 29) (tset 29) (uset 29) (hset 29) (aset 29) := verifies_sound (by decide +kernel)
theorem ng29 : Good 5 (zset 29) := .done _ _ _ _ _ nd29 (by decide +kernel)
theorem nd30 : Data (zset 30) (tset 30) (uset 30) (hset 30) (aset 30) := verifies_sound (by decide +kernel)
theorem ng30 : Good 5 (zset 30) := .done _ _ _ _ _ nd30 (by decide +kernel)
theorem nd31 : Data (zset 31) (tset 31) (uset 31) (hset 31) (aset 31) := verifies_sound (by decide +kernel)
theorem ng31 : Good 5 (zset 31) := .done _ _ _ _ _ nd31 (by decide +kernel)
theorem nd32 : Data (zset 32) (tset 32) (uset 32) (hset 32) (aset 32) := verifies_sound (by decide +kernel)
theorem ng32 : Good 5 (zset 32) := .done _ _ _ _ _ nd32 (by decide +kernel)
theorem nd33 : Data (zset 33) (tset 33) (uset 33) (hset 33) (aset 33) := verifies_sound (by decide +kernel)
theorem ng33 : Good 5 (zset 33) := .done _ _ _ _ _ nd33 (by decide +kernel)
theorem nd34 : Data (zset 34) (tset 34) (uset 34) (hset 34) (aset 34) := verifies_sound (by decide +kernel)
theorem ng34 : Good 5 (zset 34) := .done _ _ _ _ _ nd34 (by decide +kernel)
theorem nd35 : Data (zset 35) (tset 35) (uset 35) (hset 35) (aset 35) := verifies_sound (by decide +kernel)
theorem ng35 : Good 5 (zset 35) := .done _ _ _ _ _ nd35 (by decide +kernel)
theorem nd36 : Data (zset 36) (tset 36) (uset 36) (hset 36) (aset 36) := verifies_sound (by decide +kernel)
theorem ng36 : Good 5 (zset 36) := by
  have eq : (zset 36).erase 13=zset 20 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd36 (by decide +kernel) (eq.symm ▸ ng20)
theorem nd37 : Data (zset 37) (tset 37) (uset 37) (hset 37) (aset 37) := verifies_sound (by decide +kernel)
theorem ng37 : Good 5 (zset 37) := by
  have eq : (zset 37).erase 15=zset 22 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 nd37 (by decide +kernel) (eq.symm ▸ ng22)
theorem nd38 : Data (zset 38) (tset 38) (uset 38) (hset 38) (aset 38) := verifies_sound (by decide +kernel)
theorem ng38 : Good 5 (zset 38) := .done _ _ _ _ _ nd38 (by decide +kernel)
theorem nd39 : Data (zset 39) (tset 39) (uset 39) (hset 39) (aset 39) := verifies_sound (by decide +kernel)
theorem ng39 : Good 5 (zset 39) := by
  have eq : (zset 39).erase 3=zset 23 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 nd39 (by decide +kernel) (eq.symm ▸ ng23)
theorem nd40 : Data (zset 40) (tset 40) (uset 40) (hset 40) (aset 40) := verifies_sound (by decide +kernel)
theorem ng40 : Good 5 (zset 40) := by
  have eq : (zset 40).erase 17=zset 27 := by decide +kernel
  exact .pivot _ _ _ _ _ 17 nd40 (by decide +kernel) (eq.symm ▸ ng27)
theorem nd41 : Data (zset 41) (tset 41) (uset 41) (hset 41) (aset 41) := verifies_sound (by decide +kernel)
theorem ng41 : Good 5 (zset 41) := by
  have eq : (zset 41).erase 18=zset 28 := by decide +kernel
  exact .pivot _ _ _ _ _ 18 nd41 (by decide +kernel) (eq.symm ▸ ng28)
theorem nd42 : Data (zset 42) (tset 42) (uset 42) (hset 42) (aset 42) := verifies_sound (by decide +kernel)
theorem ng42 : Good 5 (zset 42) := by
  have eq : (zset 42).erase 23=zset 21 := by decide +kernel
  exact .pivot _ _ _ _ _ 23 nd42 (by decide +kernel) (eq.symm ▸ ng21)
theorem nd43 : Data (zset 43) (tset 43) (uset 43) (hset 43) (aset 43) := verifies_sound (by decide +kernel)
theorem ng43 : Good 5 (zset 43) := by
  have eq : (zset 43).erase 17=zset 29 := by decide +kernel
  exact .pivot _ _ _ _ _ 17 nd43 (by decide +kernel) (eq.symm ▸ ng29)
theorem nd44 : Data (zset 44) (tset 44) (uset 44) (hset 44) (aset 44) := verifies_sound (by decide +kernel)
theorem ng44 : Good 5 (zset 44) := by
  have eq : (zset 44).erase 4=zset 30 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 nd44 (by decide +kernel) (eq.symm ▸ ng30)
theorem nd45 : Data (zset 45) (tset 45) (uset 45) (hset 45) (aset 45) := verifies_sound (by decide +kernel)
theorem ng45 : Good 5 (zset 45) := by
  have eq : (zset 45).erase 6=zset 31 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 nd45 (by decide +kernel) (eq.symm ▸ ng31)
theorem nd46 : Data (zset 46) (tset 46) (uset 46) (hset 46) (aset 46) := verifies_sound (by decide +kernel)
theorem ng46 : Good 5 (zset 46) := by
  have eq : (zset 46).erase 7=zset 34 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 nd46 (by decide +kernel) (eq.symm ▸ ng34)
theorem nd47 : Data (zset 47) (tset 47) (uset 47) (hset 47) (aset 47) := verifies_sound (by decide +kernel)
theorem ng47 : Good 5 (zset 47) := by
  have eq : (zset 47).erase 16=zset 41 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 nd47 (by decide +kernel) (eq.symm ▸ ng41)
theorem nd48 : Data (zset 48) (tset 48) (uset 48) (hset 48) (aset 48) := verifies_sound (by decide +kernel)
theorem ng48 : Good 5 (zset 48) := by
  have eq : (zset 48).erase 21=zset 42 := by decide +kernel
  exact .pivot _ _ _ _ _ 21 nd48 (by decide +kernel) (eq.symm ▸ ng42)
theorem nd49 : Data (zset 49) (tset 49) (uset 49) (hset 49) (aset 49) := verifies_sound (by decide +kernel)
theorem ng49 : Good 5 (zset 49) := by
  have eq : (zset 49).erase 15=zset 43 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 nd49 (by decide +kernel) (eq.symm ▸ ng43)
theorem nd50 : Data (zset 50) (tset 50) (uset 50) (hset 50) (aset 50) := verifies_sound (by decide +kernel)
theorem ng50 : Good 5 (zset 50) := by
  have eq : (zset 50).erase 11=zset 44 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 nd50 (by decide +kernel) (eq.symm ▸ ng44)
theorem nd51 : Data (zset 51) (tset 51) (uset 51) (hset 51) (aset 51) := verifies_sound (by decide +kernel)
theorem ng51 : Good 5 (zset 51) := by
  have eq : (zset 51).erase 4=zset 45 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 nd51 (by decide +kernel) (eq.symm ▸ ng45)
theorem nd52 : Data (zset 52) (tset 52) (uset 52) (hset 52) (aset 52) := verifies_sound (by decide +kernel)
theorem ng52 : Good 5 (zset 52) := by
  have eq : (zset 52).erase 3=zset 46 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 nd52 (by decide +kernel) (eq.symm ▸ ng46)
theorem nd53 : Data (zset 53) (tset 53) (uset 53) (hset 53) (aset 53) := verifies_sound (by decide +kernel)
theorem ng53 : Good 5 (zset 53) := by
  have eq : (zset 53).erase 15=zset 48 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 nd53 (by decide +kernel) (eq.symm ▸ ng48)
theorem nd54 : Data (zset 54) (tset 54) (uset 54) (hset 54) (aset 54) := verifies_sound (by decide +kernel)
theorem ng54 : Good 5 (zset 54) := by
  have eq : (zset 54).erase 22=zset 49 := by decide +kernel
  exact .pivot _ _ _ _ _ 22 nd54 (by decide +kernel) (eq.symm ▸ ng49)
theorem nd55 : Data (zset 55) (tset 55) (uset 55) (hset 55) (aset 55) := verifies_sound (by decide +kernel)
theorem ng55 : Good 5 (zset 55) := by
  have eq : (zset 55).erase 8=zset 50 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 nd55 (by decide +kernel) (eq.symm ▸ ng50)
theorem nd56 : Data (zset 56) (tset 56) (uset 56) (hset 56) (aset 56) := verifies_sound (by decide +kernel)
theorem ng56 : Good 5 (zset 56) := by
  have eq : (zset 56).erase 16=zset 54 := by decide +kernel
  exact .pivot _ _ _ _ _ 16 nd56 (by decide +kernel) (eq.symm ▸ ng54)
theorem nd57 : Data (zset 57) (tset 57) (uset 57) (hset 57) (aset 57) := verifies_sound (by decide +kernel)
theorem ng57 : Good 5 (zset 57) := by
  have eq : (zset 57).erase 6=zset 55 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 nd57 (by decide +kernel) (eq.symm ▸ ng55)
theorem nd58 : Data (zset 58) (tset 58) (uset 58) (hset 58) (aset 58) := verifies_sound (by decide +kernel)
theorem ng58 : Good 5 (zset 58) := by
  have eq : (zset 58).erase 5=zset 57 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 nd58 (by decide +kernel) (eq.symm ▸ ng57)
theorem allPanels (r : R) : Good 5 (zone r) := by
  fin_cases r
  · have e : zone 0 = zset 58 := by decide +kernel
    exact e.symm ▸ ng58
  · have e : zone 1 = zset 51 := by decide +kernel
    exact e.symm ▸ ng51
  · have e : zone 2 = zset 32 := by decide +kernel
    exact e.symm ▸ ng32
  · have e : zone 3 = zset 33 := by decide +kernel
    exact e.symm ▸ ng33
  · have e : zone 4 = zset 11 := by decide +kernel
    exact e.symm ▸ ng11
  · have e : zone 5 = zset 52 := by decide +kernel
    exact e.symm ▸ ng52
  · have e : zone 6 = zset 35 := by decide +kernel
    exact e.symm ▸ ng35
  · have e : zone 7 = zset 12 := by decide +kernel
    exact e.symm ▸ ng12
  · have e : zone 8 = zset 2 := by decide +kernel
    exact e.symm ▸ ng2
  · have e : zone 9 = zset 13 := by decide +kernel
    exact e.symm ▸ ng13
  · have e : zone 10 = zset 14 := by decide +kernel
    exact e.symm ▸ ng14
  · have e : zone 11 = zset 15 := by decide +kernel
    exact e.symm ▸ ng15
  · have e : zone 12 = zset 5 := by decide +kernel
    exact e.symm ▸ ng5
  · have e : zone 13 = zset 16 := by decide +kernel
    exact e.symm ▸ ng16
  · have e : zone 14 = zset 7 := by decide +kernel
    exact e.symm ▸ ng7
  · have e : zone 15 = zset 8 := by decide +kernel
    exact e.symm ▸ ng8
  · have e : zone 16 = zset 17 := by decide +kernel
    exact e.symm ▸ ng17
  · have e : zone 17 = zset 18 := by decide +kernel
    exact e.symm ▸ ng18
  · have e : zone 18 = zset 19 := by decide +kernel
    exact e.symm ▸ ng19
  · have e : zone 19 = zset 36 := by decide +kernel
    exact e.symm ▸ ng36
  · have e : zone 20 = zset 37 := by decide +kernel
    exact e.symm ▸ ng37
  · have e : zone 21 = zset 38 := by decide +kernel
    exact e.symm ▸ ng38
  · have e : zone 22 = zset 39 := by decide +kernel
    exact e.symm ▸ ng39
  · have e : zone 23 = zset 24 := by decide +kernel
    exact e.symm ▸ ng24
  · have e : zone 24 = zset 25 := by decide +kernel
    exact e.symm ▸ ng25
  · have e : zone 25 = zset 26 := by decide +kernel
    exact e.symm ▸ ng26
  · have e : zone 26 = zset 40 := by decide +kernel
    exact e.symm ▸ ng40
  · have e : zone 27 = zset 47 := by decide +kernel
    exact e.symm ▸ ng47
  · have e : zone 28 = zset 53 := by decide +kernel
    exact e.symm ▸ ng53
  · have e : zone 29 = zset 56 := by decide +kernel
    exact e.symm ▸ ng56
theorem core (hG : sem_Gr G) {D : Dag} (h : StrictLive 24 D) (hc : sem_Comp 24 G D)
    (ind : ∀ i∈ineligSet 24 D, ∀ j∈ineligSet 24 D, ¬G i j) : 42+Bzero 24 D≤D.length := by
  classical
  obtain ⟨r,e,valid,sub⟩ := envelope ind
  have hrel : sem_Comp 24 G (relabel e D) := by
    intro x
    rw [relabel_out e h.1 h.2.2 x, hc]
    unfold sem_Edge
    constructor
    · rintro ⟨u,v,huv,hu,hv⟩
      exact ⟨e u,e v,(valid.adj u v).mpr huv,hu,hv⟩
    · rintro ⟨u,v,huv,hu,hv⟩
      exact ⟨e.symm u,e.symm v,(valid.adj _ _).mp (by simpa using huv),
        by simpa using hu,by simpa using hv⟩
  have inc : ineligSet 24 (relabel e D) ⊆ zone r := by
    rw [relabel_ineligSet e h.1]
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact sub i hi
  have result := panelBound hG (relabel_strictLive e h) hrel inc (allPanels r)
  rw [relabel_length,relabel_Bzero e h.1] at result
  omega
def listed : List (Nat × Nat) := [(0, 15), (0, 21), (0, 23), (1, 16), (1, 22), (2, 13), (2, 17), (2, 23), (3, 13), (3, 14), (3, 18), (4, 14), (4, 15), (4, 19), (5, 13), (5, 15), (5, 16), (5, 20), (6, 14), (6, 16), (6, 17), (6, 21), (7, 15), (7, 17), (7, 18), (7, 22), (8, 16), (8, 18), (8, 19), (8, 23), (9, 17), (9, 19), (9, 20), (10, 18), (10, 20), (10, 21), (11, 13), (11, 19), (11, 21), (11, 22), (12, 14), (12, 20), (12, 22), (12, 23)]
theorem shown : ∀ u v : V, G u v ↔ ((u.val,v.val)∈listed ∨ (v.val,u.val)∈listed) := by decide +kernel
theorem regular : sem_Gr G := by
  unfold sem_Gr
  decide +kernel
end Budget9792
namespace Root9792
open PEqualNP.Outside.L_meta_971_aux Geometry9792 PEqualNP.Outside.L_meta_9792.GeneralPanel
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
abbrev adj := Geometry9792.G
namespace Ex8191d0
def z : Finset V := ({0,1,2,3,4,5,6,7,8,9,10,11,12})
def t : Finset V := ({13,14,17,18,19,20})
def u : Finset V := ({0,1})
def h : Finset V := (∅)
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 44+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 44 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex8191d0

namespace Ex4261405d0
def z : Finset V := ({0,2,3,4,9,10,16,22})
def t : Finset V := ({13,14,17,19})
def u : Finset V := ({0,10,16,22})
def h : Finset V := ({13,14,17,19})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=13 then ({0,1,5,10,14,17,19}) else if f.val=14 then ({0,1,10,12,13,17,19}) else if f.val=17 then ({0,1,7,10,13,14,19}) else if f.val=19 then ({0,1,8,10,13,14,17}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 43+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 43 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4261405d0

namespace Ex4261404d0
def z : Finset V := ({2,3,4,9,10,16,22})
def t : Finset V := ({13,14,17,19})
def u : Finset V := ({10,16,22})
def h : Finset V := ({13,14,17,19})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=13 then ({0,1,5,10,14,17,19}) else if f.val=14 then ({0,1,10,12,13,17,19}) else if f.val=17 then ({0,1,7,10,13,14,19}) else if f.val=19 then ({0,1,8,10,13,14,17}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 44+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 44 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4261404d0

namespace Ex4261396d0
def z : Finset V := ({2,4,9,10,16,22})
def t : Finset V := ({17,19})
def u : Finset V := ({10,16,22})
def h : Finset V := ({17,19})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=17 then ({0,1,6,7,10,12,13,19}) else if f.val=19 then ({0,1,5,8,10,11,14,17}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 43+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 43 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4261396d0

namespace Ex4260892d0
def z : Finset V := ({2,3,4,10,16,22})
def t : Finset V := ({13,14})
def u : Finset V := ({10,16,22})
def h : Finset V := ({13,14})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=13 then ({0,1,5,8,10,11,14,17}) else if f.val=14 then ({1,6,8,9,10,12,13,15}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 43+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 43 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4260892d0

namespace Ex4261401d0
def z : Finset V := ({0,3,4,9,10,16,22})
def t : Finset V := ({14,18,19,20})
def u : Finset V := ({0,16,22})
def h : Finset V := ({14,18,19,20})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=14 then ({0,1,2,6,18,19,20}) else if f.val=18 then ({0,1,2,7,14,19,20}) else if f.val=19 then ({0,1,2,11,14,18,20}) else if f.val=20 then ({0,1,2,5,14,18,19}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 44+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 44 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4261401d0

namespace Ex4261385d0
def z : Finset V := ({0,3,9,10,16,22})
def t : Finset V := ({18,20})
def u : Finset V := ({0,16,22})
def h : Finset V := ({18,20})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=18 then ({0,1,4,6,7,8,13,20}) else if f.val=20 then ({0,1,4,5,11,12,17,18}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 43+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 43 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4261385d0

namespace Ex4260377d0
def z : Finset V := ({0,3,4,9,16,22})
def t : Finset V := ({14,15})
def u : Finset V := ({9,16,22})
def h : Finset V := ({14,15})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=14 then ({1,6,8,9,10,12,13,15}) else if f.val=15 then ({1,2,5,7,8,9,14,21}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 43+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 43 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4260377d0

namespace Ex4261397d0
def z : Finset V := ({0,2,4,9,10,16,22})
def t : Finset V := ({15,19,20,21})
def u : Finset V := ({2,16,22})
def h : Finset V := ({15,19,20,21})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=15 then ({1,2,3,7,19,20,21}) else if f.val=19 then ({1,2,3,8,15,20,21}) else if f.val=20 then ({1,2,3,12,15,19,21}) else if f.val=21 then ({1,2,3,6,15,19,20}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 44+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 44 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4261397d0

namespace Ex4260885d0
def z : Finset V := ({0,2,4,10,16,22})
def t : Finset V := ({15,21})
def u : Finset V := ({2,16,22})
def h : Finset V := ({15,21})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=15 then ({1,2,5,7,8,9,14,21}) else if f.val=21 then ({1,2,6,9,11,12,15,18}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 43+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 43 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4260885d0

namespace Ex4261389d0
def z : Finset V := ({0,2,3,9,10,16,22})
def t : Finset V := ({13,17,18,20})
def u : Finset V := ({0,16,22})
def h : Finset V := ({13,17,18,20})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=13 then ({0,1,4,11,17,18,20}) else if f.val=17 then ({0,1,4,6,13,18,20}) else if f.val=18 then ({0,1,4,8,13,17,20}) else if f.val=20 then ({0,1,4,12,13,17,18}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 44+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 44 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4261389d0

namespace Ex4260365d0
def z : Finset V := ({0,2,3,9,16,22})
def t : Finset V := ({13,17})
def u : Finset V := ({0,16,22})
def h : Finset V := ({13,17})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=13 then ({0,1,5,8,10,11,14,17}) else if f.val=17 then ({0,1,6,7,10,12,13,19}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 43+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 43 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4260365d0

namespace Ex4260893d0
def z : Finset V := ({0,2,3,4,10,16,22})
def t : Finset V := ({14,15,18,21})
def u : Finset V := ({2,16,22})
def h : Finset V := ({14,15,18,21})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=14 then ({1,2,9,12,15,18,21}) else if f.val=15 then ({1,2,5,9,14,18,21}) else if f.val=18 then ({1,2,8,9,14,15,21}) else if f.val=21 then ({1,2,9,11,14,15,18}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 44+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 44 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4260893d0

namespace Ex4260381d0
def z : Finset V := ({0,2,3,4,9,16,22})
def t : Finset V := ({13,14,17,19})
def u : Finset V := ({0,16,22})
def h : Finset V := ({13,14,17,19})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=13 then ({0,1,5,10,14,17,19}) else if f.val=14 then ({0,1,10,12,13,17,19}) else if f.val=17 then ({0,1,7,10,13,14,19}) else if f.val=19 then ({0,1,8,10,13,14,17}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 44+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 44 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4260381d0

namespace Ex16769024d0
def z : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def t : Finset V := ({5,6,7,8,11,12})
def u : Finset V := (∅)
def h : Finset V := (∅)
def shore : Finset V := ({0,1,2,3,4,5,6,7,8,9,10,11,12})
def exposure (f : V) : Finset V := ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  exact dataBit_ok (by decide +kernel)
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 46+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 46 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex16769024d0

def Exceptional (I : Finset V) := I=members 287235 ∨ I=members 4260361 ∨ I=members 4260884
def Safe (Z : Finset V) := ∀ (D : Dag),StrictLive 24 D → sem_Comp 24 G D → Bzero 24 D=0 →
  D.length≤42 → ineligSet 24 D ⊆ Z → Exceptional (ineligSet 24 D)

theorem plain {Z : Finset V} (g : Good G 4 Z) : Safe Z := by
  intro D live sem _ small sub
  have bill := panelBound Budget9792.regular live sem sub g
  omega
theorem branch {Z : Finset V} (here : ∀ (D : Dag),StrictLive 24 D → sem_Comp 24 G D →
    Bzero 24 D=0 → D.length≤42 → ineligSet 24 D=Z → Exceptional (ineligSet 24 D))
    (kids : ∀ v∈Z,Safe (Z.erase v)) : Safe Z := by
  classical
  intro D live sem zero small sub
  by_cases same : ineligSet 24 D=Z
  · exact here D live sem zero small same
  · obtain ⟨v,mem,absent⟩ : ∃v∈Z,v∉ineligSet 24 D := by
      by_contra! all
      exact same (Finset.Subset.antisymm sub all)
    exact kids v mem D live sem zero small (fun i hi=>Finset.mem_erase.mpr ⟨fun e=>absent (e ▸ hi),sub hi⟩)
theorem g0 : Good G 4 (members 5782) := directRow G members 4 5782 1179648 18 1179648 [(17,1089858),(20,411683)] (by decide +kernel)
theorem g1 : Good G 4 (members 5790) := pivotRow G members 4 5790 278528 518 278528 [(14,1345606),(18,1100038)] 3 5782 (by decide +kernel) g0
theorem g2 : Good G 4 (members 7838) := pivotRow G members 4 7838 4726784 1024 532480 [(13,4867105),(19,4351233)] 11 5790 (by decide +kernel) g1
theorem g3 : Good G 4 (members 8094) := pivotRow G members 4 8094 9175040 2 8388608 [(23,933923)] 8 7838 (by decide +kernel) g2
theorem g4 : Good G 4 (members 8158) := pivotRow G members 4 8158 2310144 0 2162688 [(16,15613984),(21,6250497)] 6 8094 (by decide +kernel) g3
theorem g5 : Good G 4 (members 8190) := pivotRow G members 4 8190 1155072 0 32768 [(15,6250497)] 5 8158 (by decide +kernel) g4
theorem g6 : Good G 4 (members 7701) := directRow G members 4 7701 1572864 5 1572864 [(19,1073539),(20,802855)] (by decide +kernel)
theorem g7 : Good G 4 (members 7829) := pivotRow G members 4 7829 163840 7168 163840 [(15,2244898),(17,570434)] 7 7701 (by decide +kernel) g6
theorem g8 : Good G 4 (members 7837) := pivotRow G members 4 7837 286720 513 286720 [(13,933923),(14,1843267),(18,1204483)] 3 7829 (by decide +kernel) g7
theorem g9 : Good G 4 (members 8093) := pivotRow G members 4 8093 9175040 0 0 [] 8 7837 (by decide +kernel) g8
theorem g10 : Good G 4 (members 8157) := pivotRow G members 4 8157 2310144 0 65536 [(16,11419682)] 6 8093 (by decide +kernel) g9
theorem g11 : Good G 4 (members 8189) := pivotRow G members 4 8189 1155072 0 65536 [(16,12509186)] 5 8157 (by decide +kernel) g10
theorem g12 : Good G 4 (members 1819) := directRow G members 4 1819 786432 3 786432 [(18,1581251),(19,411683)] (by decide +kernel)
theorem g13 : Good G 4 (members 1851) := pivotRow G members 4 1851 98304 1544 98304 [(15,2179716),(16,4489796)] 5 1819 (by decide +kernel) g12
theorem g14 : Good G 4 (members 5947) := pivotRow G members 4 5947 9453568 2 8404992 [(14,9734210),(23,1361926)] 12 1851 (by decide +kernel) g13
theorem g15 : Good G 4 (members 7995) := pivotRow G members 4 7995 2629632 4098 2105344 [(13,2920454),(21,831554)] 11 5947 (by decide +kernel) g14
theorem g16 : Good G 4 (members 8123) := pivotRow G members 4 8123 4620288 0 131072 [(17,6062148)] 7 7995 (by decide +kernel) g15
theorem g17 : Good G 4 (members 8187) := pivotRow G members 4 8187 2310144 0 131072 [(17,8241156)] 6 8123 (by decide +kernel) g16
theorem g18 : Good G 4 (members 5910) := directRow G members 4 5910 1572864 6 1572864 [(19,1132677),(20,802855)] (by decide +kernel)
theorem g19 : Good G 4 (members 6038) := pivotRow G members 4 6038 393216 4114 393216 [(17,798787),(18,1247257)] 7 5910 (by decide +kernel) g18
theorem g20 : Good G 4 (members 6039) := pivotRow G members 4 6039 10518528 514 2129920 [(15,10764834),(21,8686146)] 0 6038 (by decide +kernel) g19
theorem g21 : Good G 4 (members 8087) := pivotRow G members 4 8087 6815744 4 2097152 [(21,5800012)] 11 6039 (by decide +kernel) g20
theorem g22 : Good G 4 (members 8151) := pivotRow G members 4 8151 2310144 0 81920 [(14,16482312),(16,15613984)] 6 8087 (by decide +kernel) g21
theorem g23 : Good G 4 (members 8183) := pivotRow G members 4 8183 1155072 0 8192 [(13,16482312)] 5 8151 (by decide +kernel) g22
theorem g24 : Good G 4 (members 1807) := directRow G members 4 1807 8650752 514 8650752 [(18,9445586),(23,307778)] (by decide +kernel)
theorem g25 : Good G 4 (members 1871) := pivotRow G members 4 1871 196608 1033 196608 [(16,4587569),(17,603265)] 6 1807 (by decide +kernel) g24
theorem g26 : Good G 4 (members 5967) := pivotRow G members 4 5967 9453568 2 1064960 [(14,9832466),(20,8800290)] 12 1871 (by decide +kernel) g25
theorem g27 : Good G 4 (members 8015) := pivotRow G members 4 8015 2629632 4098 532480 [(13,3018786),(19,2502674)] 11 5967 (by decide +kernel) g26
theorem g28 : Good G 4 (members 8143) := pivotRow G members 4 8143 4620288 0 32768 [(15,15073328)] 7 8015 (by decide +kernel) g27
theorem g29 : Good G 4 (members 8175) := pivotRow G members 4 8175 1155072 0 32768 [(15,16195600)] 5 8143 (by decide +kernel) g28
theorem g30 : Good G 4 (members 5647) := directRow G members 4 5647 9437184 10 9437184 [(20,8783922),(23,1089858)] (by decide +kernel)
theorem g31 : Good G 4 (members 5775) := pivotRow G members 4 5775 393216 4099 393216 [(17,798787),(18,1188115)] 7 5647 (by decide +kernel) g30
theorem g32 : Good G 4 (members 5791) := pivotRow G members 4 5791 573440 1030 573440 [(14,1867846),(15,2900006),(19,183554)] 4 5775 (by decide +kernel) g31
theorem g33 : Good G 4 (members 7839) := pivotRow G members 4 7839 4726784 1025 532480 [(13,4867105),(19,4351233)] 11 5791 (by decide +kernel) g32
theorem g34 : Good G 4 (members 8095) := pivotRow G members 4 8095 9240576 0 65536 [(16,13369440)] 8 7839 (by decide +kernel) g33
theorem g35 : Good G 4 (members 8159) := pivotRow G members 4 8159 2310144 0 65536 [(16,15613984)] 6 8095 (by decide +kernel) g34
theorem g36 : Good G 4 (members 8127) := pivotRow G members 4 8127 1155072 0 65536 [(16,14458944)] 5 8095 (by decide +kernel) g34
theorem g37 : Good G 4 (members 7191) := directRow G members 4 7191 6291456 20 6291456 [(21,4489796),(22,2179716)] (by decide +kernel)
theorem g38 : Good G 4 (members 7703) := pivotRow G members 4 7703 1572864 7 1572864 [(19,1073539),(20,802855)] 9 7191 (by decide +kernel) g37
theorem g39 : Good G 4 (members 7711) := pivotRow G members 4 7711 286720 515 286720 [(13,933923),(14,1843267),(18,1073539)] 3 7703 (by decide +kernel) g38
theorem g40 : Good G 4 (members 7967) := pivotRow G members 4 7967 9175040 2 262144 [(18,9969858)] 8 7711 (by decide +kernel) g39
theorem g41 : Good G 4 (members 8031) := pivotRow G members 4 8031 2310144 0 196608 [(16,15613984),(17,12148864)] 6 7967 (by decide +kernel) g40
theorem g42 : Good G 4 (members 8063) := pivotRow G members 4 8063 1155072 0 32768 [(15,12148864)] 5 8031 (by decide +kernel) g41
theorem g43 : Good G 4 (members 7903) := pivotRow G members 4 7903 2310144 0 65536 [(16,6439200)] 6 7839 (by decide +kernel) g33
theorem g44 : Good G 4 (members 7935) := pivotRow G members 4 7935 1155072 0 65536 [(16,7528704)] 5 7903 (by decide +kernel) g43
theorem g45 : Good G 4 (members 3351) := directRow G members 4 3351 2621440 6 2621440 [(19,2179716),(21,823366)] (by decide +kernel)
theorem g46 : Good G 4 (members 3359) := pivotRow G members 4 3359 270336 19 270336 [(13,921635),(18,1122449)] 3 3351 (by decide +kernel) g45
theorem g47 : Good G 4 (members 7455) := pivotRow G members 4 7455 12599296 1024 4210688 [(14,12625472),(22,8480384)] 12 3359 (by decide +kernel) g46
theorem g48 : Good G 4 (members 7583) := pivotRow G members 4 7583 4489216 4 32768 [(15,6570532)] 7 7455 (by decide +kernel) g47
theorem g49 : Good G 4 (members 7647) := pivotRow G members 4 7647 2310144 0 196608 [(16,15613984),(17,15065600)] 6 7583 (by decide +kernel) g48
theorem g50 : Good G 4 (members 7679) := pivotRow G members 4 7679 1155072 0 1048576 [(20,15065600)] 5 7647 (by decide +kernel) g49
theorem g51 : Good G 4 (members 799) := directRow G members 4 799 8912896 10 8912896 [(19,8539170),(23,570434)] (by decide +kernel)
theorem g52 : Good G 4 (members 927) := pivotRow G members 4 927 163840 266 163840 [(15,2244898),(17,570434)] 7 799 (by decide +kernel) g51
theorem g53 : Good G 4 (members 5023) := pivotRow G members 4 5023 12599296 512 4210688 [(14,12625472),(22,8506880)] 12 927 (by decide +kernel) g52
theorem g54 : Good G 4 (members 7071) := pivotRow G members 4 7071 4726784 1 8192 [(13,4867105)] 11 5023 (by decide +kernel) g53
theorem g55 : Good G 4 (members 7135) := pivotRow G members 4 7135 2310144 0 2162688 [(16,15613984),(21,13362176)] 6 7071 (by decide +kernel) g54
theorem g56 : Good G 4 (members 7167) := pivotRow G members 4 7167 1155072 0 1048576 [(20,13362176)] 5 7135 (by decide +kernel) g55
theorem g57 : Good G 4 (members 1559) := directRow G members 4 1559 163840 1026 163840 [(15,2244898),(17,570434)] (by decide +kernel)
theorem g58 : Good G 4 (members 1567) := pivotRow G members 4 1567 286720 515 286720 [(13,411683),(14,307778),(18,1073539)] 3 1559 (by decide +kernel) g57
theorem g59 : Good G 4 (members 1823) := pivotRow G members 4 1823 786432 7 786432 [(18,1581251),(19,411683)] 8 1567 (by decide +kernel) g58
theorem g60 : Good G 4 (members 1855) := pivotRow G members 4 1855 106496 1536 106496 [(13,497664),(15,2699392),(16,12625472)] 5 1823 (by decide +kernel) g59
theorem g61 : Good G 4 (members 5951) := pivotRow G members 4 5951 9453568 2 16384 [(14,9734210)] 12 1855 (by decide +kernel) g60
theorem g62 : Good G 4 (members 6079) := pivotRow G members 4 6079 4620288 0 4325376 [(17,14458944),(22,9947136)] 7 5951 (by decide +kernel) g61
theorem g63 : Good G 4 (members 6143) := pivotRow G members 4 6143 2310144 0 2097152 [(21,9947136)] 6 6079 (by decide +kernel) g62
theorem g64 : Good G 4 (members 1887) := pivotRow G members 4 1887 212992 1025 212992 [(14,497664),(16,4867105),(17,615553)] 6 1823 (by decide +kernel) g59
theorem g65 : Good G 4 (members 3935) := pivotRow G members 4 3935 2629632 2 8192 [(13,3018786)] 11 1887 (by decide +kernel) g64
theorem g66 : Good G 4 (members 4063) := pivotRow G members 4 4063 4620288 0 4227072 [(15,15613984),(22,3125248)] 7 3935 (by decide +kernel) g65
theorem g67 : Good G 4 (members 4095) := pivotRow G members 4 4095 1155072 0 1048576 [(20,3125248)] 5 4063 (by decide +kernel) g66
theorem s68 : Safe (members 8191) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 8191=Ex8191d0.z := by decide +kernel
    have fee := Ex8191d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 8191).erase 0=members 8190 := by decide +kernel
      change Safe ((members 8191).erase (0 : V))
      rw [e]; exact (plain g5)
    · intro _; have e : (members 8191).erase 1=members 8189 := by decide +kernel
      change Safe ((members 8191).erase (1 : V))
      rw [e]; exact (plain g11)
    · intro _; have e : (members 8191).erase 2=members 8187 := by decide +kernel
      change Safe ((members 8191).erase (2 : V))
      rw [e]; exact (plain g17)
    · intro _; have e : (members 8191).erase 3=members 8183 := by decide +kernel
      change Safe ((members 8191).erase (3 : V))
      rw [e]; exact (plain g23)
    · intro _; have e : (members 8191).erase 4=members 8175 := by decide +kernel
      change Safe ((members 8191).erase (4 : V))
      rw [e]; exact (plain g29)
    · intro _; have e : (members 8191).erase 5=members 8159 := by decide +kernel
      change Safe ((members 8191).erase (5 : V))
      rw [e]; exact (plain g35)
    · intro _; have e : (members 8191).erase 6=members 8127 := by decide +kernel
      change Safe ((members 8191).erase (6 : V))
      rw [e]; exact (plain g36)
    · intro _; have e : (members 8191).erase 7=members 8063 := by decide +kernel
      change Safe ((members 8191).erase (7 : V))
      rw [e]; exact (plain g42)
    · intro _; have e : (members 8191).erase 8=members 7935 := by decide +kernel
      change Safe ((members 8191).erase (8 : V))
      rw [e]; exact (plain g44)
    · intro _; have e : (members 8191).erase 9=members 7679 := by decide +kernel
      change Safe ((members 8191).erase (9 : V))
      rw [e]; exact (plain g50)
    · intro _; have e : (members 8191).erase 10=members 7167 := by decide +kernel
      change Safe ((members 8191).erase (10 : V))
      rw [e]; exact (plain g56)
    · intro _; have e : (members 8191).erase 11=members 6143 := by decide +kernel
      change Safe ((members 8191).erase (11 : V))
      rw [e]; exact (plain g63)
    · intro _; have e : (members 8191).erase 12=members 4095 := by decide +kernel
      change Safe ((members 8191).erase (12 : V))
      rw [e]; exact (plain g67)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g69 : Good G 4 (members 13187) := directRow G members 4 13187 12582912 8704 12582912 [(22,8490504),(23,4294156)] (by decide +kernel)
theorem g70 : Good G 4 (members 14211) := pivotRow G members 4 14211 1310720 8195 1310720 [(18,1148940),(20,411683)] 10 13187 (by decide +kernel) g69
theorem g71 : Good G 4 (members 14275) := pivotRow G members 4 14275 2293760 12288 2293760 [(16,14811192),(17,2723852),(21,497664)] 6 14211 (by decide +kernel) g70
theorem g72 : Good G 4 (members 14291) := pivotRow G members 4 14291 573440 9218 573440 [(14,3702798),(15,2900006),(19,1361926)] 4 14275 (by decide +kernel) g71
theorem g73 : Good G 4 (members 26115) := directRow G members 4 26115 1048584 3 1048584 [(3,1312855),(20,2232634)] (by decide +kernel)
theorem g74 : Good G 4 (members 26371) := pivotRow G members 4 26371 589832 1025 589832 [(3,856069),(16,4719725),(19,203801)] 8 26115 (by decide +kernel) g73
theorem g75 : Good G 4 (members 26499) := pivotRow G members 4 26499 425984 24578 425984 [(15,2494514),(17,823366),(18,2789386)] 7 26371 (by decide +kernel) g74
theorem g76 : Good G 4 (members 46850) := directRow G members 4 46850 1048608 258 1048608 [(5,1051103),(20,411683)] (by decide +kernel)
theorem g77 : Good G 4 (members 46914) := pivotRow G members 4 46914 212992 41984 212992 [(14,1247257),(16,4867105),(17,607365)] 6 46850 (by decide +kernel) g76
theorem g78 : Good G 4 (members 42754) := directRow G members 4 42754 65568 1536 65568 [(5,73373),(16,4457077)] (by decide +kernel)
theorem g79 : Good G 4 (members 59138) := pivotRow G members 4 59138 1048600 258 1048600 [(3,1312855),(4,1573071),(20,2232634)] 14 42754 (by decide +kernel) g78
theorem g80 : Good G 4 (members 72725) := directRow G members 4 72725 10485760 65552 10485760 [(21,8659538),(23,2122626)] (by decide +kernel)
theorem g81 : Good G 4 (members 73237) := pivotRow G members 4 73237 1572864 65541 1572864 [(19,1073539),(20,802855)] 9 72725 (by decide +kernel) g80
theorem g82 : Good G 4 (members 73365) := pivotRow G members 4 73365 4358144 66560 4358144 [(15,6439200),(17,5284160),(22,189698)] 7 73237 (by decide +kernel) g81
theorem g83 : Good G 4 (members 73373) := pivotRow G members 4 73373 286720 66049 286720 [(13,933923),(14,1843267),(18,1204483)] 3 73365 (by decide +kernel) g82
theorem g84 : Good G 4 (members 79489) := directRow G members 4 79489 1048608 129 1048608 [(5,1051103),(20,411683)] (by decide +kernel)
theorem g85 : Good G 4 (members 79505) := pivotRow G members 4 79505 573440 74752 573440 [(14,1605710),(15,2900006),(19,183554)] 4 79489 (by decide +kernel) g84
theorem g86 : Good G 4 (members 83585) := directRow G members 4 83585 32832 1536 32832 [(6,171274),(15,8653426)] (by decide +kernel)
theorem g87 : Good G 4 (members 91777) := pivotRow G members 4 91777 131112 1025 131112 [(3,399411),(5,171274),(17,4719725)] 13 83585 (by decide +kernel) g86
theorem g88 : Good G 4 (members 112128) := directRow G members 4 112128 1048576 106496 1048576 [(20,411683)] (by decide +kernel)
theorem g89 : Good G 4 (members 165122) := directRow G members 4 165122 128 1282 128 [(7,268919)] (by decide +kernel)
theorem g90 : Good G 4 (members 173314) := pivotRow G members 4 173314 36 1282 36 [(2,8392442),(5,73373)] 13 165122 (by decide +kernel) g89
theorem g91 : Good G 4 (members 177410) := pivotRow G members 4 177410 5242884 33024 5242884 [(2,13631576),(20,4457077),(22,1116317)] 12 173314 (by decide +kernel) g90
theorem g92 : Good G 4 (members 181506) := pivotRow G members 4 181506 80 1282 80 [(4,529647),(6,73373)] 14 165122 (by decide +kernel) g89
theorem g93 : Good G 4 (members 189698) := pivotRow G members 4 189698 44 1282 44 [(2,8392442),(3,268919),(5,73373)] 13 181506 (by decide +kernel) g92
theorem g94 : Good G 4 (members 168968) := directRow G members 4 168968 128 5128 128 [(7,268919)] (by decide +kernel)
theorem g95 : Good G 4 (members 234504) := pivotRow G members 4 234504 96 5128 96 [(5,14291),(6,20391)] 16 168968 (by decide +kernel) g94
theorem g96 : Good G 4 (members 236552) := pivotRow G members 4 236552 6291488 131080 6291488 [(5,6300432),(21,4457077),(22,2114470)] 11 234504 (by decide +kernel) g95
theorem g97 : Good G 4 (members 287234) := directRow G members 4 287234 8 514 0 [] (by decide +kernel)
theorem g98 : Good G 4 (members 287233) := directRow G members 4 287233 8 513 0 [] (by decide +kernel)
theorem g99 : Good G 4 (members 286723) := directRow G members 4 286723 8 3 0 [] (by decide +kernel)
theorem g100 : Good G 4 (members 279043) := directRow G members 4 279043 8 515 8 [(3,14291)] (by decide +kernel)
theorem g101 : Good G 4 (members 270851) := directRow G members 4 270851 8 515 8 [(3,20391)] (by decide +kernel)
theorem g102 : Good G 4 (members 25091) := directRow G members 4 25091 8 515 8 [(3,268919)] (by decide +kernel)
theorem s103 : Safe (members 287235) := by
  apply branch
  · intro D live sem zero small eq
    exact Or.inl eq
  · intro v
    fin_cases v
    · intro _; have e : (members 287235).erase 0=members 287234 := by decide +kernel
      change Safe ((members 287235).erase (0 : V))
      rw [e]; exact (plain g97)
    · intro _; have e : (members 287235).erase 1=members 287233 := by decide +kernel
      change Safe ((members 287235).erase (1 : V))
      rw [e]; exact (plain g98)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 287235).erase 9=members 286723 := by decide +kernel
      change Safe ((members 287235).erase (9 : V))
      rw [e]; exact (plain g99)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 287235).erase 13=members 279043 := by decide +kernel
      change Safe ((members 287235).erase (13 : V))
      rw [e]; exact (plain g100)
    · intro _; have e : (members 287235).erase 14=members 270851 := by decide +kernel
      change Safe ((members 287235).erase (14 : V))
      rw [e]; exact (plain g101)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 287235).erase 18=members 25091 := by decide +kernel
      change Safe ((members 287235).erase (18 : V))
      rw [e]; exact (plain g102)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g104 : Good G 4 (members 330244) := directRow G members 4 330244 256 2564 256 [(8,529647)] (by decide +kernel)
theorem g105 : Good G 4 (members 363012) := pivotRow G members 4 363012 160 2564 160 [(5,14291),(7,138555)] 15 330244 (by decide +kernel) g104
theorem g106 : Good G 4 (members 379396) := pivotRow G members 4 379396 88 2564 88 [(3,14291),(4,529647),(6,138555)] 14 363012 (by decide +kernel) g105
theorem g107 : Good G 4 (members 432130) := directRow G members 4 432130 4194304 425984 4194304 [(22,91777)] (by decide +kernel)
theorem g108 : Good G 4 (members 497664) := directRow G members 4 497664 128 71680 128 [(7,4196221)] (by decide +kernel)
theorem g109 : Good G 4 (members 533507) := directRow G members 4 533507 2048 1027 2048 [(11,2102206)] (by decide +kernel)
theorem g110 : Good G 4 (members 664579) := pivotRow G members 4 664579 516 1027 516 [(2,8392442),(9,1051103)] 17 533507 (by decide +kernel) g109
theorem g111 : Good G 4 (members 680963) := pivotRow G members 4 680963 2097176 131074 2097176 [(3,2363958),(4,2134798),(21,9439450)] 14 664579 (by decide +kernel) g110
theorem g112 : Good G 4 (members 726016) := directRow G members 4 726016 64 529408 64 [(6,20391)] (by decide +kernel)
theorem g113 : Good G 4 (members 758784) := pivotRow G members 4 758784 48 136192 48 [(4,20391),(5,14291)] 15 726016 (by decide +kernel) g112
theorem g114 : Good G 4 (members 766976) := pivotRow G members 4 766976 36 529408 36 [(2,8392442),(5,1051103)] 13 758784 (by decide +kernel) g113
theorem g115 : Good G 4 (members 790594) := directRow G members 4 790594 256 4162 256 [(8,73373)] (by decide +kernel)
theorem g116 : Good G 4 (members 823362) := pivotRow G members 4 823362 144 4162 144 [(4,20391),(7,138555)] 15 790594 (by decide +kernel) g115
theorem g117 : Good G 4 (members 831554) := pivotRow G members 4 831554 2088 4162 2088 [(3,20391),(5,73373),(11,2102206)] 13 823362 (by decide +kernel) g116
theorem g118 : Good G 4 (members 1441795) := directRow G members 4 1441795 128 1048579 128 [(7,40782)] (by decide +kernel)
theorem g119 : Good G 4 (members 1458179) := pivotRow G members 4 1458179 72 1048579 72 [(3,14291),(6,73373)] 14 1441795 (by decide +kernel) g118
theorem g120 : Good G 4 (members 1982467) := pivotRow G members 4 1982467 784 3 272 [(4,40782),(8,73373)] 19 1458179 (by decide +kernel) g119
theorem g121 : Good G 4 (members 1990659) := pivotRow G members 4 1990659 2092 3 2084 [(2,8392442),(5,40782),(11,2102206)] 13 1982467 (by decide +kernel) g120
theorem g122 : Good G 4 (members 2887682) := directRow G members 4 2887682 256 2101250 256 [(8,73373)] (by decide +kernel)
theorem g123 : Good G 4 (members 3018754) := pivotRow G members 4 3018754 192 528386 192 [(6,20391),(7,40782)] 17 2887682 (by decide +kernel) g122
theorem g124 : Good G 4 (members 3026946) := pivotRow G members 4 3026946 2052 266242 2052 [(2,8392442),(11,4196221)] 13 3018754 (by decide +kernel) g123
theorem g125 : Good G 4 (members 3059714) := pivotRow G members 4 3059714 145 12290 145 [(0,8392442),(4,20391),(7,4196221)] 15 3026946 (by decide +kernel) g124
theorem g126 : Good G 4 (members 3026944) := directRow G members 4 3026944 2048 397312 2048 [(11,4196221)] (by decide +kernel)
theorem g127 : Good G 4 (members 3059712) := pivotRow G members 4 3059712 129 536576 129 [(0,8392442),(7,4196221)] 15 3026944 (by decide +kernel) g126
theorem g128 : Good G 4 (members 3125248) := pivotRow G members 4 3125248 96 790528 96 [(5,1051103),(6,20391)] 16 3059712 (by decide +kernel) g127
theorem g129 : Good G 4 (members 4261392) := directRow G members 4 4261392 524288 4260864 524288 [(19,150819)] (by decide +kernel)
theorem g130 : Good G 4 (members 4261400) := pivotRow G members 4 4261400 278528 4260352 278528 [(14,301638),(18,1067399)] 3 4261392 (by decide +kernel) g129
theorem g131 : Good G 4 (members 4261380) := directRow G members 4 4261380 131072 4260864 131072 [(17,537795)] (by decide +kernel)
theorem g132 : Good G 4 (members 4260880) := directRow G members 4 4260880 0 4260880 0 [] (by decide +kernel)
theorem g133 : Good G 4 (members 4260868) := directRow G members 4 4260868 0 4260868 0 [] (by decide +kernel)
theorem g134 : Good G 4 (members 4259860) := directRow G members 4 4259860 0 4259860 0 [] (by decide +kernel)
theorem g135 : Good G 4 (members 4195348) := directRow G members 4 4195348 0 4195348 0 [] (by decide +kernel)
theorem g136 : Good G 4 (members 66580) := directRow G members 4 66580 0 66580 0 [] (by decide +kernel)
theorem s137 : Safe (members 4260884) := by
  apply branch
  · intro D live sem zero small eq
    exact Or.inr (Or.inr eq)
  · intro v
    fin_cases v
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260884).erase 2=members 4260880 := by decide +kernel
      change Safe ((members 4260884).erase (2 : V))
      rw [e]; exact (plain g132)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260884).erase 4=members 4260868 := by decide +kernel
      change Safe ((members 4260884).erase (4 : V))
      rw [e]; exact (plain g133)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260884).erase 10=members 4259860 := by decide +kernel
      change Safe ((members 4260884).erase (10 : V))
      rw [e]; exact (plain g134)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260884).erase 16=members 4195348 := by decide +kernel
      change Safe ((members 4260884).erase (16 : V))
      rw [e]; exact (plain g135)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260884).erase 22=members 66580 := by decide +kernel
      change Safe ((members 4260884).erase (22 : V))
      rw [e]; exact (plain g136)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g138 : Good G 4 (members 4260372) := directRow G members 4 4260372 131072 4259856 131072 [(17,537795)] (by decide +kernel)
theorem g139 : Good G 4 (members 4195860) := directRow G members 4 4195860 131072 4195344 131072 [(17,537795)] (by decide +kernel)
theorem g140 : Good G 4 (members 67092) := directRow G members 4 67092 131072 66576 131072 [(17,537795)] (by decide +kernel)
theorem s141 : Safe (members 4261396) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4261396=Ex4261396d0.z := by decide +kernel
    have fee := Ex4261396d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261396).erase 2=members 4261392 := by decide +kernel
      change Safe ((members 4261396).erase (2 : V))
      rw [e]; exact (plain g129)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261396).erase 4=members 4261380 := by decide +kernel
      change Safe ((members 4261396).erase (4 : V))
      rw [e]; exact (plain g131)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261396).erase 9=members 4260884 := by decide +kernel
      change Safe ((members 4261396).erase (9 : V))
      rw [e]; exact s137
    · intro _; have e : (members 4261396).erase 10=members 4260372 := by decide +kernel
      change Safe ((members 4261396).erase (10 : V))
      rw [e]; exact (plain g138)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261396).erase 16=members 4195860 := by decide +kernel
      change Safe ((members 4261396).erase (16 : V))
      rw [e]; exact (plain g139)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261396).erase 22=members 67092 := by decide +kernel
      change Safe ((members 4261396).erase (22 : V))
      rw [e]; exact (plain g140)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g142 : Good G 4 (members 4261384) := directRow G members 4 4261384 262144 4260352 262144 [(18,1057235)] (by decide +kernel)
theorem g143 : Good G 4 (members 4261388) := pivotRow G members 4 4261388 139264 4260864 139264 [(13,150819),(17,537795)] 2 4261384 (by decide +kernel) g142
theorem g144 : Good G 4 (members 4260888) := directRow G members 4 4260888 16384 4260864 16384 [(14,46914)] (by decide +kernel)
theorem g145 : Good G 4 (members 4260876) := directRow G members 4 4260876 8192 4260864 8192 [(13,150819)] (by decide +kernel)
theorem g146 : Good G 4 (members 4259868) := directRow G members 4 4259868 8192 4259856 8192 [(13,150819)] (by decide +kernel)
theorem g147 : Good G 4 (members 4195356) := directRow G members 4 4195356 8192 4195344 8192 [(13,150819)] (by decide +kernel)
theorem g148 : Good G 4 (members 66588) := directRow G members 4 66588 8192 66576 8192 [(13,150819)] (by decide +kernel)
theorem s149 : Safe (members 4260892) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4260892=Ex4260892d0.z := by decide +kernel
    have fee := Ex4260892d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260892).erase 2=members 4260888 := by decide +kernel
      change Safe ((members 4260892).erase (2 : V))
      rw [e]; exact (plain g144)
    · intro _; have e : (members 4260892).erase 3=members 4260884 := by decide +kernel
      change Safe ((members 4260892).erase (3 : V))
      rw [e]; exact s137
    · intro _; have e : (members 4260892).erase 4=members 4260876 := by decide +kernel
      change Safe ((members 4260892).erase (4 : V))
      rw [e]; exact (plain g145)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260892).erase 10=members 4259868 := by decide +kernel
      change Safe ((members 4260892).erase (10 : V))
      rw [e]; exact (plain g146)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260892).erase 16=members 4195356 := by decide +kernel
      change Safe ((members 4260892).erase (16 : V))
      rw [e]; exact (plain g147)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260892).erase 22=members 66588 := by decide +kernel
      change Safe ((members 4260892).erase (22 : V))
      rw [e]; exact (plain g148)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g150 : Good G 4 (members 4260380) := pivotRow G members 4 4260380 24576 4260352 24576 [(13,150819),(14,46914)] 3 4260372 (by decide +kernel) g138
theorem g151 : Good G 4 (members 4195868) := pivotRow G members 4 4195868 24576 4195840 24576 [(13,150819),(14,46914)] 3 4195860 (by decide +kernel) g139
theorem g152 : Good G 4 (members 67100) := pivotRow G members 4 67100 24576 67072 24576 [(13,150819),(14,46914)] 3 67092 (by decide +kernel) g140
theorem s153 : Safe (members 4261404) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4261404=Ex4261404d0.z := by decide +kernel
    have fee := Ex4261404d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261404).erase 2=members 4261400 := by decide +kernel
      change Safe ((members 4261404).erase (2 : V))
      rw [e]; exact (plain g130)
    · intro _; have e : (members 4261404).erase 3=members 4261396 := by decide +kernel
      change Safe ((members 4261404).erase (3 : V))
      rw [e]; exact s141
    · intro _; have e : (members 4261404).erase 4=members 4261388 := by decide +kernel
      change Safe ((members 4261404).erase (4 : V))
      rw [e]; exact (plain g143)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261404).erase 9=members 4260892 := by decide +kernel
      change Safe ((members 4261404).erase (9 : V))
      rw [e]; exact s149
    · intro _; have e : (members 4261404).erase 10=members 4260380 := by decide +kernel
      change Safe ((members 4261404).erase (10 : V))
      rw [e]; exact (plain g150)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261404).erase 16=members 4195868 := by decide +kernel
      change Safe ((members 4261404).erase (16 : V))
      rw [e]; exact (plain g151)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261404).erase 22=members 67100 := by decide +kernel
      change Safe ((members 4261404).erase (22 : V))
      rw [e]; exact (plain g152)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g154 : Good G 4 (members 4261377) := directRow G members 4 4261377 1048576 4259841 1048576 [(20,399411)] (by decide +kernel)
theorem g155 : Good G 4 (members 4261393) := pivotRow G members 4 4261393 557056 4260864 557056 [(15,2625710),(19,171274)] 4 4261377 (by decide +kernel) g154
theorem g156 : Good G 4 (members 4260873) := directRow G members 4 4260873 262144 4259841 262144 [(18,1057235)] (by decide +kernel)
theorem g157 : Good G 4 (members 4260360) := directRow G members 4 4260360 0 4260360 0 [] (by decide +kernel)
theorem g158 : Good G 4 (members 4260353) := directRow G members 4 4260353 0 4260353 0 [] (by decide +kernel)
theorem g159 : Good G 4 (members 4259849) := directRow G members 4 4259849 0 4259849 0 [] (by decide +kernel)
theorem g160 : Good G 4 (members 4194825) := directRow G members 4 4194825 0 4194825 0 [] (by decide +kernel)
theorem g161 : Good G 4 (members 66057) := directRow G members 4 66057 0 66057 0 [] (by decide +kernel)
theorem s162 : Safe (members 4260361) := by
  apply branch
  · intro D live sem zero small eq
    exact Or.inr (Or.inl eq)
  · intro v
    fin_cases v
    · intro _; have e : (members 4260361).erase 0=members 4260360 := by decide +kernel
      change Safe ((members 4260361).erase (0 : V))
      rw [e]; exact (plain g157)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260361).erase 3=members 4260353 := by decide +kernel
      change Safe ((members 4260361).erase (3 : V))
      rw [e]; exact (plain g158)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260361).erase 9=members 4259849 := by decide +kernel
      change Safe ((members 4260361).erase (9 : V))
      rw [e]; exact (plain g159)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260361).erase 16=members 4194825 := by decide +kernel
      change Safe ((members 4260361).erase (16 : V))
      rw [e]; exact (plain g160)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260361).erase 22=members 66057 := by decide +kernel
      change Safe ((members 4260361).erase (22 : V))
      rw [e]; exact (plain g161)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g163 : Good G 4 (members 4195849) := directRow G members 4 4195849 262144 4194817 262144 [(18,1057235)] (by decide +kernel)
theorem g164 : Good G 4 (members 67081) := directRow G members 4 67081 262144 66049 262144 [(18,1057235)] (by decide +kernel)
theorem s165 : Safe (members 4261385) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4261385=Ex4261385d0.z := by decide +kernel
    have fee := Ex4261385d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 4261385).erase 0=members 4261384 := by decide +kernel
      change Safe ((members 4261385).erase (0 : V))
      rw [e]; exact (plain g142)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261385).erase 3=members 4261377 := by decide +kernel
      change Safe ((members 4261385).erase (3 : V))
      rw [e]; exact (plain g154)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261385).erase 9=members 4260873 := by decide +kernel
      change Safe ((members 4261385).erase (9 : V))
      rw [e]; exact (plain g156)
    · intro _; have e : (members 4261385).erase 10=members 4260361 := by decide +kernel
      change Safe ((members 4261385).erase (10 : V))
      rw [e]; exact s162
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261385).erase 16=members 4195849 := by decide +kernel
      change Safe ((members 4261385).erase (16 : V))
      rw [e]; exact (plain g163)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261385).erase 22=members 67081 := by decide +kernel
      change Safe ((members 4261385).erase (22 : V))
      rw [e]; exact (plain g164)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g166 : Good G 4 (members 4260889) := pivotRow G members 4 4260889 49152 4260864 49152 [(14,46914),(15,2114470)] 4 4260873 (by decide +kernel) g156
theorem g167 : Good G 4 (members 4260376) := directRow G members 4 4260376 16384 4260352 16384 [(14,46914)] (by decide +kernel)
theorem g168 : Good G 4 (members 4260369) := directRow G members 4 4260369 32768 4260352 32768 [(15,2114470)] (by decide +kernel)
theorem g169 : Good G 4 (members 4259865) := directRow G members 4 4259865 16384 4259841 16384 [(14,46914)] (by decide +kernel)
theorem g170 : Good G 4 (members 4194841) := directRow G members 4 4194841 16384 4194817 16384 [(14,46914)] (by decide +kernel)
theorem g171 : Good G 4 (members 66073) := directRow G members 4 66073 16384 66049 16384 [(14,46914)] (by decide +kernel)
theorem s172 : Safe (members 4260377) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4260377=Ex4260377d0.z := by decide +kernel
    have fee := Ex4260377d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 4260377).erase 0=members 4260376 := by decide +kernel
      change Safe ((members 4260377).erase (0 : V))
      rw [e]; exact (plain g167)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260377).erase 3=members 4260369 := by decide +kernel
      change Safe ((members 4260377).erase (3 : V))
      rw [e]; exact (plain g168)
    · intro _; have e : (members 4260377).erase 4=members 4260361 := by decide +kernel
      change Safe ((members 4260377).erase (4 : V))
      rw [e]; exact s162
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260377).erase 9=members 4259865 := by decide +kernel
      change Safe ((members 4260377).erase (9 : V))
      rw [e]; exact (plain g169)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260377).erase 16=members 4194841 := by decide +kernel
      change Safe ((members 4260377).erase (16 : V))
      rw [e]; exact (plain g170)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260377).erase 22=members 66073 := by decide +kernel
      change Safe ((members 4260377).erase (22 : V))
      rw [e]; exact (plain g171)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g173 : Good G 4 (members 4195865) := pivotRow G members 4 4195865 49152 4195840 49152 [(14,46914),(15,2114470)] 4 4195849 (by decide +kernel) g163
theorem g174 : Good G 4 (members 67097) := pivotRow G members 4 67097 49152 67072 49152 [(14,46914),(15,2114470)] 4 67081 (by decide +kernel) g164
theorem s175 : Safe (members 4261401) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4261401=Ex4261401d0.z := by decide +kernel
    have fee := Ex4261401d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 4261401).erase 0=members 4261400 := by decide +kernel
      change Safe ((members 4261401).erase (0 : V))
      rw [e]; exact (plain g130)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261401).erase 3=members 4261393 := by decide +kernel
      change Safe ((members 4261401).erase (3 : V))
      rw [e]; exact (plain g155)
    · intro _; have e : (members 4261401).erase 4=members 4261385 := by decide +kernel
      change Safe ((members 4261401).erase (4 : V))
      rw [e]; exact s165
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261401).erase 9=members 4260889 := by decide +kernel
      change Safe ((members 4261401).erase (9 : V))
      rw [e]; exact (plain g166)
    · intro _; have e : (members 4261401).erase 10=members 4260377 := by decide +kernel
      change Safe ((members 4261401).erase (10 : V))
      rw [e]; exact s172
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261401).erase 16=members 4195865 := by decide +kernel
      change Safe ((members 4261401).erase (16 : V))
      rw [e]; exact (plain g173)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261401).erase 22=members 67097 := by decide +kernel
      change Safe ((members 4261401).erase (22 : V))
      rw [e]; exact (plain g174)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g176 : Good G 4 (members 4260869) := directRow G members 4 4260869 2097152 4259844 2097152 [(21,301638)] (by decide +kernel)
theorem g177 : Good G 4 (members 4261381) := pivotRow G members 4 4261381 1179648 4259841 1179648 [(17,1057235),(20,399411)] 9 4260869 (by decide +kernel) g176
theorem g178 : Good G 4 (members 4260881) := directRow G members 4 4260881 32768 4260864 32768 [(15,2114470)] (by decide +kernel)
theorem g179 : Good G 4 (members 4259861) := directRow G members 4 4259861 32768 4259844 32768 [(15,2114470)] (by decide +kernel)
theorem g180 : Good G 4 (members 4195349) := directRow G members 4 4195349 32768 4195332 32768 [(15,2114470)] (by decide +kernel)
theorem g181 : Good G 4 (members 66581) := directRow G members 4 66581 32768 66564 32768 [(15,2114470)] (by decide +kernel)
theorem s182 : Safe (members 4260885) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4260885=Ex4260885d0.z := by decide +kernel
    have fee := Ex4260885d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 4260885).erase 0=members 4260884 := by decide +kernel
      change Safe ((members 4260885).erase (0 : V))
      rw [e]; exact s137
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260885).erase 2=members 4260881 := by decide +kernel
      change Safe ((members 4260885).erase (2 : V))
      rw [e]; exact (plain g178)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260885).erase 4=members 4260869 := by decide +kernel
      change Safe ((members 4260885).erase (4 : V))
      rw [e]; exact (plain g176)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260885).erase 10=members 4259861 := by decide +kernel
      change Safe ((members 4260885).erase (10 : V))
      rw [e]; exact (plain g179)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260885).erase 16=members 4195349 := by decide +kernel
      change Safe ((members 4260885).erase (16 : V))
      rw [e]; exact (plain g180)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260885).erase 22=members 66581 := by decide +kernel
      change Safe ((members 4260885).erase (22 : V))
      rw [e]; exact (plain g181)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g183 : Good G 4 (members 4260373) := directRow G members 4 4260373 163840 4259840 163840 [(15,2244898),(17,570434)] (by decide +kernel)
theorem g184 : Good G 4 (members 4195861) := directRow G members 4 4195861 163840 4195328 163840 [(15,2244898),(17,570434)] (by decide +kernel)
theorem g185 : Good G 4 (members 67093) := directRow G members 4 67093 163840 66560 163840 [(15,2244898),(17,570434)] (by decide +kernel)
theorem s186 : Safe (members 4261397) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4261397=Ex4261397d0.z := by decide +kernel
    have fee := Ex4261397d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 4261397).erase 0=members 4261396 := by decide +kernel
      change Safe ((members 4261397).erase (0 : V))
      rw [e]; exact s141
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261397).erase 2=members 4261393 := by decide +kernel
      change Safe ((members 4261397).erase (2 : V))
      rw [e]; exact (plain g155)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261397).erase 4=members 4261381 := by decide +kernel
      change Safe ((members 4261397).erase (4 : V))
      rw [e]; exact (plain g177)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261397).erase 9=members 4260885 := by decide +kernel
      change Safe ((members 4261397).erase (9 : V))
      rw [e]; exact s182
    · intro _; have e : (members 4261397).erase 10=members 4260373 := by decide +kernel
      change Safe ((members 4261397).erase (10 : V))
      rw [e]; exact (plain g183)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261397).erase 16=members 4195861 := by decide +kernel
      change Safe ((members 4261397).erase (16 : V))
      rw [e]; exact (plain g184)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261397).erase 22=members 67093 := by decide +kernel
      change Safe ((members 4261397).erase (22 : V))
      rw [e]; exact (plain g185)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g187 : Good G 4 (members 4260877) := pivotRow G members 4 4260877 270336 4259841 270336 [(13,399411),(18,1057235)] 3 4260869 (by decide +kernel) g176
theorem g188 : Good G 4 (members 4260364) := directRow G members 4 4260364 8192 4260352 8192 [(13,150819)] (by decide +kernel)
theorem g189 : Good G 4 (members 4260357) := directRow G members 4 4260357 131072 4259841 131072 [(17,537795)] (by decide +kernel)
theorem g190 : Good G 4 (members 4259853) := directRow G members 4 4259853 8192 4259841 8192 [(13,150819)] (by decide +kernel)
theorem g191 : Good G 4 (members 4194829) := directRow G members 4 4194829 8192 4194817 8192 [(13,150819)] (by decide +kernel)
theorem g192 : Good G 4 (members 66061) := directRow G members 4 66061 8192 66049 8192 [(13,150819)] (by decide +kernel)
theorem s193 : Safe (members 4260365) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4260365=Ex4260365d0.z := by decide +kernel
    have fee := Ex4260365d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 4260365).erase 0=members 4260364 := by decide +kernel
      change Safe ((members 4260365).erase (0 : V))
      rw [e]; exact (plain g188)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260365).erase 2=members 4260361 := by decide +kernel
      change Safe ((members 4260365).erase (2 : V))
      rw [e]; exact s162
    · intro _; have e : (members 4260365).erase 3=members 4260357 := by decide +kernel
      change Safe ((members 4260365).erase (3 : V))
      rw [e]; exact (plain g189)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260365).erase 9=members 4259853 := by decide +kernel
      change Safe ((members 4260365).erase (9 : V))
      rw [e]; exact (plain g190)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260365).erase 16=members 4194829 := by decide +kernel
      change Safe ((members 4260365).erase (16 : V))
      rw [e]; exact (plain g191)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260365).erase 22=members 66061 := by decide +kernel
      change Safe ((members 4260365).erase (22 : V))
      rw [e]; exact (plain g192)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g194 : Good G 4 (members 4195853) := pivotRow G members 4 4195853 139264 4195329 139264 [(13,150819),(17,537795)] 2 4195849 (by decide +kernel) g163
theorem g195 : Good G 4 (members 67085) := pivotRow G members 4 67085 139264 66561 139264 [(13,150819),(17,537795)] 2 67081 (by decide +kernel) g164
theorem s196 : Safe (members 4261389) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4261389=Ex4261389d0.z := by decide +kernel
    have fee := Ex4261389d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 4261389).erase 0=members 4261388 := by decide +kernel
      change Safe ((members 4261389).erase (0 : V))
      rw [e]; exact (plain g143)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261389).erase 2=members 4261385 := by decide +kernel
      change Safe ((members 4261389).erase (2 : V))
      rw [e]; exact s165
    · intro _; have e : (members 4261389).erase 3=members 4261381 := by decide +kernel
      change Safe ((members 4261389).erase (3 : V))
      rw [e]; exact (plain g177)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261389).erase 9=members 4260877 := by decide +kernel
      change Safe ((members 4261389).erase (9 : V))
      rw [e]; exact (plain g187)
    · intro _; have e : (members 4261389).erase 10=members 4260365 := by decide +kernel
      change Safe ((members 4261389).erase (10 : V))
      rw [e]; exact s193
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261389).erase 16=members 4195853 := by decide +kernel
      change Safe ((members 4261389).erase (16 : V))
      rw [e]; exact (plain g194)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261389).erase 22=members 67085 := by decide +kernel
      change Safe ((members 4261389).erase (22 : V))
      rw [e]; exact (plain g195)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g197 : Good G 4 (members 4259869) := pivotRow G members 4 4259869 24576 4259841 24576 [(13,150819),(14,46914)] 3 4259861 (by decide +kernel) g179
theorem g198 : Good G 4 (members 4195357) := pivotRow G members 4 4195357 24576 4195329 24576 [(13,150819),(14,46914)] 3 4195349 (by decide +kernel) g180
theorem g199 : Good G 4 (members 66589) := pivotRow G members 4 66589 24576 66561 24576 [(13,150819),(14,46914)] 3 66581 (by decide +kernel) g181
theorem s200 : Safe (members 4260893) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4260893=Ex4260893d0.z := by decide +kernel
    have fee := Ex4260893d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 4260893).erase 0=members 4260892 := by decide +kernel
      change Safe ((members 4260893).erase (0 : V))
      rw [e]; exact s149
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260893).erase 2=members 4260889 := by decide +kernel
      change Safe ((members 4260893).erase (2 : V))
      rw [e]; exact (plain g166)
    · intro _; have e : (members 4260893).erase 3=members 4260885 := by decide +kernel
      change Safe ((members 4260893).erase (3 : V))
      rw [e]; exact s182
    · intro _; have e : (members 4260893).erase 4=members 4260877 := by decide +kernel
      change Safe ((members 4260893).erase (4 : V))
      rw [e]; exact (plain g187)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260893).erase 10=members 4259869 := by decide +kernel
      change Safe ((members 4260893).erase (10 : V))
      rw [e]; exact (plain g197)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260893).erase 16=members 4195357 := by decide +kernel
      change Safe ((members 4260893).erase (16 : V))
      rw [e]; exact (plain g198)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260893).erase 22=members 66589 := by decide +kernel
      change Safe ((members 4260893).erase (22 : V))
      rw [e]; exact (plain g199)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g201 : Good G 4 (members 4194837) := directRow G members 4 4194837 32768 4194820 32768 [(15,2114470)] (by decide +kernel)
theorem g202 : Good G 4 (members 4194845) := pivotRow G members 4 4194845 24576 4194817 24576 [(13,150819),(14,46914)] 3 4194837 (by decide +kernel) g201
theorem g203 : Good G 4 (members 66069) := directRow G members 4 66069 32768 66052 32768 [(15,2114470)] (by decide +kernel)
theorem g204 : Good G 4 (members 66077) := pivotRow G members 4 66077 24576 66049 24576 [(13,150819),(14,46914)] 3 66069 (by decide +kernel) g203
theorem s205 : Safe (members 4260381) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4260381=Ex4260381d0.z := by decide +kernel
    have fee := Ex4260381d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 4260381).erase 0=members 4260380 := by decide +kernel
      change Safe ((members 4260381).erase (0 : V))
      rw [e]; exact (plain g150)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260381).erase 2=members 4260377 := by decide +kernel
      change Safe ((members 4260381).erase (2 : V))
      rw [e]; exact s172
    · intro _; have e : (members 4260381).erase 3=members 4260373 := by decide +kernel
      change Safe ((members 4260381).erase (3 : V))
      rw [e]; exact (plain g183)
    · intro _; have e : (members 4260381).erase 4=members 4260365 := by decide +kernel
      change Safe ((members 4260381).erase (4 : V))
      rw [e]; exact s193
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260381).erase 9=members 4259869 := by decide +kernel
      change Safe ((members 4260381).erase (9 : V))
      rw [e]; exact (plain g197)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260381).erase 16=members 4194845 := by decide +kernel
      change Safe ((members 4260381).erase (16 : V))
      rw [e]; exact (plain g202)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4260381).erase 22=members 66077 := by decide +kernel
      change Safe ((members 4260381).erase (22 : V))
      rw [e]; exact (plain g204)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g206 : Good G 4 (members 4195869) := pivotRow G members 4 4195869 286720 4194817 286720 [(13,411683),(14,307778),(18,1073539)] 3 4195861 (by decide +kernel) g184
theorem g207 : Good G 4 (members 67101) := pivotRow G members 4 67101 286720 66049 286720 [(13,411683),(14,307778),(18,1073539)] 3 67093 (by decide +kernel) g185
theorem s208 : Safe (members 4261405) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 4261405=Ex4261405d0.z := by decide +kernel
    have fee := Ex4261405d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro _; have e : (members 4261405).erase 0=members 4261404 := by decide +kernel
      change Safe ((members 4261405).erase (0 : V))
      rw [e]; exact s153
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261405).erase 2=members 4261401 := by decide +kernel
      change Safe ((members 4261405).erase (2 : V))
      rw [e]; exact s175
    · intro _; have e : (members 4261405).erase 3=members 4261397 := by decide +kernel
      change Safe ((members 4261405).erase (3 : V))
      rw [e]; exact s186
    · intro _; have e : (members 4261405).erase 4=members 4261389 := by decide +kernel
      change Safe ((members 4261405).erase (4 : V))
      rw [e]; exact s196
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261405).erase 9=members 4260893 := by decide +kernel
      change Safe ((members 4261405).erase (9 : V))
      rw [e]; exact s200
    · intro _; have e : (members 4261405).erase 10=members 4260381 := by decide +kernel
      change Safe ((members 4261405).erase (10 : V))
      rw [e]; exact s205
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261405).erase 16=members 4195869 := by decide +kernel
      change Safe ((members 4261405).erase (16 : V))
      rw [e]; exact (plain g206)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 4261405).erase 22=members 67101 := by decide +kernel
      change Safe ((members 4261405).erase (22 : V))
      rw [e]; exact (plain g207)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g209 : Good G 4 (members 4269585) := directRow G members 4 4269585 2621472 4194304 2621472 [(5,2658318),(19,2244898),(21,9175138)] (by decide +kernel)
theorem g210 : Good G 4 (members 4276737) := directRow G members 4 4276737 64 4194817 64 [(6,138555)] (by decide +kernel)
theorem g211 : Good G 4 (members 4284929) := pivotRow G members 4 4284929 40 4194817 40 [(3,268919),(5,40782)] 13 4276737 (by decide +kernel) g210
theorem g212 : Good G 4 (members 4285953) := pivotRow G members 4 4285953 3145736 4259840 3145736 [(3,3407894),(20,2232634),(21,1083726)] 10 4284929 (by decide +kernel) g211
theorem g213 : Good G 4 (members 4522497) := directRow G members 4 4522497 128 66049 128 [(7,40782)] (by decide +kernel)
theorem g214 : Good G 4 (members 4538881) := pivotRow G members 4 4538881 72 4194817 72 [(3,14291),(6,138555)] 14 4522497 (by decide +kernel) g213
theorem g215 : Good G 4 (members 4547073) := pivotRow G members 4 4547073 2088 513 2080 [(5,40782),(11,529647)] 13 4538881 (by decide +kernel) g214
theorem g216 : Good G 4 (members 4785153) := directRow G members 4 4785153 256 4195329 256 [(8,268919)] (by decide +kernel)
theorem g217 : Good G 4 (members 4801537) := pivotRow G members 4 4801537 80 4195329 80 [(4,40782),(6,138555)] 14 4785153 (by decide +kernel) g216
theorem g218 : Good G 4 (members 4809729) := pivotRow G members 4 4809729 2056 66561 2056 [(3,268919),(11,2102206)] 13 4801537 (by decide +kernel) g217
theorem g219 : Good G 4 (members 4940801) := pivotRow G members 4 4940801 196 525313 196 [(2,8392442),(6,2102206),(7,40782)] 17 4809729 (by decide +kernel) g218
theorem g220 : Good G 4 (members 5849089) := directRow G members 4 5849089 4096 589825 4096 [(12,8392442)] (by decide +kernel)
theorem g221 : Good G 4 (members 6111233) := pivotRow G members 4 6111233 264 5242881 264 [(3,14291),(8,8392442)] 18 5849089 (by decide +kernel) g220
theorem g222 : Good G 4 (members 6242305) := pivotRow G members 4 6242305 192 1572865 192 [(6,2102206),(7,40782)] 17 6111233 (by decide +kernel) g221
theorem g223 : Good G 4 (members 6250497) := pivotRow G members 4 6250497 2088 131073 2080 [(5,40782),(11,2102206)] 13 6242305 (by decide +kernel) g222
theorem g224 : Good G 4 (members 3686402) := directRow G members 4 3686402 16 3145730 16 [(4,40782)] (by decide +kernel)
theorem g225 : Good G 4 (members 3948546) := pivotRow G members 4 3948546 1032 524290 8 [(3,14291)] 18 3686402 (by decide +kernel) g224
theorem g226 : Good G 4 (members 3981314) := pivotRow G members 4 3981314 49 262146 33 [(0,8392442),(5,14291)] 15 3948546 (by decide +kernel) g225
theorem g227 : Good G 4 (members 4112386) := pivotRow G members 4 4112386 192 1572866 192 [(6,73373),(7,4196221)] 17 3981314 (by decide +kernel) g226
theorem g228 : Good G 4 (members 4120578) := pivotRow G members 4 4120578 2088 131074 2080 [(5,73373),(11,4196221)] 13 4112386 (by decide +kernel) g227
theorem g229 : Good G 4 (members 12509186) := pivotRow G members 4 12509186 4357 2 4352 [(8,73373),(12,4196221)] 23 4120578 (by decide +kernel) g228
theorem g230 : Good G 4 (members 3981312) := directRow G members 4 3981312 1040 0 0 [] (by decide +kernel)
theorem g231 : Good G 4 (members 12369920) := pivotRow G members 4 12369920 257 1064960 256 [(8,73373)] 23 3981312 (by decide +kernel) g230
theorem g232 : Good G 4 (members 12500992) := pivotRow G members 4 12500992 192 9961472 192 [(6,73373),(7,4196221)] 17 12369920 (by decide +kernel) g231
theorem g233 : Good G 4 (members 16695296) := pivotRow G members 4 16695296 6272 0 2048 [(11,14291)] 22 12500992 (by decide +kernel) g232
theorem g234 : Good G 4 (members 16760832) := pivotRow G members 4 16760832 352 4194304 32 [(5,14291)] 16 16695296 (by decide +kernel) g233
theorem g235 : Good G 4 (members 4071424) := directRow G members 4 4071424 2048 1441792 2048 [(11,4196221)] (by decide +kernel)
theorem g236 : Good G 4 (members 12460032) := pivotRow G members 4 12460032 260 3145728 256 [(8,73373)] 23 4071424 (by decide +kernel) g235
theorem g237 : Good G 4 (members 12492800) := pivotRow G members 4 12492800 160 11010048 160 [(5,73373),(7,4196221)] 15 12460032 (by decide +kernel) g236
theorem g238 : Good G 4 (members 16687104) := pivotRow G members 4 16687104 6272 0 4096 [(12,20391)] 22 12492800 (by decide +kernel) g237
theorem g239 : Good G 4 (members 16752640) := pivotRow G members 4 16752640 352 4194304 64 [(6,20391)] 16 16687104 (by decide +kernel) g238
theorem g240 : Good G 4 (members 1990656) := directRow G members 4 1990656 520 0 0 [] (by decide +kernel)
theorem g241 : Good G 4 (members 10379264) := pivotRow G members 4 10379264 260 1064960 256 [(8,73373)] 23 1990656 (by decide +kernel) g240
theorem g242 : Good G 4 (members 12476416) := pivotRow G members 4 12476416 2112 9699328 2112 [(6,73373),(11,4196221)] 21 10379264 (by decide +kernel) g241
theorem g243 : Good G 4 (members 16670720) := pivotRow G members 4 16670720 6272 0 128 [(7,40782)] 22 12476416 (by decide +kernel) g242
theorem g244 : Good G 4 (members 16736256) := pivotRow G members 4 16736256 352 4194304 32 [(5,40782)] 16 16670720 (by decide +kernel) g243
theorem g245 : Good G 4 (members 12509184) := pivotRow G members 4 12509184 161 540672 160 [(5,73373),(7,4196221)] 15 12476416 (by decide +kernel) g242
theorem g246 : Good G 4 (members 16703488) := pivotRow G members 4 16703488 6272 0 0 [] 22 12509184 (by decide +kernel) g245
theorem g247 : Good G 4 (members 12378112) := pivotRow G members 4 12378112 2080 8667136 2080 [(5,73373),(11,4196221)] 13 12369920 (by decide +kernel) g231
theorem g248 : Good G 4 (members 16572416) := pivotRow G members 4 16572416 6272 0 128 [(7,138555)] 22 12378112 (by decide +kernel) g247
theorem g249 : Good G 4 (members 16637952) := pivotRow G members 4 16637952 352 4194304 64 [(6,138555)] 16 16572416 (by decide +kernel) g248
theorem g250 : Good G 4 (members 10141696) := directRow G members 4 10141696 4096 688128 4096 [(12,4196221)] (by decide +kernel)
theorem g251 : Good G 4 (members 12238848) := pivotRow G members 4 12238848 65 1572864 64 [(6,73373)] 21 10141696 (by decide +kernel) g250
theorem g252 : Good G 4 (members 12247040) := pivotRow G members 4 12247040 2080 8536064 2080 [(5,73373),(11,4196221)] 13 12238848 (by decide +kernel) g251
theorem g253 : Good G 4 (members 16441344) := pivotRow G members 4 16441344 6272 0 128 [(7,268919)] 22 12247040 (by decide +kernel) g252
theorem g254 : Good G 4 (members 16506880) := pivotRow G members 4 16506880 352 4194304 256 [(8,268919)] 16 16441344 (by decide +kernel) g253
theorem g255 : Good G 4 (members 11821056) := directRow G members 4 11821056 4096 2367488 4096 [(12,4196221)] (by decide +kernel)
theorem g256 : Good G 4 (members 11952128) := pivotRow G members 4 11952128 68 1310720 64 [(6,73373)] 17 11821056 (by decide +kernel) g255
theorem g257 : Good G 4 (members 11984896) := pivotRow G members 4 11984896 160 10502144 160 [(5,73373),(7,4196221)] 15 11952128 (by decide +kernel) g256
theorem g258 : Good G 4 (members 16179200) := pivotRow G members 4 16179200 6272 0 2048 [(11,529647)] 22 11984896 (by decide +kernel) g257
theorem g259 : Good G 4 (members 16244736) := pivotRow G members 4 16244736 352 4194304 256 [(8,529647)] 16 16179200 (by decide +kernel) g258
theorem g260 : Good G 4 (members 2940928) := directRow G members 4 2940928 2048 311296 2048 [(11,4196221)] (by decide +kernel)
theorem g261 : Good G 4 (members 11329536) := pivotRow G members 4 11329536 257 24576 256 [(8,73373)] 23 2940928 (by decide +kernel) g260
theorem g262 : Good G 4 (members 11460608) := pivotRow G members 4 11460608 192 8921088 192 [(6,73373),(7,4196221)] 17 11329536 (by decide +kernel) g261
theorem g263 : Good G 4 (members 15654912) := pivotRow G members 4 15654912 6272 0 4096 [(12,1051103)] 22 11460608 (by decide +kernel) g262
theorem g264 : Good G 4 (members 15720448) := pivotRow G members 4 15720448 352 4194304 32 [(5,1051103)] 16 15654912 (by decide +kernel) g263
theorem g265 : Good G 4 (members 10412032) := pivotRow G members 4 10412032 160 8929280 160 [(5,73373),(7,4196221)] 15 10379264 (by decide +kernel) g241
theorem g266 : Good G 4 (members 14606336) := pivotRow G members 4 14606336 6272 0 2048 [(11,2102206)] 22 10412032 (by decide +kernel) g265
theorem g267 : Good G 4 (members 14671872) := pivotRow G members 4 14671872 352 4194304 64 [(6,2102206)] 16 14606336 (by decide +kernel) g266
theorem g268 : Good G 4 (members 12574720) := pivotRow G members 4 12574720 352 0 0 [] 16 12509184 (by decide +kernel) g245
theorem g269 : Good G 4 (members 4087808) := pivotRow G members 4 4087808 72 1572864 64 [(6,73373)] 14 4071424 (by decide +kernel) g235
theorem g270 : Good G 4 (members 4120576) := pivotRow G members 4 4120576 160 2637824 160 [(5,73373),(7,4196221)] 15 4087808 (by decide +kernel) g269
theorem g271 : Good G 4 (members 8314880) := pivotRow G members 4 8314880 6272 0 4096 [(12,8392442)] 22 4120576 (by decide +kernel) g270
theorem g272 : Good G 4 (members 8380416) := pivotRow G members 4 8380416 352 4194304 256 [(8,8392442)] 16 8314880 (by decide +kernel) g271
theorem s273 : Safe (members 16769024) := by
  apply branch
  · intro D live sem zero small eq
    have e : members 16769024=Ex16769024d0.z := by decide +kernel
    have fee := Ex16769024d0.floor Budget9792.regular live sem zero (eq.trans e)
    omega
  · intro v
    fin_cases v
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have e : (members 16769024).erase 13=members 16760832 := by decide +kernel
      change Safe ((members 16769024).erase (13 : V))
      rw [e]; exact (plain g234)
    · intro _; have e : (members 16769024).erase 14=members 16752640 := by decide +kernel
      change Safe ((members 16769024).erase (14 : V))
      rw [e]; exact (plain g239)
    · intro _; have e : (members 16769024).erase 15=members 16736256 := by decide +kernel
      change Safe ((members 16769024).erase (15 : V))
      rw [e]; exact (plain g244)
    · intro _; have e : (members 16769024).erase 16=members 16703488 := by decide +kernel
      change Safe ((members 16769024).erase (16 : V))
      rw [e]; exact (plain g246)
    · intro _; have e : (members 16769024).erase 17=members 16637952 := by decide +kernel
      change Safe ((members 16769024).erase (17 : V))
      rw [e]; exact (plain g249)
    · intro _; have e : (members 16769024).erase 18=members 16506880 := by decide +kernel
      change Safe ((members 16769024).erase (18 : V))
      rw [e]; exact (plain g254)
    · intro _; have e : (members 16769024).erase 19=members 16244736 := by decide +kernel
      change Safe ((members 16769024).erase (19 : V))
      rw [e]; exact (plain g259)
    · intro _; have e : (members 16769024).erase 20=members 15720448 := by decide +kernel
      change Safe ((members 16769024).erase (20 : V))
      rw [e]; exact (plain g264)
    · intro _; have e : (members 16769024).erase 21=members 14671872 := by decide +kernel
      change Safe ((members 16769024).erase (21 : V))
      rw [e]; exact (plain g267)
    · intro _; have e : (members 16769024).erase 22=members 12574720 := by decide +kernel
      change Safe ((members 16769024).erase (22 : V))
      rw [e]; exact (plain g268)
    · intro _; have e : (members 16769024).erase 23=members 8380416 := by decide +kernel
      change Safe ((members 16769024).erase (23 : V))
      rw [e]; exact (plain g272)
theorem allRoots (r : R) : Safe (zone r) := by
  fin_cases r
  · exact s68
  · exact (plain g72)
  · exact (plain g75)
  · exact (plain g77)
  · exact (plain g79)
  · exact (plain g83)
  · exact (plain g85)
  · exact (plain g87)
  · exact (plain g88)
  · exact (plain g91)
  · exact (plain g93)
  · exact (plain g96)
  · exact s103
  · exact (plain g106)
  · exact (plain g107)
  · exact (plain g108)
  · exact (plain g111)
  · exact (plain g114)
  · exact (plain g117)
  · exact (plain g121)
  · exact (plain g125)
  · exact (plain g128)
  · exact s208
  · exact (plain g209)
  · exact (plain g212)
  · exact (plain g215)
  · exact (plain g219)
  · exact (plain g223)
  · exact (plain g229)
  · exact s273

theorem reduce {D : Dag} (h : StrictLive 24 D) (hc : sem_Comp 24 G D) (small : D.length≤42) :
    ∃ Q : Dag, StrictLive 24 Q ∧ sem_Comp 24 G Q ∧ Q.length = D.length ∧
      Bzero 24 Q=0 ∧ Exceptional (ineligSet 24 Q) := by
  classical
  have ind : ∀ i∈ineligSet 24 D,∀ j∈ineligSet 24 D,¬G i j := by
    intro i hi j hj ed
    rcases sem_elig_cover Budget9792.regular h hc ed with a|b
    · exact sem_mem_inelig.mp hi a
    · exact sem_mem_inelig.mp hj b
  have lower := Budget9792.core Budget9792.regular h hc ind
  have base : Bzero 24 D=0 := by omega
  obtain ⟨r,e,valid,sub⟩ := envelope ind
  have hrel : sem_Comp 24 G (relabel e D) := by
    intro x
    rw [relabel_out e h.1 h.2.2 x, hc]
    unfold sem_Edge
    constructor
    · rintro ⟨u,v,huv,hu,hv⟩
      exact ⟨e u,e v,(valid.adj u v).mpr huv,hu,hv⟩
    · rintro ⟨u,v,huv,hu,hv⟩
      exact ⟨e.symm u,e.symm v,(valid.adj _ _).mp (by simpa using huv),
        by simpa using hu,by simpa using hv⟩
  have inc : ineligSet 24 (relabel e D) ⊆ zone r := by
    rw [relabel_ineligSet e h.1]
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact sub i hi

  have eqLen : (relabel e D).length=D.length := by simp only [relabel_length]
  have zero : Bzero 24 (relabel e D)=0 := by rw [relabel_Bzero e h.1,base]
  exact ⟨relabel e D,relabel_strictLive e h,hrel,eqLen,zero,
    allRoots r _ (relabel_strictLive e h) hrel zero (by omega) inc⟩
end Root9792

namespace PEqualNP.Outside.L_meta_9792.GeneralPanel
open PEqualNP.Outside.L_meta_971_aux
namespace Minor20
abbrev V := Fin 20
def neighbors : Array Nat := #[659456,270336,540672,36864,77824,155648,282624,565248,114688,196608,425984,851968,89,178,356,1416,2832,1569,3138,2181]
def adj (i j : V) : Prop := neighbors[i.val]!.testBit j.val = true
instance (i j : V) : Decidable (adj i j) := by unfold adj; infer_instance
def mems (z : Nat) : Finset V := Finset.univ.filter (fun i=>z.testBit i.val)
theorem graph : sem_Gr adj := by unfold sem_Gr; decide +kernel
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem row0 : Good adj 6 (mems 2799) := directRow adj mems 6 2799 528384 546 4096 [(12,573970)] (by decide +kernel)
theorem row1 : Good adj 6 (mems 3823) := pivotRow adj mems 6 3823 393216 140 0 [] 10 2799 (by decide +kernel) row0
theorem row2 : Good adj 6 (mems 4079) := pivotRow adj mems 6 4079 114688 3 65536 [(16,704530)] 8 3823 (by decide +kernel) row1
theorem row3 : Good adj 6 (mems 4095) := pivotRow adj mems 6 4095 77824 1028 0 [] 4 4079 (by decide +kernel) row2
theorem row4 : Good adj 6 (mems 8102) := directRow adj mems 6 8102 24576 7680 24576 [(13,311825),(14,565824)] (by decide +kernel)
theorem row5 : Good adj 6 (mems 12109) := directRow adj mems 6 12109 20480 11776 20480 [(12,182290),(14,561698)] (by decide +kernel)
theorem row6 : Good adj 6 (mems 16132) := directRow adj mems 6 16132 65536 13316 65536 [(16,409752)] (by decide +kernel)
theorem row7 : Good adj 6 (mems 20123) := directRow adj mems 6 20123 12288 19968 12288 [(12,174148),(13,299556)] (by decide +kernel)
theorem row8 : Good adj 6 (mems 24194) := directRow adj mems 6 24194 262144 21120 262144 [(18,106565)] (by decide +kernel)
theorem row9 : Good adj 6 (mems 28169) := directRow adj mems 6 28169 131072 26632 131072 [(17,102438)] (by decide +kernel)
theorem row10 : Good adj 6 (mems 32256) := directRow adj mems 6 32256 0 32256 0 [] (by decide +kernel)
theorem row11 : Good adj 6 (mems 35447) := directRow adj mems 6 35447 12288 35332 12288 [(12,157704),(13,283264)] (by decide +kernel)
theorem row12 : Good adj 6 (mems 39462) := directRow adj mems 6 39462 8192 39428 8192 [(13,279193)] (by decide +kernel)
theorem row13 : Good adj 6 (mems 43589) := directRow adj mems 6 43589 524288 41536 524288 [(19,87170)] (by decide +kernel)
theorem row14 : Good adj 6 (mems 47620) := directRow adj mems 6 47620 0 47620 0 [] (by decide +kernel)
theorem row15 : Good adj 6 (mems 51731) := directRow adj mems 6 51731 65536 49155 65536 [(16,397700)] (by decide +kernel)
theorem row16 : Good adj 6 (mems 55810) := directRow adj mems 6 55810 0 55810 0 [] (by decide +kernel)
theorem row17 : Good adj 6 (mems 59905) := directRow adj mems 6 59905 0 59905 0 [] (by decide +kernel)
theorem row18 : Good adj 6 (mems 64000) := directRow adj mems 6 64000 0 64000 0 [] (by decide +kernel)
theorem row19 : Good adj 6 (mems 66799) := directRow adj mems 6 66799 20480 66690 20480 [(12,182290),(14,538368)] (by decide +kernel)
theorem row20 : Good adj 6 (mems 70822) := directRow adj mems 6 70822 8192 70660 8192 [(13,311825)] (by decide +kernel)
theorem row21 : Good adj 6 (mems 74829) := directRow adj mems 6 74829 4096 74756 4096 [(12,182290)] (by decide +kernel)
theorem row22 : Good adj 6 (mems 78852) := directRow adj mems 6 78852 0 78852 0 [] (by decide +kernel)
theorem row23 : Good adj 6 (mems 83083) := directRow adj mems 6 83083 32768 81923 32768 [(15,145668)] (by decide +kernel)
theorem row24 : Good adj 6 (mems 87170) := directRow adj mems 6 87170 0 87170 0 [] (by decide +kernel)
theorem row25 : Good adj 6 (mems 91145) := directRow adj mems 6 91145 0 91145 0 [] (by decide +kernel)
theorem row26 : Good adj 6 (mems 98407) := directRow adj mems 6 98407 16384 98307 16384 [(14,538368)] (by decide +kernel)
theorem row27 : Good adj 6 (mems 102438) := directRow adj mems 6 102438 0 102438 0 [] (by decide +kernel)
theorem row28 : Good adj 6 (mems 106565) := directRow adj mems 6 106565 0 106565 0 [] (by decide +kernel)
theorem row29 : Good adj 6 (mems 114691) := directRow adj mems 6 114691 0 114691 0 [] (by decide +kernel)
theorem row30 : Good adj 6 (mems 133598) := directRow adj mems 6 133598 12288 133380 12288 [(12,59905),(13,299556)] (by decide +kernel)
theorem row31 : Good adj 6 (mems 137606) := directRow adj mems 6 137606 524288 135426 524288 [(19,91145)] (by decide +kernel)
theorem row32 : Good adj 6 (mems 141644) := directRow adj mems 6 141644 16384 141320 16384 [(14,561698)] (by decide +kernel)
theorem row33 : Good adj 6 (mems 145668) := directRow adj mems 6 145668 0 145668 0 [] (by decide +kernel)
theorem row34 : Good adj 6 (mems 149658) := directRow adj mems 6 149658 8192 149512 8192 [(13,299556)] (by decide +kernel)
theorem row35 : Good adj 6 (mems 153730) := directRow adj mems 6 153730 0 153730 0 [] (by decide +kernel)
theorem row36 : Good adj 6 (mems 157704) := directRow adj mems 6 157704 0 157704 0 [] (by decide +kernel)
theorem row37 : Good adj 6 (mems 165974) := directRow adj mems 6 165974 262144 163860 262144 [(18,78852)] (by decide +kernel)
theorem row38 : Good adj 6 (mems 169990) := directRow adj mems 6 169990 0 169990 0 [] (by decide +kernel)
theorem row39 : Good adj 6 (mems 174148) := directRow adj mems 6 174148 0 174148 0 [] (by decide +kernel)
theorem row40 : Good adj 6 (mems 178180) := directRow adj mems 6 178180 0 178180 0 [] (by decide +kernel)
theorem row41 : Good adj 6 (mems 182290) := directRow adj mems 6 182290 0 182290 0 [] (by decide +kernel)
theorem row42 : Good adj 6 (mems 186370) := directRow adj mems 6 186370 0 186370 0 [] (by decide +kernel)
theorem row43 : Good adj 6 (mems 194560) := directRow adj mems 6 194560 0 194560 0 [] (by decide +kernel)
theorem row44 : Good adj 6 (mems 196814) := directRow adj mems 6 196814 4096 196742 4096 [(12,51731)] (by decide +kernel)
theorem row45 : Good adj 6 (mems 200838) := directRow adj mems 6 200838 0 200838 0 [] (by decide +kernel)
theorem row46 : Good adj 6 (mems 204876) := directRow adj mems 6 204876 0 204876 0 [] (by decide +kernel)
theorem row47 : Good adj 6 (mems 213130) := directRow adj mems 6 213130 0 213130 0 [] (by decide +kernel)
theorem row48 : Good adj 6 (mems 217218) := directRow adj mems 6 217218 0 217218 0 [] (by decide +kernel)
theorem row49 : Good adj 6 (mems 229446) := directRow adj mems 6 229446 0 229446 0 [] (by decide +kernel)
theorem row50 : Good adj 6 (mems 233478) := directRow adj mems 6 233478 0 233478 0 [] (by decide +kernel)
theorem row51 : Good adj 6 (mems 237636) := directRow adj mems 6 237636 0 237636 0 [] (by decide +kernel)
theorem row52 : Good adj 6 (mems 263101) := directRow adj mems 6 263101 12288 262916 12288 [(12,174148),(13,55810)] (by decide +kernel)
theorem row53 : Good adj 6 (mems 267172) := directRow adj mems 6 267172 16384 266880 16384 [(14,565824)] (by decide +kernel)
theorem row54 : Good adj 6 (mems 271117) := directRow adj mems 6 271117 4096 271108 4096 [(12,165974)] (by decide +kernel)
theorem row55 : Good adj 6 (mems 275204) := directRow adj mems 6 275204 0 275204 0 [] (by decide +kernel)
theorem row56 : Good adj 6 (mems 279193) := directRow adj mems 6 279193 4096 279168 4096 [(12,174148)] (by decide +kernel)
theorem row57 : Good adj 6 (mems 283264) := directRow adj mems 6 283264 0 283264 0 [] (by decide +kernel)
theorem row58 : Good adj 6 (mems 287241) := directRow adj mems 6 287241 0 287241 0 [] (by decide +kernel)
theorem row59 : Good adj 6 (mems 295477) := directRow adj mems 6 295477 131072 294932 131072 [(17,78852)] (by decide +kernel)
theorem row60 : Good adj 6 (mems 299556) := directRow adj mems 6 299556 0 299556 0 [] (by decide +kernel)
theorem row61 : Good adj 6 (mems 303621) := directRow adj mems 6 303621 0 303621 0 [] (by decide +kernel)
theorem row62 : Good adj 6 (mems 307716) := directRow adj mems 6 307716 0 307716 0 [] (by decide +kernel)
theorem row63 : Good adj 6 (mems 311825) := directRow adj mems 6 311825 0 311825 0 [] (by decide +kernel)
theorem row64 : Good adj 6 (mems 320001) := directRow adj mems 6 320001 0 320001 0 [] (by decide +kernel)
theorem row65 : Good adj 6 (mems 327853) := directRow adj mems 6 327853 524288 327720 524288 [(19,32256)] (by decide +kernel)
theorem row66 : Good adj 6 (mems 331940) := directRow adj mems 6 331940 0 331940 0 [] (by decide +kernel)
theorem row67 : Good adj 6 (mems 335885) := directRow adj mems 6 335885 0 335885 0 [] (by decide +kernel)
theorem row68 : Good adj 6 (mems 344201) := directRow adj mems 6 344201 0 344201 0 [] (by decide +kernel)
theorem row69 : Good adj 6 (mems 352265) := directRow adj mems 6 352265 0 352265 0 [] (by decide +kernel)
theorem row70 : Good adj 6 (mems 360485) := directRow adj mems 6 360485 0 360485 0 [] (by decide +kernel)
theorem row71 : Good adj 6 (mems 364580) := directRow adj mems 6 364580 0 364580 0 [] (by decide +kernel)
theorem row72 : Good adj 6 (mems 368645) := directRow adj mems 6 368645 0 368645 0 [] (by decide +kernel)
theorem row73 : Good adj 6 (mems 385025) := directRow adj mems 6 385025 0 385025 0 [] (by decide +kernel)
theorem row74 : Good adj 6 (mems 393628) := directRow adj mems 6 393628 32768 393236 32768 [(15,32256)] (by decide +kernel)
theorem row75 : Good adj 6 (mems 397700) := directRow adj mems 6 397700 0 397700 0 [] (by decide +kernel)
theorem row76 : Good adj 6 (mems 401676) := directRow adj mems 6 401676 0 401676 0 [] (by decide +kernel)
theorem row77 : Good adj 6 (mems 405764) := directRow adj mems 6 405764 0 405764 0 [] (by decide +kernel)
theorem row78 : Good adj 6 (mems 409752) := directRow adj mems 6 409752 0 409752 0 [] (by decide +kernel)
theorem row79 : Good adj 6 (mems 426004) := directRow adj mems 6 426004 0 426004 0 [] (by decide +kernel)
theorem row80 : Good adj 6 (mems 458892) := directRow adj mems 6 458892 0 458892 0 [] (by decide +kernel)
theorem row81 : Good adj 6 (mems 462980) := directRow adj mems 6 462980 0 462980 0 [] (by decide +kernel)
theorem row82 : Good adj 6 (mems 466956) := directRow adj mems 6 466956 0 466956 0 [] (by decide +kernel)
theorem row83 : Good adj 6 (mems 475272) := directRow adj mems 6 475272 0 475272 0 [] (by decide +kernel)
theorem row84 : Good adj 6 (mems 479360) := directRow adj mems 6 479360 0 479360 0 [] (by decide +kernel)
theorem row85 : Good adj 6 (mems 503812) := directRow adj mems 6 503812 16 425988 0 [] (by decide +kernel)
theorem row86 : Good adj 6 (mems 526202) := directRow adj mems 6 526202 12288 526080 12288 [(12,59905),(13,283264)] (by decide +kernel)
theorem row87 : Good adj 6 (mems 530210) := directRow adj mems 6 530210 131072 528642 131072 [(17,106565)] (by decide +kernel)
theorem row88 : Good adj 6 (mems 534344) := directRow adj mems 6 534344 32768 533056 32768 [(15,153730)] (by decide +kernel)
theorem row89 : Good adj 6 (mems 538368) := directRow adj mems 6 538368 0 538368 0 [] (by decide +kernel)
theorem row90 : Good adj 6 (mems 542234) := directRow adj mems 6 542234 4096 542210 4096 [(12,43589)] (by decide +kernel)
theorem row91 : Good adj 6 (mems 546306) := directRow adj mems 6 546306 0 546306 0 [] (by decide +kernel)
theorem row92 : Good adj 6 (mems 550408) := directRow adj mems 6 550408 0 550408 0 [] (by decide +kernel)
theorem row93 : Good adj 6 (mems 554496) := directRow adj mems 6 554496 0 554496 0 [] (by decide +kernel)
theorem row94 : Good adj 6 (mems 557682) := directRow adj mems 6 557682 8192 557632 8192 [(13,283264)] (by decide +kernel)
theorem row95 : Good adj 6 (mems 561698) := directRow adj mems 6 561698 0 561698 0 [] (by decide +kernel)
theorem row96 : Good adj 6 (mems 565824) := directRow adj mems 6 565824 0 565824 0 [] (by decide +kernel)
theorem row97 : Good adj 6 (mems 573970) := directRow adj mems 6 573970 0 573970 0 [] (by decide +kernel)
theorem row98 : Good adj 6 (mems 578050) := directRow adj mems 6 578050 0 578050 0 [] (by decide +kernel)
theorem row99 : Good adj 6 (mems 590954) := directRow adj mems 6 590954 262144 589864 262144 [(18,47620)] (by decide +kernel)
theorem row100 : Good adj 6 (mems 594978) := directRow adj mems 6 594978 0 594978 0 [] (by decide +kernel)
theorem row101 : Good adj 6 (mems 599112) := directRow adj mems 6 599112 0 599112 0 [] (by decide +kernel)
theorem row102 : Good adj 6 (mems 607242) := directRow adj mems 6 607242 0 607242 0 [] (by decide +kernel)
theorem row103 : Good adj 6 (mems 611330) := directRow adj mems 6 611330 0 611330 0 [] (by decide +kernel)
theorem row104 : Good adj 6 (mems 615432) := directRow adj mems 6 615432 0 615432 0 [] (by decide +kernel)
theorem row105 : Good adj 6 (mems 619520) := directRow adj mems 6 619520 0 619520 0 [] (by decide +kernel)
theorem row106 : Good adj 6 (mems 622690) := directRow adj mems 6 622690 0 622690 0 [] (by decide +kernel)
theorem row107 : Good adj 6 (mems 626722) := directRow adj mems 6 626722 0 626722 0 [] (by decide +kernel)
theorem row108 : Good adj 6 (mems 655706) := directRow adj mems 6 655706 4096 655618 4096 [(12,59905)] (by decide +kernel)
theorem row109 : Good adj 6 (mems 659714) := directRow adj mems 6 659714 0 659714 0 [] (by decide +kernel)
theorem row110 : Good adj 6 (mems 663880) := directRow adj mems 6 663880 0 663880 0 [] (by decide +kernel)
theorem row111 : Good adj 6 (mems 671770) := directRow adj mems 6 671770 0 671770 0 [] (by decide +kernel)
theorem row112 : Good adj 6 (mems 688210) := directRow adj mems 6 688210 0 688210 0 [] (by decide +kernel)
theorem row113 : Good adj 6 (mems 704530) := directRow adj mems 6 704530 0 704530 0 [] (by decide +kernel)
theorem row114 : Good adj 6 (mems 720970) := directRow adj mems 6 720970 0 720970 0 [] (by decide +kernel)
theorem row115 : Good adj 6 (mems 729160) := directRow adj mems 6 729160 0 729160 0 [] (by decide +kernel)
theorem row116 : Good adj 6 (mems 737290) := directRow adj mems 6 737290 0 737290 0 [] (by decide +kernel)
theorem row117 : Good adj 6 (mems 753730) := directRow adj mems 6 753730 0 753730 0 [] (by decide +kernel)
theorem row118 : Good adj 6 (mems 761920) := directRow adj mems 6 761920 0 761920 0 [] (by decide +kernel)
theorem row119 : Good adj 6 (mems 774146) := directRow adj mems 6 774146 1 114690 0 [] (by decide +kernel)
theorem row120 : Good adj 6 (mems 787256) := directRow adj mems 6 787256 65536 786472 65536 [(16,153730)] (by decide +kernel)
theorem row121 : Good adj 6 (mems 791328) := directRow adj mems 6 791328 0 791328 0 [] (by decide +kernel)
theorem row122 : Good adj 6 (mems 795400) := directRow adj mems 6 795400 0 795400 0 [] (by decide +kernel)
theorem row123 : Good adj 6 (mems 799488) := directRow adj mems 6 799488 0 799488 0 [] (by decide +kernel)
theorem row124 : Good adj 6 (mems 803352) := directRow adj mems 6 803352 0 803352 0 [] (by decide +kernel)
theorem row125 : Good adj 6 (mems 811528) := directRow adj mems 6 811528 0 811528 0 [] (by decide +kernel)
theorem row126 : Good adj 6 (mems 819760) := directRow adj mems 6 819760 0 819760 0 [] (by decide +kernel)
theorem row127 : Good adj 6 (mems 823840) := directRow adj mems 6 823840 0 823840 0 [] (by decide +kernel)
theorem row128 : Good adj 6 (mems 836112) := directRow adj mems 6 836112 0 836112 0 [] (by decide +kernel)
theorem row129 : Good adj 6 (mems 848384) := directRow adj mems 6 848384 64 565760 0 [] (by decide +kernel)
theorem row130 : Good adj 6 (mems 852008) := directRow adj mems 6 852008 0 852008 0 [] (by decide +kernel)
theorem row131 : Good adj 6 (mems 888864) := directRow adj mems 6 888864 0 888864 0 [] (by decide +kernel)
theorem row132 : Good adj 6 (mems 917784) := directRow adj mems 6 917784 0 917784 0 [] (by decide +kernel)
theorem row133 : Good adj 6 (mems 925960) := directRow adj mems 6 925960 0 925960 0 [] (by decide +kernel)
theorem row134 : Good adj 6 (mems 930048) := directRow adj mems 6 930048 0 930048 0 [] (by decide +kernel)
theorem row135 : Good adj 6 (mems 933912) := directRow adj mems 6 933912 0 933912 0 [] (by decide +kernel)
theorem row136 : Good adj 6 (mems 966672) := directRow adj mems 6 966672 0 966672 0 [] (by decide +kernel)
theorem row137 : Good adj 6 (mems 1007624) := directRow adj mems 6 1007624 32 851976 0 [] (by decide +kernel)
theorem row138 : Good adj 6 (mems 1040384) := directRow adj mems 6 1040384 32 884736 0 [] (by decide +kernel)
theorem row139 : Good adj 6 (mems 1044480) := pivotRow adj mems 6 1044480 17 311296 0 [] 12 1040384 (by decide +kernel) row138
def rootMasks : Array Nat := #[4095,8102,12109,16132,20123,24194,28169,32256,35447,39462,43589,47620,51731,55810,59905,64000,66799,70822,74829,78852,83083,87170,91145,98407,102438,106565,114691,133598,137606,141644,145668,149658,153730,157704,165974,169990,174148,178180,182290,186370,194560,196814,200838,204876,213130,217218,229446,233478,237636,263101,267172,271117,275204,279193,283264,287241,295477,299556,303621,307716,311825,320001,327853,331940,335885,344201,352265,360485,364580,368645,385025,393628,397700,401676,405764,409752,426004,458892,462980,466956,475272,479360,503812,526202,530210,534344,538368,542234,546306,550408,554496,557682,561698,565824,573970,578050,590954,594978,599112,607242,611330,615432,619520,622690,626722,655706,659714,663880,671770,688210,704530,720970,729160,737290,753730,761920,774146,787256,791328,795400,799488,803352,811528,819760,823840,836112,848384,852008,888864,917784,925960,930048,933912,966672,1007624,1044480]
def zone (i : Fin 136) := mems (rootMasks[i.val]!)
theorem everyRoot (i : Fin 136) : Good adj 6 (zone i) := by
  fin_cases i
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
  · exact row80
  · exact row81
  · exact row82
  · exact row83
  · exact row84
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
  · exact row90
  · exact row91
  · exact row92
  · exact row93
  · exact row94
  · exact row95
  · exact row96
  · exact row97
  · exact row98
  · exact row99
  · exact row100
  · exact row101
  · exact row102
  · exact row103
  · exact row104
  · exact row105
  · exact row106
  · exact row107
  · exact row108
  · exact row109
  · exact row110
  · exact row111
  · exact row112
  · exact row113
  · exact row114
  · exact row115
  · exact row116
  · exact row117
  · exact row118
  · exact row119
  · exact row120
  · exact row121
  · exact row122
  · exact row123
  · exact row124
  · exact row125
  · exact row126
  · exact row127
  · exact row128
  · exact row129
  · exact row130
  · exact row131
  · exact row132
  · exact row133
  · exact row134
  · exact row135
  · exact row136
  · exact row137
  · exact row139
def picks : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,102,23,24,25,82,26,116,70,135,27,28,29,30,31,32,33,40,34,35,36,37,38,39,40,40,41,42,43,82,44,45,134,135,46,47,48,82,116,116,135,135,49,50,51,52,53,54,55,126,56,57,58,59,60,126,61,126,62,63,64,82,65,81,66,135,67,68,69,82,70,135,70,135,71,72,73,74,75,81,134,135,76,82,82,82,133,135,135,135,77,78,79,82,80,81,134,135,82,82,82,82,135,135,135,135,83,84,85,86,87,88,89,90,91,92,93,126,94,95,126,126,96,97,98,102,99,100,101,102,103,104,115,135,116,116,135,135,105,106,107,131,108,116,134,135,109,116,115,135,110,116,135,135,111,116,112,135,113,116,134,135,114,116,115,135,116,116,135,135,117,118,119,120,121,126,122,126,123,124,126,126,125,126,126,126,127,128,134,135,134,135,134,135,128,128,135,135,135,135,135,135,129,131,130,131,132,135,134,135,133,135,135,135,133,135,135,135,134,135,134,135,134,135,134,135,135,135,135,135,135,135,135,135]

def pick (i : Fin 256) : Fin 136 := Fin.ofNat 136 (picks[i.val]!)
def ln (k : Fin 8) : V := ⟨12+k.val,by have := k.isLt; omega⟩
def legal (k : Fin 256) (v : V) : Prop :=
  if v.val<12 then ∀ i : Fin 8,k.val.testBit i.val=true → ¬adj v (ln i)
  else k.val.testBit (v.val-12)=true
instance (k : Fin 256) (v : V) : Decidable (legal k v) := by unfold legal; infer_instance
def code (I : Finset V) : Fin 256 :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 8=>decide (ln i ∈ I)))).toFin.cast (by simp)
theorem bit_code (I : Finset V) (i : Fin 8) : (code I).val.testBit i.val = decide (ln i ∈ I) := by
  change (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 8=>decide (ln j ∈ I)))).getLsbD i.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
theorem legal_mem {I : Finset V} (stable : ∀ u∈I,∀ v∈I,¬adj u v) {v : V} (hv : v∈I) :
    legal (code I) v := by
  unfold legal
  split_ifs with h
  · intro i on
    rw [bit_code] at on
    exact stable v hv _ (of_decide_eq_true on)
  · let j : Fin 8 := ⟨v.val-12,by have := v.isLt; omega⟩
    have eq : ln j=v := Fin.ext (by dsimp [ln,j]; omega)
    change (code I).val.testBit j.val = true
    rw [bit_code,decide_eq_true_eq,eq]
    exact hv
theorem covers0 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (0*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers1 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (1*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers2 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (2*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers3 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (3*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers4 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (4*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers5 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (5*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers6 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (6*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers7 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (7*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers8 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (8*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers9 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (9*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers10 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (10*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers11 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (11*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers12 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (12*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers13 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (13*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers14 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (14*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers15 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (15*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem cover (k : Fin 256) (v : V) : legal k v → v∈zone (pick k) := by
  let hi : Fin 16 := ⟨k.val/16,by have := k.isLt; omega⟩
  let lo : Fin 16 := ⟨k.val%16,by omega⟩
  have eq : Fin.ofNat 256 (hi.val*16+lo.val)=k := by
    apply Fin.ext
    change (k.val/16*16+k.val%16)%256=k.val
    have := k.isLt
    omega
  rw [←eq]
  generalize hi = i
  fin_cases i
  · exact covers0 lo v
  · exact covers1 lo v
  · exact covers2 lo v
  · exact covers3 lo v
  · exact covers4 lo v
  · exact covers5 lo v
  · exact covers6 lo v
  · exact covers7 lo v
  · exact covers8 lo v
  · exact covers9 lo v
  · exact covers10 lo v
  · exact covers11 lo v
  · exact covers12 lo v
  · exact covers13 lo v
  · exact covers14 lo v
  · exact covers15 lo v

theorem physical {D : Dag} (live : StrictLive 20 D) (sem : sem_Comp 20 adj D) :
    33 + Bzero 20 D ≤ D.length := by
  let I := ineligSet 20 D
  have stable : ∀ u∈I,∀ v∈I,¬adj u v := by
    intro u hu v hv h
    rcases sem_elig_cover graph live sem h with a|a
    · exact sem_mem_inelig.mp hu a
    · exact sem_mem_inelig.mp hv a
  have subset : I ⊆ zone (pick (code I)) := fun v hv=> cover _ _ (legal_mem stable hv)
  have p := panelBound graph live sem subset (everyRoot _)
  omega
theorem price0 : Good adj 5 (mems 1774) := directRow adj mems 5 1774 24576 1544 24576 [(13,311825),(14,538368)] (by decide +kernel)
theorem price1 : Good adj 5 (mems 1775) := pivotRow adj mems 5 1775 135168 134 4096 [(12,182290)] 0 1774 (by decide +kernel) price0
theorem price2 : Good adj 5 (mems 2031) := pivotRow adj mems 5 2031 114688 3 65536 [(16,182290)] 8 1775 (by decide +kernel) price1
theorem price3 : Good adj 5 (mems 2047) := pivotRow adj mems 5 2047 77824 1028 65536 [(16,178180)] 4 2031 (by decide +kernel) price2
theorem price4 : Good adj 5 (mems 2863) := directRow adj mems 5 2863 81920 11 81920 [(14,599112),(16,409752)] (by decide +kernel)
theorem price5 : Good adj 5 (mems 2991) := pivotRow adj mems 5 2991 532480 776 8192 [(13,803352)] 7 2863 (by decide +kernel) price4
theorem price6 : Good adj 5 (mems 3055) := pivotRow adj mems 5 3055 282624 640 266240 [(12,836112),(18,554496)] 6 2991 (by decide +kernel) price5
theorem price7 : Good adj 5 (mems 3071) := pivotRow adj mems 5 3071 77824 4 0 [] 4 3055 (by decide +kernel) price6
theorem price8 : Good adj 5 (mems 1263) := directRow adj mems 5 1263 20480 1154 20480 [(12,182290),(14,538368)] (by decide +kernel)
theorem price9 : Good adj 5 (mems 3311) := pivotRow adj mems 5 3311 786432 40 0 [] 11 1263 (by decide +kernel) price8
theorem price10 : Good adj 5 (mems 3567) := pivotRow adj mems 5 3567 114688 3 65536 [(16,311825)] 8 3311 (by decide +kernel) price9
theorem price11 : Good adj 5 (mems 3583) := pivotRow adj mems 5 3583 77824 1028 65536 [(16,307716)] 4 3567 (by decide +kernel) price10
theorem price12 : Good adj 5 (mems 2798) := directRow adj mems 5 2798 24576 2568 24576 [(13,311825),(14,538368)] (by decide +kernel)
theorem price13 : Good adj 5 (mems 2799) := pivotRow adj mems 5 2799 528384 546 4096 [(12,573970)] 0 2798 (by decide +kernel) price12
theorem price14 : Good adj 5 (mems 3823) := pivotRow adj mems 5 3823 425984 4 32768 [(15,405764)] 10 2799 (by decide +kernel) price13
theorem price15 : Good adj 5 (mems 3839) := pivotRow adj mems 5 3839 77824 1028 65536 [(16,405764)] 4 3823 (by decide +kernel) price14
theorem price16 : Good adj 5 (mems 3855) := directRow adj mems 5 3855 98304 7 98304 [(15,200838),(16,426004)] (by decide +kernel)
theorem price17 : Good adj 5 (mems 3887) := pivotRow adj mems 5 3887 147456 2058 16384 [(14,688210)] 5 3855 (by decide +kernel) price16
theorem price18 : Good adj 5 (mems 3903) := pivotRow adj mems 5 3903 77824 1028 12288 [(12,237636),(13,462980)] 4 3887 (by decide +kernel) price17
theorem price19 : Good adj 5 (mems 3967) := pivotRow adj mems 5 3967 282624 512 0 [] 6 3903 (by decide +kernel) price18
theorem price20 : Good adj 5 (mems 4031) := pivotRow adj mems 5 4031 565248 512 0 [] 7 3903 (by decide +kernel) price18
theorem price21 : Good adj 5 (mems 3022) := directRow adj mems 5 3022 49152 2562 49152 [(14,561698),(15,32256)] (by decide +kernel)
theorem price22 : Good adj 5 (mems 3023) := pivotRow adj mems 5 3023 528384 770 4096 [(12,573970)] 0 3022 (by decide +kernel) price21
theorem price23 : Good adj 5 (mems 4047) := pivotRow adj mems 5 4047 425984 4 131072 [(17,364580)] 10 3023 (by decide +kernel) price22
theorem price24 : Good adj 5 (mems 4063) := pivotRow adj mems 5 4063 77824 1028 8192 [(13,364580)] 4 4047 (by decide +kernel) price23
theorem price25 : Good adj 5 (mems 4079) := pivotRow adj mems 5 4079 114688 3 65536 [(16,704530)] 8 3823 (by decide +kernel) price14
theorem price26 : Good adj 5 (mems 1991) := directRow adj mems 5 1991 49152 515 49152 [(14,561698),(15,157704)] (by decide +kernel)
theorem price27 : Good adj 5 (mems 2007) := pivotRow adj mems 5 2007 12288 1796 12288 [(12,157704),(13,299556)] 4 1991 (by decide +kernel) price26
theorem price28 : Good adj 5 (mems 4055) := pivotRow adj mems 5 4055 851968 0 0 [] 11 2007 (by decide +kernel) price27
theorem price29 : Good adj 5 (mems 4087) := pivotRow adj mems 5 4087 155648 2048 0 [] 5 4055 (by decide +kernel) price28
theorem price30 : Good adj 5 (mems 2987) := directRow adj mems 5 2987 40960 2561 40960 [(13,311825),(15,32256)] (by decide +kernel)
theorem price31 : Good adj 5 (mems 3051) := pivotRow adj mems 5 3051 20480 2690 20480 [(12,182290),(14,47620)] 6 2987 (by decide +kernel) price30
theorem price32 : Good adj 5 (mems 4075) := pivotRow adj mems 5 4075 425984 0 0 [] 10 3051 (by decide +kernel) price31
theorem price33 : Good adj 5 (mems 4091) := pivotRow adj mems 5 4091 77824 1024 0 [] 4 4075 (by decide +kernel) price32
theorem price34 : Good adj 5 (mems 3772) := directRow adj mems 5 3772 40960 2564 40960 [(13,55810),(15,145668)] (by decide +kernel)
theorem price35 : Good adj 5 (mems 3773) := pivotRow adj mems 5 3773 655360 24 0 [] 0 3772 (by decide +kernel) price34
theorem price36 : Good adj 5 (mems 4029) := pivotRow adj mems 5 4029 114688 1 16384 [(14,753730)] 8 3773 (by decide +kernel) price35
theorem price37 : Good adj 5 (mems 4093) := pivotRow adj mems 5 4093 282624 640 262144 [(18,217218)] 6 4029 (by decide +kernel) price36
theorem price38 : Good adj 5 (mems 3742) := directRow adj mems 5 3742 40960 2564 40960 [(13,299556),(15,145668)] (by decide +kernel)
theorem price39 : Good adj 5 (mems 3806) := pivotRow adj mems 5 3806 266240 644 4096 [(12,303621)] 6 3742 (by decide +kernel) price38
theorem price40 : Good adj 5 (mems 4062) := pivotRow adj mems 5 4062 114688 2 16384 [(14,626722)] 8 3806 (by decide +kernel) price39
theorem price41 : Good adj 5 (mems 4094) := pivotRow adj mems 5 4094 155648 2056 131072 [(17,352265)] 5 4062 (by decide +kernel) price40
theorem price42 : Good adj 5 (mems 8070) := directRow adj mems 5 8070 98304 4102 98304 [(15,204876),(16,426004)] (by decide +kernel)
theorem price43 : Good adj 5 (mems 8102) := pivotRow adj mems 5 8102 24576 7680 24576 [(13,311825),(14,565824)] 5 8070 (by decide +kernel) price42
theorem price44 : Good adj 5 (mems 12045) := directRow adj mems 5 12045 98304 8197 98304 [(15,200838),(16,426004)] (by decide +kernel)
theorem price45 : Good adj 5 (mems 12109) := pivotRow adj mems 5 12109 20480 11776 20480 [(12,182290),(14,561698)] 6 12045 (by decide +kernel) price44
theorem price46 : Good adj 5 (mems 16132) := directRow adj mems 5 16132 65536 13316 65536 [(16,409752)] (by decide +kernel)
theorem price47 : Good adj 5 (mems 20107) := directRow adj mems 5 20107 163840 18434 163840 [(15,145668),(17,102438)] (by decide +kernel)
theorem price48 : Good adj 5 (mems 20123) := pivotRow adj mems 5 20123 12288 19968 12288 [(12,174148),(13,299556)] 4 20107 (by decide +kernel) price47
theorem price49 : Good adj 5 (mems 24194) := directRow adj mems 5 24194 262144 21120 262144 [(18,106565)] (by decide +kernel)
theorem price50 : Good adj 5 (mems 28169) := directRow adj mems 5 28169 131072 26632 131072 [(17,102438)] (by decide +kernel)
theorem price51 : Good adj 5 (mems 32256) := directRow adj mems 5 32256 16 19968 16 [(4,66799)] (by decide +kernel)
theorem price52 : Good adj 5 (mems 35431) := directRow adj mems 5 35431 147456 34818 147456 [(14,659714),(17,87170)] (by decide +kernel)
theorem price53 : Good adj 5 (mems 35447) := pivotRow adj mems 5 35447 12288 35332 12288 [(12,157704),(13,283264)] 4 35431 (by decide +kernel) price52
theorem price54 : Good adj 5 (mems 39430) := directRow adj mems 5 39430 65536 36870 65536 [(16,393628)] (by decide +kernel)
theorem price55 : Good adj 5 (mems 39462) := pivotRow adj mems 5 39462 24576 39424 24576 [(13,279193),(14,534344)] 5 39430 (by decide +kernel) price54
theorem price56 : Good adj 5 (mems 43589) := directRow adj mems 5 43589 524288 41536 524288 [(19,87170)] (by decide +kernel)
theorem price57 : Good adj 5 (mems 47620) := directRow adj mems 5 47620 16 35332 16 [(4,66799)] (by decide +kernel)
theorem price58 : Good adj 5 (mems 51731) := directRow adj mems 5 51731 65536 49155 65536 [(16,397700)] (by decide +kernel)
theorem price59 : Good adj 5 (mems 55810) := directRow adj mems 5 55810 64 35330 64 [(6,263101)] (by decide +kernel)
theorem price60 : Good adj 5 (mems 59905) := directRow adj mems 5 59905 32 35329 32 [(5,133598)] (by decide +kernel)
theorem price61 : Good adj 5 (mems 64000) := directRow adj mems 5 64000 16 51712 16 [(4,66799)] (by decide +kernel)
theorem price62 : Good adj 5 (mems 66735) := directRow adj mems 5 66735 40960 65541 40960 [(13,311825),(15,145668)] (by decide +kernel)
theorem price63 : Good adj 5 (mems 66799) := pivotRow adj mems 5 66799 20480 66690 20480 [(12,182290),(14,538368)] 6 66735 (by decide +kernel) price62
theorem price64 : Good adj 5 (mems 70822) := directRow adj mems 5 70822 8192 70660 8192 [(13,311825)] (by decide +kernel)
theorem price65 : Good adj 5 (mems 74829) := directRow adj mems 5 74829 4096 74756 4096 [(12,182290)] (by decide +kernel)
theorem price66 : Good adj 5 (mems 78852) := directRow adj mems 5 78852 0 78852 0 [] (by decide +kernel)
theorem price67 : Good adj 5 (mems 83083) := directRow adj mems 5 83083 32768 81923 32768 [(15,145668)] (by decide +kernel)
theorem price68 : Good adj 5 (mems 87170) := directRow adj mems 5 87170 16 17538 16 [(4,12109)] (by decide +kernel)
theorem price69 : Good adj 5 (mems 91145) := directRow adj mems 5 91145 16 17417 16 [(4,8102)] (by decide +kernel)
theorem price70 : Good adj 5 (mems 98407) := directRow adj mems 5 98407 16384 98307 16384 [(14,538368)] (by decide +kernel)
theorem price71 : Good adj 5 (mems 102438) := directRow adj mems 5 102438 16 32806 16 [(4,12109)] (by decide +kernel)
theorem price72 : Good adj 5 (mems 106565) := directRow adj mems 5 106565 16 32837 16 [(4,8102)] (by decide +kernel)
theorem price73 : Good adj 5 (mems 114691) := directRow adj mems 5 114691 0 114691 0 [] (by decide +kernel)
theorem price74 : Good adj 5 (mems 133582) := directRow adj mems 5 133582 49152 133122 49152 [(14,561698),(15,32256)] (by decide +kernel)
theorem price75 : Good adj 5 (mems 133598) := pivotRow adj mems 5 133598 12288 133380 12288 [(12,59905),(13,299556)] 4 133582 (by decide +kernel) price74
theorem price76 : Good adj 5 (mems 137606) := directRow adj mems 5 137606 524288 135426 524288 [(19,91145)] (by decide +kernel)
theorem price77 : Good adj 5 (mems 141644) := directRow adj mems 5 141644 16384 141320 16384 [(14,561698)] (by decide +kernel)
theorem price78 : Good adj 5 (mems 145668) := directRow adj mems 5 145668 1 10500 1 [(0,526202)] (by decide +kernel)
theorem price79 : Good adj 5 (mems 149658) := directRow adj mems 5 149658 8192 149512 8192 [(13,299556)] (by decide +kernel)
theorem price80 : Good adj 5 (mems 153730) := directRow adj mems 5 153730 1 18562 1 [(0,526202)] (by decide +kernel)
theorem price81 : Good adj 5 (mems 157704) := directRow adj mems 5 157704 0 157704 0 [] (by decide +kernel)
theorem price82 : Good adj 5 (mems 165974) := directRow adj mems 5 165974 262144 163860 262144 [(18,78852)] (by decide +kernel)
theorem price83 : Good adj 5 (mems 169990) := directRow adj mems 5 169990 1 34822 1 [(0,526202)] (by decide +kernel)
theorem price84 : Good adj 5 (mems 174148) := directRow adj mems 5 174148 32 34884 32 [(5,20123)] (by decide +kernel)
theorem price85 : Good adj 5 (mems 178180) := directRow adj mems 5 178180 1 43012 1 [(0,526202)] (by decide +kernel)
theorem price86 : Good adj 5 (mems 182290) := directRow adj mems 5 182290 32 34834 32 [(5,12109)] (by decide +kernel)
theorem price87 : Good adj 5 (mems 186370) := directRow adj mems 5 186370 1 51202 1 [(0,526202)] (by decide +kernel)
theorem price88 : Good adj 5 (mems 194560) := directRow adj mems 5 194560 32 38912 0 [] (by decide +kernel)
theorem price89 : Good adj 5 (mems 196814) := directRow adj mems 5 196814 12288 196612 12288 [(12,59905),(13,299556)] (by decide +kernel)
theorem price90 : Good adj 5 (mems 200838) := directRow adj mems 5 200838 1 65670 1 [(0,526202)] (by decide +kernel)
theorem price91 : Good adj 5 (mems 204876) := directRow adj mems 5 204876 16 131148 16 [(4,8102)] (by decide +kernel)
theorem price92 : Good adj 5 (mems 213130) := directRow adj mems 5 213130 32 65674 32 [(5,12109)] (by decide +kernel)
theorem price93 : Good adj 5 (mems 217218) := directRow adj mems 5 217218 1 82050 1 [(0,526202)] (by decide +kernel)
theorem price94 : Good adj 5 (mems 229446) := directRow adj mems 5 229446 256 131142 256 [(8,20123)] (by decide +kernel)
theorem price95 : Good adj 5 (mems 233478) := directRow adj mems 5 233478 1 98310 1 [(0,526202)] (by decide +kernel)
theorem price96 : Good adj 5 (mems 237636) := directRow adj mems 5 237636 16 163908 16 [(4,8102)] (by decide +kernel)
theorem price97 : Good adj 5 (mems 263085) := directRow adj mems 5 263085 49152 262657 49152 [(14,565824),(15,32256)] (by decide +kernel)
theorem price98 : Good adj 5 (mems 263101) := pivotRow adj mems 5 263101 12288 262916 12288 [(12,174148),(13,55810)] 4 263085 (by decide +kernel) price97
theorem price99 : Good adj 5 (mems 267172) := directRow adj mems 5 267172 16384 266880 16384 [(14,565824)] (by decide +kernel)
theorem price100 : Good adj 5 (mems 271117) := directRow adj mems 5 271117 20480 270848 20480 [(12,182290),(14,561698)] (by decide +kernel)
theorem price101 : Good adj 5 (mems 275204) := directRow adj mems 5 275204 16 262916 16 [(4,66799)] (by decide +kernel)
theorem price102 : Good adj 5 (mems 279193) := directRow adj mems 5 279193 4096 279168 4096 [(12,174148)] (by decide +kernel)
theorem price103 : Good adj 5 (mems 283264) := directRow adj mems 5 283264 0 283264 0 [] (by decide +kernel)
theorem price104 : Good adj 5 (mems 287241) := directRow adj mems 5 287241 32 262665 32 [(5,133598)] (by decide +kernel)
theorem price105 : Good adj 5 (mems 295477) := directRow adj mems 5 295477 131072 294932 131072 [(17,78852)] (by decide +kernel)
theorem price106 : Good adj 5 (mems 299556) := directRow adj mems 5 299556 64 33316 64 [(6,20123)] (by decide +kernel)
theorem price107 : Good adj 5 (mems 303621) := directRow adj mems 5 303621 128 262661 128 [(7,526202)] (by decide +kernel)
theorem price108 : Good adj 5 (mems 307716) := directRow adj mems 5 307716 16 295428 16 [(4,66799)] (by decide +kernel)
theorem price109 : Good adj 5 (mems 311825) := directRow adj mems 5 311825 64 33297 64 [(6,8102)] (by decide +kernel)
theorem price110 : Good adj 5 (mems 320001) := directRow adj mems 5 320001 32 295425 32 [(5,133598)] (by decide +kernel)
theorem price111 : Good adj 5 (mems 327853) := directRow adj mems 5 327853 524288 327720 524288 [(19,32256)] (by decide +kernel)
theorem price112 : Good adj 5 (mems 331940) := directRow adj mems 5 331940 16 262308 16 [(4,12109)] (by decide +kernel)
theorem price113 : Good adj 5 (mems 335885) := directRow adj mems 5 335885 16 262157 16 [(4,8102)] (by decide +kernel)
theorem price114 : Good adj 5 (mems 344201) := directRow adj mems 5 344201 64 65673 64 [(6,8102)] (by decide +kernel)
theorem price115 : Good adj 5 (mems 352265) := directRow adj mems 5 352265 16 278537 16 [(4,8102)] (by decide +kernel)
theorem price116 : Good adj 5 (mems 360485) := directRow adj mems 5 360485 256 262181 256 [(8,20123)] (by decide +kernel)
theorem price117 : Good adj 5 (mems 364580) := directRow adj mems 5 364580 16 294948 16 [(4,12109)] (by decide +kernel)
theorem price118 : Good adj 5 (mems 368645) := directRow adj mems 5 368645 16 294917 16 [(4,8102)] (by decide +kernel)
theorem price119 : Good adj 5 (mems 385025) := directRow adj mems 5 385025 256 270337 0 [] (by decide +kernel)
theorem price120 : Good adj 5 (mems 393628) := directRow adj mems 5 393628 32768 393236 32768 [(15,32256)] (by decide +kernel)
theorem price121 : Good adj 5 (mems 397700) := directRow adj mems 5 397700 1 262532 1 [(0,526202)] (by decide +kernel)
theorem price122 : Good adj 5 (mems 401676) := directRow adj mems 5 401676 32 262412 32 [(5,20123)] (by decide +kernel)
theorem price123 : Good adj 5 (mems 405764) := directRow adj mems 5 405764 1 270596 1 [(0,526202)] (by decide +kernel)
theorem price124 : Good adj 5 (mems 409752) := directRow adj mems 5 409752 32 262296 32 [(5,12109)] (by decide +kernel)
theorem price125 : Good adj 5 (mems 426004) := directRow adj mems 5 426004 0 426004 0 [] (by decide +kernel)
theorem price126 : Good adj 5 (mems 458892) := directRow adj mems 5 458892 1024 65676 1024 [(10,35447)] (by decide +kernel)
theorem price127 : Good adj 5 (mems 462980) := directRow adj mems 5 462980 1 327812 1 [(0,526202)] (by decide +kernel)
theorem price128 : Good adj 5 (mems 466956) := directRow adj mems 5 466956 16 393228 16 [(4,8102)] (by decide +kernel)
theorem price129 : Good adj 5 (mems 475272) := directRow adj mems 5 475272 32 327816 32 [(5,12109)] (by decide +kernel)
theorem price130 : Good adj 5 (mems 479360) := directRow adj mems 5 479360 64 196736 0 [] (by decide +kernel)
theorem price131 : Good adj 5 (mems 503812) := directRow adj mems 5 503812 1040 4 0 [] (by decide +kernel)
theorem price132 : Good adj 5 (mems 526186) := directRow adj mems 5 526186 49152 524802 49152 [(14,47620),(15,153730)] (by decide +kernel)
theorem price133 : Good adj 5 (mems 526202) := pivotRow adj mems 5 526202 12288 526080 12288 [(12,59905),(13,283264)] 4 526186 (by decide +kernel) price132
theorem price134 : Good adj 5 (mems 530210) := directRow adj mems 5 530210 131072 528642 131072 [(17,106565)] (by decide +kernel)
theorem price135 : Good adj 5 (mems 534344) := directRow adj mems 5 534344 32768 533056 32768 [(15,153730)] (by decide +kernel)
theorem price136 : Good adj 5 (mems 538368) := directRow adj mems 5 538368 1 9984 1 [(0,133598)] (by decide +kernel)
theorem price137 : Good adj 5 (mems 542218) := directRow adj mems 5 542218 32768 541186 32768 [(15,137606)] (by decide +kernel)
theorem price138 : Good adj 5 (mems 542234) := pivotRow adj mems 5 542234 12288 542208 12288 [(12,43589),(13,267172)] 4 542218 (by decide +kernel) price137
theorem price139 : Good adj 5 (mems 546306) := directRow adj mems 5 546306 1 17922 1 [(0,133598)] (by decide +kernel)
theorem price140 : Good adj 5 (mems 550408) := directRow adj mems 5 550408 32 525832 32 [(5,133598)] (by decide +kernel)
theorem price141 : Good adj 5 (mems 554496) := directRow adj mems 5 554496 1 26112 1 [(0,133598)] (by decide +kernel)
theorem price142 : Good adj 5 (mems 557682) := directRow adj mems 5 557682 8192 557632 8192 [(13,283264)] (by decide +kernel)
theorem price143 : Good adj 5 (mems 561698) := directRow adj mems 5 561698 1 33314 1 [(0,133598)] (by decide +kernel)
theorem price144 : Good adj 5 (mems 565824) := directRow adj mems 5 565824 0 565824 0 [] (by decide +kernel)
theorem price145 : Good adj 5 (mems 573970) := directRow adj mems 5 573970 128 16914 128 [(7,12109)] (by decide +kernel)
theorem price146 : Good adj 5 (mems 578050) := directRow adj mems 5 578050 1 49666 1 [(0,133598)] (by decide +kernel)
theorem price147 : Good adj 5 (mems 590954) := directRow adj mems 5 590954 262144 589864 262144 [(18,47620)] (by decide +kernel)
theorem price148 : Good adj 5 (mems 594978) := directRow adj mems 5 594978 1 66594 1 [(0,133598)] (by decide +kernel)
theorem price149 : Good adj 5 (mems 599112) := directRow adj mems 5 599112 16 525384 16 [(4,8102)] (by decide +kernel)
theorem price150 : Good adj 5 (mems 607242) := directRow adj mems 5 607242 256 525322 256 [(8,35447)] (by decide +kernel)
theorem price151 : Good adj 5 (mems 611330) := directRow adj mems 5 611330 1 82946 1 [(0,133598)] (by decide +kernel)
theorem price152 : Good adj 5 (mems 615432) := directRow adj mems 5 615432 16 541704 16 [(4,8102)] (by decide +kernel)
theorem price153 : Good adj 5 (mems 619520) := directRow adj mems 5 619520 16 541696 0 [] (by decide +kernel)
theorem price154 : Good adj 5 (mems 622690) := directRow adj mems 5 622690 128 65634 128 [(7,12109)] (by decide +kernel)
theorem price155 : Good adj 5 (mems 626722) := directRow adj mems 5 626722 1 98338 1 [(0,133598)] (by decide +kernel)
theorem price156 : Good adj 5 (mems 655706) := directRow adj mems 5 655706 4096 655618 4096 [(12,59905)] (by decide +kernel)
theorem price157 : Good adj 5 (mems 659714) := directRow adj mems 5 659714 0 659714 0 [] (by decide +kernel)
theorem price158 : Good adj 5 (mems 663880) := directRow adj mems 5 663880 1 8520 1 [(0,8102)] (by decide +kernel)
theorem price159 : Good adj 5 (mems 671770) := directRow adj mems 5 671770 1 16410 1 [(0,8102)] (by decide +kernel)
theorem price160 : Good adj 5 (mems 688210) := directRow adj mems 5 688210 1 32850 1 [(0,8102)] (by decide +kernel)
theorem price161 : Good adj 5 (mems 704530) := directRow adj mems 5 704530 1 49170 1 [(0,8102)] (by decide +kernel)
theorem price162 : Good adj 5 (mems 720970) := directRow adj mems 5 720970 1 65610 1 [(0,8102)] (by decide +kernel)
theorem price163 : Good adj 5 (mems 729160) := directRow adj mems 5 729160 1 73800 1 [(0,8102)] (by decide +kernel)
theorem price164 : Good adj 5 (mems 737290) := directRow adj mems 5 737290 1 81930 1 [(0,8102)] (by decide +kernel)
theorem price165 : Good adj 5 (mems 753730) := directRow adj mems 5 753730 1 98370 1 [(0,8102)] (by decide +kernel)
theorem price166 : Good adj 5 (mems 761920) := directRow adj mems 5 761920 128 196672 0 [] (by decide +kernel)
theorem price167 : Good adj 5 (mems 774146) := directRow adj mems 5 774146 257 2 0 [] (by decide +kernel)
theorem price168 : Good adj 5 (mems 787256) := directRow adj mems 5 787256 65536 786472 65536 [(16,153730)] (by decide +kernel)
theorem price169 : Good adj 5 (mems 791328) := directRow adj mems 5 791328 1 262944 1 [(0,133598)] (by decide +kernel)
theorem price170 : Good adj 5 (mems 795400) := directRow adj mems 5 795400 128 262920 128 [(7,35447)] (by decide +kernel)
theorem price171 : Good adj 5 (mems 799488) := directRow adj mems 5 799488 1 271104 1 [(0,133598)] (by decide +kernel)
theorem price172 : Good adj 5 (mems 803352) := directRow adj mems 5 803352 64 524824 64 [(6,8102)] (by decide +kernel)
theorem price173 : Good adj 5 (mems 811528) := directRow adj mems 5 811528 32 786952 32 [(5,133598)] (by decide +kernel)
theorem price174 : Good adj 5 (mems 819760) := directRow adj mems 5 819760 128 262704 128 [(7,12109)] (by decide +kernel)
theorem price175 : Good adj 5 (mems 823840) := directRow adj mems 5 823840 1 295456 1 [(0,133598)] (by decide +kernel)
theorem price176 : Good adj 5 (mems 836112) := directRow adj mems 5 836112 64 557584 64 [(6,8102)] (by decide +kernel)
theorem price177 : Good adj 5 (mems 848384) := directRow adj mems 5 848384 192 512 0 [] (by decide +kernel)
theorem price178 : Good adj 5 (mems 852008) := directRow adj mems 5 852008 0 852008 0 [] (by decide +kernel)
theorem price179 : Good adj 5 (mems 888864) := directRow adj mems 5 888864 2048 36896 0 [] (by decide +kernel)
theorem price180 : Good adj 5 (mems 917784) := directRow adj mems 5 917784 1 262424 1 [(0,8102)] (by decide +kernel)
theorem price181 : Good adj 5 (mems 925960) := directRow adj mems 5 925960 1 270600 1 [(0,8102)] (by decide +kernel)
theorem price182 : Good adj 5 (mems 930048) := directRow adj mems 5 930048 1 270592 0 [] (by decide +kernel)
theorem price183 : Good adj 5 (mems 933912) := directRow adj mems 5 933912 1 278552 1 [(0,8102)] (by decide +kernel)
theorem price184 : Good adj 5 (mems 966672) := directRow adj mems 5 966672 1024 540688 0 [] (by decide +kernel)
theorem price185 : Good adj 5 (mems 1007624) := directRow adj mems 5 1007624 2080 8 0 [] (by decide +kernel)
theorem price186 : Good adj 5 (mems 1032192) := directRow adj mems 5 1032192 256 917504 0 [] (by decide +kernel)
theorem price187 : Good adj 5 (mems 1040384) := pivotRow adj mems 5 1040384 160 327680 0 [] 13 1032192 (by decide +kernel) price186
theorem price188 : Good adj 5 (mems 1044480) := pivotRow adj mems 5 1044480 81 32768 0 [] 12 1040384 (by decide +kernel) price187
theorem otherRoot (i : Fin 136) : rootMasks[i.val]! ≠ 4095 → Good adj 5 (zone i) := by
  fin_cases i
  · intro ne; exact False.elim (ne rfl)
  · intro _; exact price43
  · intro _; exact price45
  · intro _; exact price46
  · intro _; exact price48
  · intro _; exact price49
  · intro _; exact price50
  · intro _; exact price51
  · intro _; exact price53
  · intro _; exact price55
  · intro _; exact price56
  · intro _; exact price57
  · intro _; exact price58
  · intro _; exact price59
  · intro _; exact price60
  · intro _; exact price61
  · intro _; exact price63
  · intro _; exact price64
  · intro _; exact price65
  · intro _; exact price66
  · intro _; exact price67
  · intro _; exact price68
  · intro _; exact price69
  · intro _; exact price70
  · intro _; exact price71
  · intro _; exact price72
  · intro _; exact price73
  · intro _; exact price75
  · intro _; exact price76
  · intro _; exact price77
  · intro _; exact price78
  · intro _; exact price79
  · intro _; exact price80
  · intro _; exact price81
  · intro _; exact price82
  · intro _; exact price83
  · intro _; exact price84
  · intro _; exact price85
  · intro _; exact price86
  · intro _; exact price87
  · intro _; exact price88
  · intro _; exact price89
  · intro _; exact price90
  · intro _; exact price91
  · intro _; exact price92
  · intro _; exact price93
  · intro _; exact price94
  · intro _; exact price95
  · intro _; exact price96
  · intro _; exact price98
  · intro _; exact price99
  · intro _; exact price100
  · intro _; exact price101
  · intro _; exact price102
  · intro _; exact price103
  · intro _; exact price104
  · intro _; exact price105
  · intro _; exact price106
  · intro _; exact price107
  · intro _; exact price108
  · intro _; exact price109
  · intro _; exact price110
  · intro _; exact price111
  · intro _; exact price112
  · intro _; exact price113
  · intro _; exact price114
  · intro _; exact price115
  · intro _; exact price116
  · intro _; exact price117
  · intro _; exact price118
  · intro _; exact price119
  · intro _; exact price120
  · intro _; exact price121
  · intro _; exact price122
  · intro _; exact price123
  · intro _; exact price124
  · intro _; exact price125
  · intro _; exact price126
  · intro _; exact price127
  · intro _; exact price128
  · intro _; exact price129
  · intro _; exact price130
  · intro _; exact price131
  · intro _; exact price133
  · intro _; exact price134
  · intro _; exact price135
  · intro _; exact price136
  · intro _; exact price138
  · intro _; exact price139
  · intro _; exact price140
  · intro _; exact price141
  · intro _; exact price142
  · intro _; exact price143
  · intro _; exact price144
  · intro _; exact price145
  · intro _; exact price146
  · intro _; exact price147
  · intro _; exact price148
  · intro _; exact price149
  · intro _; exact price150
  · intro _; exact price151
  · intro _; exact price152
  · intro _; exact price153
  · intro _; exact price154
  · intro _; exact price155
  · intro _; exact price156
  · intro _; exact price157
  · intro _; exact price158
  · intro _; exact price159
  · intro _; exact price160
  · intro _; exact price161
  · intro _; exact price162
  · intro _; exact price163
  · intro _; exact price164
  · intro _; exact price165
  · intro _; exact price166
  · intro _; exact price167
  · intro _; exact price168
  · intro _; exact price169
  · intro _; exact price170
  · intro _; exact price171
  · intro _; exact price172
  · intro _; exact price173
  · intro _; exact price174
  · intro _; exact price175
  · intro _; exact price176
  · intro _; exact price177
  · intro _; exact price178
  · intro _; exact price179
  · intro _; exact price180
  · intro _; exact price181
  · intro _; exact price182
  · intro _; exact price183
  · intro _; exact price184
  · intro _; exact price185
  · intro _; exact price188
theorem shrink (v : V) : v∈mems 4095 → Good adj 5 ((mems 4095).erase v) := by
  fin_cases v
  · intro _; have eq : (mems 4095).erase 0=mems 4094 := by decide +kernel
    exact eq.symm ▸ price41
  · intro _; have eq : (mems 4095).erase 1=mems 4093 := by decide +kernel
    exact eq.symm ▸ price37
  · intro _; have eq : (mems 4095).erase 2=mems 4091 := by decide +kernel
    exact eq.symm ▸ price33
  · intro _; have eq : (mems 4095).erase 3=mems 4087 := by decide +kernel
    exact eq.symm ▸ price29
  · intro _; have eq : (mems 4095).erase 4=mems 4079 := by decide +kernel
    exact eq.symm ▸ price25
  · intro _; have eq : (mems 4095).erase 5=mems 4063 := by decide +kernel
    exact eq.symm ▸ price24
  · intro _; have eq : (mems 4095).erase 6=mems 4031 := by decide +kernel
    exact eq.symm ▸ price20
  · intro _; have eq : (mems 4095).erase 7=mems 3967 := by decide +kernel
    exact eq.symm ▸ price19
  · intro _; have eq : (mems 4095).erase 8=mems 3839 := by decide +kernel
    exact eq.symm ▸ price15
  · intro _; have eq : (mems 4095).erase 9=mems 3583 := by decide +kernel
    exact eq.symm ▸ price11
  · intro _; have eq : (mems 4095).erase 10=mems 3071 := by decide +kernel
    exact eq.symm ▸ price7
  · intro _; have eq : (mems 4095).erase 11=mems 2047 := by decide +kernel
    exact eq.symm ▸ price3
  · exact fun h=>False.elim ((by decide +kernel : ¬ _ ) h)
  · exact fun h=>False.elim ((by decide +kernel : ¬ _ ) h)
  · exact fun h=>False.elim ((by decide +kernel : ¬ _ ) h)
  · exact fun h=>False.elim ((by decide +kernel : ¬ _ ) h)
  · exact fun h=>False.elim ((by decide +kernel : ¬ _ ) h)
  · exact fun h=>False.elim ((by decide +kernel : ¬ _ ) h)
  · exact fun h=>False.elim ((by decide +kernel : ¬ _ ) h)
  · exact fun h=>False.elim ((by decide +kernel : ¬ _ ) h)
theorem allLeft {D : Dag} (live : StrictLive 20 D) (sem : sem_Comp 20 adj D)
    (zero : Bzero 20 D=0) (equal : ineligSet 20 D=mems 4095) : 37 ≤ D.length := by
  have dataOK : Data adj (mems 4095) (mems 503808) (mems 4) ∅ (fun _=>∅) := by
    exact dataBit_ok (by decide +kernel)
  have c := charge graph live sem (show ineligSet 20 D ⊆ mems 4095 from by rw [equal]) dataOK
  have p := maskZero graph live sem zero (mems 503808) (mems 503808) (mems 4095)
    (by decide +kernel) (Finset.Subset.refl _) (by rw [equal])
  have num : 37+(mems 4).card+2*(mems 503808).card ≤ 39+(masks adj (mems 503808) (mems 4095)).card := by decide +kernel
  simp only [Finset.card_empty,Nat.add_zero] at c
  omega

theorem physical34 {D : Dag} (live : StrictLive 20 D) (sem : sem_Comp 20 adj D) :
    34 ≤ D.length := by
  classical
  by_contra! small
  have base := physical live sem
  have zero : Bzero 20 D=0 := by omega
  let I := ineligSet 20 D
  have stable : ∀ u∈I,∀ v∈I,¬adj u v := by
    intro u hu v hv h
    rcases sem_elig_cover graph live sem h with a|a
    · exact sem_mem_inelig.mp hu a
    · exact sem_mem_inelig.mp hv a
  let i := pick (code I)
  have inc : I ⊆ zone i := fun v hv=>cover _ _ (legal_mem stable hv)
  by_cases special : rootMasks[i.val]! = 4095
  · change I ⊆ mems (rootMasks[i.val]!) at inc
    rw [special] at inc
    by_cases eq : I=mems 4095
    · have p := allLeft live sem zero eq
      omega
    · obtain ⟨v,vm,missing⟩ : ∃v∈mems 4095,v∉I := by
        by_contra! all
        exact eq (Finset.Subset.antisymm inc all)
      have subset : I ⊆ (mems 4095).erase v := by
        intro a ha
        exact Finset.mem_erase.mpr ⟨fun e=>missing (e ▸ ha),inc ha⟩
      have q := panelBound graph live sem subset (shrink v vm)
      omega
  · have q := panelBound graph live sem inc (otherRoot i special)
    omega
end Minor20
end PEqualNP.Outside.L_meta_9792.GeneralPanel

namespace PEqualNP.Outside.L_meta_9792.GeneralPanel
open PEqualNP.Outside.L_meta_971_aux
namespace Minor21
abbrev V := Fin 21
def neighbors : Array Nat := #[1589248,1085440,77824,155648,282624,565248,114688,1245184,425984,851968,659456,1318912,1046,2092,89,354,708,1416,2832,1569,2179]
def adj (i j : V) : Prop := neighbors[i.val]!.testBit j.val = true
instance (i j : V) : Decidable (adj i j) := by unfold adj; infer_instance
def mems (z : Nat) : Finset V := Finset.univ.filter (fun i=>z.testBit i.val)
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem graph : sem_Gr adj := by unfold sem_Gr; decide +kernel
def rootMasks : Array Nat := #[4095,7145,10195,13249,20390,23456,26498,29568,36509,39561,42641,45697,52868,55936,59008,62080,68923,71977,75027,78081,85282,88352,91394,101401,104457,107537,117760,133751,137825,139859,143937,150054,154144,156162,166421,170497,172561,176641,182788,186880,198707,202785,204819,215074,219168,231441,235521,237585,263407,266473,271555,274625,279718,282784,287874,296077,299145,304257,307329,312452,320640,328747,331817,336899,345122,353282,361481,364553,369665,393319,397409,401475,405569,409638,425989,458787,462881,466947,475170,503809,526814,530888,532946,537024,543110,547200,549250,553344,559260,563336,565392,575620,579712,592154,596232,598290,608514,612608,614658,624664,628744,657494,661568,663634,673798,690196,706564,722962,729106,739330,755728,776192,786638,790728,794818,798912,802950,811138,819340,823432,835716,848000,851978,917574,925762,933894,1007618,1050492,1053544,1058640,1061696,1066788,1069856,1074944,1078016,1082908,1085960,1091088,1099268,1107456,1115448,1118504,1123600,1131808,1134880,1139968,1147928,1156112,1180276,1184352,1188432,1192512,1196580,1200672,1212948,1221136,1229316,1241600,1245232,1311852,1314920,1320000,1328164,1344524,1360900,1377320,1380392,1393696,1410056,1434624,1441892,1445984,1458212,1527840,1573212,1577288,1581392,1585472,1589508,1605660,1638680,1642760,1646864,1667328,1671192,1704020,1712208,1736724,1810448,1835084,1839176,1867788,1937416,1966148,1978432,2015236,2093056]
def zone (i : Fin 197) := mems (rootMasks[i.val]!)
def picks : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,183,23,24,25,79,26,111,169,196,27,28,29,30,31,32,33,157,34,35,36,37,38,39,157,157,40,41,42,79,43,44,126,196,45,46,47,79,111,111,196,196,48,49,50,51,52,53,54,121,55,56,57,58,59,121,60,121,61,62,63,79,64,173,65,196,66,67,68,79,169,196,169,196,69,70,71,72,73,173,126,196,74,79,79,79,195,196,196,196,75,76,77,79,78,173,126,196,79,79,79,79,196,196,196,196,80,81,82,83,84,85,86,87,88,89,90,121,91,92,121,121,93,94,95,183,96,97,98,183,99,100,188,196,111,111,196,196,101,102,103,194,104,111,126,196,105,111,188,196,106,111,196,196,107,111,108,196,109,111,126,196,110,111,188,196,111,111,196,196,112,113,114,115,116,121,117,121,118,119,121,121,120,121,121,121,122,192,126,196,126,196,126,196,192,192,196,196,196,196,196,196,123,194,124,194,125,196,126,196,195,196,196,196,195,196,196,196,126,196,126,196,126,196,126,196,196,196,196,196,196,196,196,196,127,128,129,130,131,132,133,134,135,136,137,157,138,157,139,157,140,141,142,183,143,144,145,183,146,192,147,196,169,196,169,196,148,149,150,151,152,153,157,157,154,157,155,157,156,157,157,157,158,173,188,196,173,173,196,196,188,196,188,196,196,196,196,196,159,160,161,194,162,173,169,196,163,192,169,196,164,196,169,196,165,166,169,196,167,173,169,196,168,192,169,196,169,196,169,196,170,171,194,194,172,173,196,196,195,196,196,196,195,196,196,196,173,173,196,196,173,173,196,196,196,196,196,196,196,196,196,196,174,175,176,177,178,183,183,183,179,192,188,196,195,196,196,196,180,181,182,183,183,183,183,183,184,192,188,196,196,196,196,196,185,194,186,194,195,196,196,196,187,196,188,196,195,196,196,196,188,196,188,196,196,196,196,196,188,196,188,196,196,196,196,196,189,190,194,194,195,196,196,196,191,192,196,196,195,196,196,196,192,192,196,196,196,196,196,196,192,192,196,196,196,196,196,196,193,194,194,194,195,196,196,196,195,196,196,196,195,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196]

def pick (i : Fin 512) : Fin 197 := Fin.ofNat 197 (picks[i.val]!)
def ln (k : Fin 9) : V := ⟨12+k.val,by have := k.isLt; omega⟩
def legal (k : Fin 512) (v : V) : Prop :=
  if v.val<12 then ∀ i : Fin 9,k.val.testBit i.val=true → ¬adj v (ln i)
  else k.val.testBit (v.val-12)=true
instance (k : Fin 512) (v : V) : Decidable (legal k v) := by unfold legal; infer_instance
def code (I : Finset V) : Fin 512 :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 9=>decide (ln i ∈ I)))).toFin.cast (by simp)
theorem bit_code (I : Finset V) (i : Fin 9) : (code I).val.testBit i.val = decide (ln i ∈ I) := by
  change (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 9=>decide (ln j ∈ I)))).getLsbD i.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
theorem legal_mem {I : Finset V} (stable : ∀ u∈I,∀ v∈I,¬adj u v) {v : V} (hv : v∈I) :
    legal (code I) v := by
  unfold legal
  split_ifs with h
  · intro i on
    rw [bit_code] at on
    exact stable v hv _ (of_decide_eq_true on)
  · let j : Fin 9 := ⟨v.val-12,by have := v.isLt; omega⟩
    have eq : ln j=v := Fin.ext (by dsimp [ln,j]; omega)
    change (code I).val.testBit j.val = true
    rw [bit_code,decide_eq_true_eq,eq]
    exact hv
theorem covers0 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (0*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers1 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (1*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers2 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (2*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers3 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (3*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers4 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (4*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers5 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (5*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers6 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (6*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers7 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (7*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers8 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (8*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers9 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (9*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers10 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (10*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers11 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (11*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers12 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (12*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers13 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (13*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers14 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (14*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers15 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (15*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers16 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (16*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers17 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (17*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers18 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (18*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers19 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (19*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers20 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (20*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers21 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (21*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers22 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (22*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers23 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (23*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers24 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (24*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers25 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (25*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers26 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (26*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers27 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (27*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers28 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (28*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers29 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (29*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers30 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (30*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers31 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 512 (31*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem cover (k : Fin 512) (v : V) : legal k v → v∈zone (pick k) := by
  let hi : Fin 32 := ⟨k.val/16,by have := k.isLt; omega⟩
  let lo : Fin 16 := ⟨k.val%16,by omega⟩
  have eq : Fin.ofNat 512 (hi.val*16+lo.val)=k := by
    apply Fin.ext
    change (k.val/16*16+k.val%16)%512=k.val
    have := k.isLt
    omega
  rw [←eq]
  generalize hi = i
  fin_cases i
  · exact covers0 lo v
  · exact covers1 lo v
  · exact covers2 lo v
  · exact covers3 lo v
  · exact covers4 lo v
  · exact covers5 lo v
  · exact covers6 lo v
  · exact covers7 lo v
  · exact covers8 lo v
  · exact covers9 lo v
  · exact covers10 lo v
  · exact covers11 lo v
  · exact covers12 lo v
  · exact covers13 lo v
  · exact covers14 lo v
  · exact covers15 lo v
  · exact covers16 lo v
  · exact covers17 lo v
  · exact covers18 lo v
  · exact covers19 lo v
  · exact covers20 lo v
  · exact covers21 lo v
  · exact covers22 lo v
  · exact covers23 lo v
  · exact covers24 lo v
  · exact covers25 lo v
  · exact covers26 lo v
  · exact covers27 lo v
  · exact covers28 lo v
  · exact covers29 lo v
  · exact covers30 lo v
  · exact covers31 lo v

theorem covered {D : Dag} (live : StrictLive 21 D) (sem : sem_Comp 21 adj D) :
    ∃ i : Fin 197,ineligSet 21 D ⊆ zone i := by
  let I := ineligSet 21 D
  have stable : ∀ u∈I,∀ v∈I,¬adj u v := by
    intro u hu v hv h
    rcases sem_elig_cover graph live sem h with a|a
    · exact sem_mem_inelig.mp hu a
    · exact sem_mem_inelig.mp hv a
  exact ⟨pick (code I),fun v hv=>cover _ _ (legal_mem stable hv)⟩

def Safe (cap : Nat) (Z : Finset V) :=
  ∀ (D : Dag),StrictLive 21 D → sem_Comp 21 adj D → ineligSet 21 D ⊆ Z →
    Bzero 21 D ≤ cap-4 → 41+Bzero 21 D ≤ D.length+cap ∨ 37 ≤ D.length

theorem fromGood {cap : Nat} {Z : Finset V} (g : Good adj cap Z) : Safe cap Z := by
  intro D live sem sub _
  exact Or.inl (panelBound graph live sem sub g)

theorem fromExact {cap : Nat} {Z : Finset V}
    (same : ∀ (D : Dag),StrictLive 21 D → sem_Comp 21 adj D →
      ineligSet 21 D=Z → Bzero 21 D ≤ cap-4 → 37 ≤ D.length)
    (kids : ∀ v∈Z, Safe cap (Z.erase v)) : Safe cap Z := by
  classical
  intro D live sem sub b
  by_cases eq : ineligSet 21 D=Z
  · exact Or.inr (same D live sem eq b)
  · obtain ⟨v,mem,miss⟩ : ∃v∈Z,v∉ineligSet 21 D := by
      by_contra! all
      exact eq (Finset.Subset.antisymm sub all)
    exact kids v mem D live sem (fun i hi=>Finset.mem_erase.mpr ⟨fun e=>miss (e ▸ hi),sub hi⟩) b

namespace Level6
theorem g0 : Good adj 6 (mems 3771) := directRow adj mems 6 3771 1572864 24 0 [] (by decide +kernel)
theorem g1 : Good adj 6 (mems 4027) := pivotRow adj mems 6 4027 393216 35 0 [] 8 3771 (by decide +kernel) g0
theorem g2 : Good adj 6 (mems 4091) := pivotRow adj mems 6 4091 114688 3072 65536 [(16,706564)] 6 4027 (by decide +kernel) g1
theorem g3 : Good adj 6 (mems 4095) := pivotRow adj mems 6 4095 77824 257 0 [] 2 4091 (by decide +kernel) g2
theorem g4 : Good adj 6 (mems 7145) := directRow adj mems 6 7145 24576 4992 24576 [(13,312452),(14,565392)] (by decide +kernel)
theorem g5 : Good adj 6 (mems 10195) := directRow adj mems 6 10195 20480 9088 20480 [(12,182788),(14,563336)] (by decide +kernel)
theorem g6 : Good adj 6 (mems 13249) := directRow adj mems 6 13249 65536 12545 65536 [(16,409638)] (by decide +kernel)
theorem g7 : Good adj 6 (mems 20390) := directRow adj mems 6 20390 12288 17280 12288 [(12,172561),(13,299145)] (by decide +kernel)
theorem g8 : Good adj 6 (mems 23456) := directRow adj mems 6 23456 262144 20640 262144 [(18,107537)] (by decide +kernel)
theorem g9 : Good adj 6 (mems 26498) := directRow adj mems 6 26498 131072 25090 131072 [(17,104457)] (by decide +kernel)
theorem g10 : Good adj 6 (mems 29568) := directRow adj mems 6 29568 0 29568 0 [] (by decide +kernel)
theorem g11 : Good adj 6 (mems 36509) := directRow adj mems 6 36509 12288 33409 12288 [(12,156162),(13,282784)] (by decide +kernel)
theorem g12 : Good adj 6 (mems 39561) := directRow adj mems 6 39561 1048576 37384 1048576 [(20,91394)] (by decide +kernel)
theorem g13 : Good adj 6 (mems 42641) := directRow adj mems 6 42641 524288 41104 524288 [(19,88352)] (by decide +kernel)
theorem g14 : Good adj 6 (mems 45697) := directRow adj mems 6 45697 0 45697 0 [] (by decide +kernel)
theorem g15 : Good adj 6 (mems 52868) := directRow adj mems 6 52868 65536 52224 65536 [(16,397409)] (by decide +kernel)
theorem g16 : Good adj 6 (mems 55936) := directRow adj mems 6 55936 0 55936 0 [] (by decide +kernel)
theorem g17 : Good adj 6 (mems 59008) := directRow adj mems 6 59008 0 59008 0 [] (by decide +kernel)
theorem g18 : Good adj 6 (mems 62080) := directRow adj mems 6 62080 0 62080 0 [] (by decide +kernel)
theorem g19 : Good adj 6 (mems 68923) := directRow adj mems 6 68923 20480 67872 20480 [(12,182788),(14,537024)] (by decide +kernel)
theorem g20 : Good adj 6 (mems 71977) := directRow adj mems 6 71977 8192 69889 8192 [(13,312452)] (by decide +kernel)
theorem g21 : Good adj 6 (mems 75027) := directRow adj mems 6 75027 4096 73985 4096 [(12,182788)] (by decide +kernel)
theorem g22 : Good adj 6 (mems 78081) := directRow adj mems 6 78081 0 78081 0 [] (by decide +kernel)
theorem g23 : Good adj 6 (mems 85282) := directRow adj mems 6 85282 32768 84992 32768 [(15,143937)] (by decide +kernel)
theorem g24 : Good adj 6 (mems 88352) := directRow adj mems 6 88352 0 88352 0 [] (by decide +kernel)
theorem g25 : Good adj 6 (mems 91394) := directRow adj mems 6 91394 0 91394 0 [] (by decide +kernel)
theorem g26 : Good adj 6 (mems 101401) := directRow adj mems 6 101401 16384 101376 16384 [(14,537024)] (by decide +kernel)
theorem g27 : Good adj 6 (mems 104457) := directRow adj mems 6 104457 0 104457 0 [] (by decide +kernel)
theorem g28 : Good adj 6 (mems 107537) := directRow adj mems 6 107537 0 107537 0 [] (by decide +kernel)
theorem g29 : Good adj 6 (mems 117760) := directRow adj mems 6 117760 0 117760 0 [] (by decide +kernel)
theorem g30 : Good adj 6 (mems 133751) := directRow adj mems 6 133751 12288 131649 12288 [(12,59008),(13,299145)] (by decide +kernel)
theorem g31 : Good adj 6 (mems 137825) := directRow adj mems 6 137825 524288 137280 524288 [(19,91394)] (by decide +kernel)
theorem g32 : Good adj 6 (mems 139859) := directRow adj mems 6 139859 16384 139778 16384 [(14,563336)] (by decide +kernel)
theorem g33 : Good adj 6 (mems 143937) := directRow adj mems 6 143937 0 143937 0 [] (by decide +kernel)
theorem g34 : Good adj 6 (mems 150054) := directRow adj mems 6 150054 8192 147970 8192 [(13,299145)] (by decide +kernel)
theorem g35 : Good adj 6 (mems 154144) := directRow adj mems 6 154144 0 154144 0 [] (by decide +kernel)
theorem g36 : Good adj 6 (mems 156162) := directRow adj mems 6 156162 0 156162 0 [] (by decide +kernel)
theorem g37 : Good adj 6 (mems 166421) := directRow adj mems 6 166421 262144 163845 262144 [(18,78081)] (by decide +kernel)
theorem g38 : Good adj 6 (mems 170497) := directRow adj mems 6 170497 0 170497 0 [] (by decide +kernel)
theorem g39 : Good adj 6 (mems 172561) := directRow adj mems 6 172561 0 172561 0 [] (by decide +kernel)
theorem g40 : Good adj 6 (mems 176641) := directRow adj mems 6 176641 0 176641 0 [] (by decide +kernel)
theorem g41 : Good adj 6 (mems 182788) := directRow adj mems 6 182788 0 182788 0 [] (by decide +kernel)
theorem g42 : Good adj 6 (mems 186880) := directRow adj mems 6 186880 0 186880 0 [] (by decide +kernel)
theorem g43 : Good adj 6 (mems 198707) := directRow adj mems 6 198707 1048576 196656 1048576 [(20,29568)] (by decide +kernel)
theorem g44 : Good adj 6 (mems 202785) := directRow adj mems 6 202785 0 202785 0 [] (by decide +kernel)
theorem g45 : Good adj 6 (mems 204819) := directRow adj mems 6 204819 0 204819 0 [] (by decide +kernel)
theorem g46 : Good adj 6 (mems 215074) := directRow adj mems 6 215074 0 215074 0 [] (by decide +kernel)
theorem g47 : Good adj 6 (mems 219168) := directRow adj mems 6 219168 0 219168 0 [] (by decide +kernel)
theorem g48 : Good adj 6 (mems 231441) := directRow adj mems 6 231441 0 231441 0 [] (by decide +kernel)
theorem g49 : Good adj 6 (mems 235521) := directRow adj mems 6 235521 0 235521 0 [] (by decide +kernel)
theorem g50 : Good adj 6 (mems 237585) := directRow adj mems 6 237585 0 237585 0 [] (by decide +kernel)
theorem g51 : Good adj 6 (mems 263407) := directRow adj mems 6 263407 12288 262337 12288 [(12,172561),(13,55936)] (by decide +kernel)
theorem g52 : Good adj 6 (mems 266473) := directRow adj mems 6 266473 16384 266400 16384 [(14,565392)] (by decide +kernel)
theorem g53 : Good adj 6 (mems 271555) := directRow adj mems 6 271555 1048576 271424 1048576 [(20,88352)] (by decide +kernel)
theorem g54 : Good adj 6 (mems 274625) := directRow adj mems 6 274625 0 274625 0 [] (by decide +kernel)
theorem g55 : Good adj 6 (mems 279718) := directRow adj mems 6 279718 4096 278688 4096 [(12,172561)] (by decide +kernel)
theorem g56 : Good adj 6 (mems 282784) := directRow adj mems 6 282784 0 282784 0 [] (by decide +kernel)
theorem g57 : Good adj 6 (mems 287874) := directRow adj mems 6 287874 0 287874 0 [] (by decide +kernel)
theorem g58 : Good adj 6 (mems 296077) := directRow adj mems 6 296077 131072 294917 131072 [(17,78081)] (by decide +kernel)
theorem g59 : Good adj 6 (mems 299145) := directRow adj mems 6 299145 0 299145 0 [] (by decide +kernel)
theorem g60 : Good adj 6 (mems 304257) := directRow adj mems 6 304257 0 304257 0 [] (by decide +kernel)
theorem g61 : Good adj 6 (mems 307329) := directRow adj mems 6 307329 0 307329 0 [] (by decide +kernel)
theorem g62 : Good adj 6 (mems 312452) := directRow adj mems 6 312452 0 312452 0 [] (by decide +kernel)
theorem g63 : Good adj 6 (mems 320640) := directRow adj mems 6 320640 0 320640 0 [] (by decide +kernel)
theorem g64 : Good adj 6 (mems 328747) := directRow adj mems 6 328747 524288 327690 524288 [(19,29568)] (by decide +kernel)
theorem g65 : Good adj 6 (mems 331817) := directRow adj mems 6 331817 0 331817 0 [] (by decide +kernel)
theorem g66 : Good adj 6 (mems 336899) := directRow adj mems 6 336899 0 336899 0 [] (by decide +kernel)
theorem g67 : Good adj 6 (mems 345122) := directRow adj mems 6 345122 0 345122 0 [] (by decide +kernel)
theorem g68 : Good adj 6 (mems 353282) := directRow adj mems 6 353282 0 353282 0 [] (by decide +kernel)
theorem g69 : Good adj 6 (mems 361481) := directRow adj mems 6 361481 0 361481 0 [] (by decide +kernel)
theorem g70 : Good adj 6 (mems 364553) := directRow adj mems 6 364553 0 364553 0 [] (by decide +kernel)
theorem g71 : Good adj 6 (mems 369665) := directRow adj mems 6 369665 0 369665 0 [] (by decide +kernel)
theorem g72 : Good adj 6 (mems 393319) := directRow adj mems 6 393319 32768 393221 32768 [(15,29568)] (by decide +kernel)
theorem g73 : Good adj 6 (mems 397409) := directRow adj mems 6 397409 0 397409 0 [] (by decide +kernel)
theorem g74 : Good adj 6 (mems 401475) := directRow adj mems 6 401475 0 401475 0 [] (by decide +kernel)
theorem g75 : Good adj 6 (mems 405569) := directRow adj mems 6 405569 0 405569 0 [] (by decide +kernel)
theorem g76 : Good adj 6 (mems 409638) := directRow adj mems 6 409638 0 409638 0 [] (by decide +kernel)
theorem g77 : Good adj 6 (mems 425989) := directRow adj mems 6 425989 0 425989 0 [] (by decide +kernel)
theorem g78 : Good adj 6 (mems 458787) := directRow adj mems 6 458787 0 458787 0 [] (by decide +kernel)
theorem g79 : Good adj 6 (mems 462881) := directRow adj mems 6 462881 0 462881 0 [] (by decide +kernel)
theorem g80 : Good adj 6 (mems 466947) := directRow adj mems 6 466947 0 466947 0 [] (by decide +kernel)
theorem g81 : Good adj 6 (mems 475170) := directRow adj mems 6 475170 0 475170 0 [] (by decide +kernel)
theorem g82 : Good adj 6 (mems 503809) := directRow adj mems 6 503809 4 425985 0 [] (by decide +kernel)
theorem g83 : Good adj 6 (mems 526814) := directRow adj mems 6 526814 12288 524736 12288 [(12,59008),(13,282784)] (by decide +kernel)
theorem g84 : Good adj 6 (mems 530888) := directRow adj mems 6 530888 131072 530496 131072 [(17,107537)] (by decide +kernel)
theorem g85 : Good adj 6 (mems 532946) := directRow adj mems 6 532946 32768 532624 32768 [(15,154144)] (by decide +kernel)
theorem g86 : Good adj 6 (mems 537024) := directRow adj mems 6 537024 0 537024 0 [] (by decide +kernel)
theorem g87 : Good adj 6 (mems 543110) := directRow adj mems 6 543110 1048576 540932 1048576 [(20,78081)] (by decide +kernel)
theorem g88 : Good adj 6 (mems 547200) := directRow adj mems 6 547200 0 547200 0 [] (by decide +kernel)
theorem g89 : Good adj 6 (mems 549250) := directRow adj mems 6 549250 0 549250 0 [] (by decide +kernel)
theorem g90 : Good adj 6 (mems 553344) := directRow adj mems 6 553344 0 553344 0 [] (by decide +kernel)
theorem g91 : Good adj 6 (mems 559260) := directRow adj mems 6 559260 8192 557200 8192 [(13,282784)] (by decide +kernel)
theorem g92 : Good adj 6 (mems 563336) := directRow adj mems 6 563336 0 563336 0 [] (by decide +kernel)
theorem g93 : Good adj 6 (mems 565392) := directRow adj mems 6 565392 0 565392 0 [] (by decide +kernel)
theorem g94 : Good adj 6 (mems 575620) := directRow adj mems 6 575620 0 575620 0 [] (by decide +kernel)
theorem g95 : Good adj 6 (mems 579712) := directRow adj mems 6 579712 0 579712 0 [] (by decide +kernel)
theorem g96 : Good adj 6 (mems 592154) := directRow adj mems 6 592154 262144 589834 262144 [(18,45697)] (by decide +kernel)
theorem g97 : Good adj 6 (mems 596232) := directRow adj mems 6 596232 0 596232 0 [] (by decide +kernel)
theorem g98 : Good adj 6 (mems 598290) := directRow adj mems 6 598290 0 598290 0 [] (by decide +kernel)
theorem g99 : Good adj 6 (mems 608514) := directRow adj mems 6 608514 0 608514 0 [] (by decide +kernel)
theorem g100 : Good adj 6 (mems 612608) := directRow adj mems 6 612608 0 612608 0 [] (by decide +kernel)
theorem g101 : Good adj 6 (mems 614658) := directRow adj mems 6 614658 0 614658 0 [] (by decide +kernel)
theorem g102 : Good adj 6 (mems 624664) := directRow adj mems 6 624664 0 624664 0 [] (by decide +kernel)
theorem g103 : Good adj 6 (mems 628744) := directRow adj mems 6 628744 0 628744 0 [] (by decide +kernel)
theorem g104 : Good adj 6 (mems 657494) := directRow adj mems 6 657494 4096 657472 4096 [(12,59008)] (by decide +kernel)
theorem g105 : Good adj 6 (mems 661568) := directRow adj mems 6 661568 0 661568 0 [] (by decide +kernel)
theorem g106 : Good adj 6 (mems 663634) := directRow adj mems 6 663634 0 663634 0 [] (by decide +kernel)
theorem g107 : Good adj 6 (mems 673798) := directRow adj mems 6 673798 0 673798 0 [] (by decide +kernel)
theorem g108 : Good adj 6 (mems 690196) := directRow adj mems 6 690196 0 690196 0 [] (by decide +kernel)
theorem g109 : Good adj 6 (mems 706564) := directRow adj mems 6 706564 0 706564 0 [] (by decide +kernel)
theorem g110 : Good adj 6 (mems 722962) := directRow adj mems 6 722962 0 722962 0 [] (by decide +kernel)
theorem g111 : Good adj 6 (mems 729106) := directRow adj mems 6 729106 0 729106 0 [] (by decide +kernel)
theorem g112 : Good adj 6 (mems 739330) := directRow adj mems 6 739330 0 739330 0 [] (by decide +kernel)
theorem g113 : Good adj 6 (mems 755728) := directRow adj mems 6 755728 0 755728 0 [] (by decide +kernel)
theorem g114 : Good adj 6 (mems 776192) := directRow adj mems 6 776192 64 661504 0 [] (by decide +kernel)
theorem g115 : Good adj 6 (mems 786638) := directRow adj mems 6 786638 65536 786442 65536 [(16,154144)] (by decide +kernel)
theorem g116 : Good adj 6 (mems 790728) := directRow adj mems 6 790728 0 790728 0 [] (by decide +kernel)
theorem g117 : Good adj 6 (mems 794818) := directRow adj mems 6 794818 0 794818 0 [] (by decide +kernel)
theorem g118 : Good adj 6 (mems 798912) := directRow adj mems 6 798912 0 798912 0 [] (by decide +kernel)
theorem g119 : Good adj 6 (mems 802950) := directRow adj mems 6 802950 0 802950 0 [] (by decide +kernel)
theorem g120 : Good adj 6 (mems 811138) := directRow adj mems 6 811138 0 811138 0 [] (by decide +kernel)
theorem g121 : Good adj 6 (mems 819340) := directRow adj mems 6 819340 0 819340 0 [] (by decide +kernel)
theorem g122 : Good adj 6 (mems 823432) := directRow adj mems 6 823432 0 823432 0 [] (by decide +kernel)
theorem g123 : Good adj 6 (mems 835716) := directRow adj mems 6 835716 0 835716 0 [] (by decide +kernel)
theorem g124 : Good adj 6 (mems 848000) := directRow adj mems 6 848000 16 565376 0 [] (by decide +kernel)
theorem g125 : Good adj 6 (mems 851978) := directRow adj mems 6 851978 0 851978 0 [] (by decide +kernel)
theorem g126 : Good adj 6 (mems 917574) := directRow adj mems 6 917574 0 917574 0 [] (by decide +kernel)
theorem g127 : Good adj 6 (mems 925762) := directRow adj mems 6 925762 0 925762 0 [] (by decide +kernel)
theorem g128 : Good adj 6 (mems 933894) := directRow adj mems 6 933894 0 933894 0 [] (by decide +kernel)
theorem g129 : Good adj 6 (mems 1007618) := directRow adj mems 6 1007618 8 851970 0 [] (by decide +kernel)
theorem g130 : Good adj 6 (mems 1050492) := directRow adj mems 6 1050492 12288 1049408 12288 [(12,156162),(13,55936)] (by decide +kernel)
theorem g131 : Good adj 6 (mems 1053544) := directRow adj mems 6 1053544 32768 1053192 32768 [(15,156162)] (by decide +kernel)
theorem g132 : Good adj 6 (mems 1058640) := directRow adj mems 6 1058640 262144 1057856 262144 [(18,104457)] (by decide +kernel)
theorem g133 : Good adj 6 (mems 1061696) := directRow adj mems 6 1061696 0 1061696 0 [] (by decide +kernel)
theorem g134 : Good adj 6 (mems 1066788) := directRow adj mems 6 1066788 524288 1065220 524288 [(19,78081)] (by decide +kernel)
theorem g135 : Good adj 6 (mems 1069856) := directRow adj mems 6 1069856 0 1069856 0 [] (by decide +kernel)
theorem g136 : Good adj 6 (mems 1074944) := directRow adj mems 6 1074944 0 1074944 0 [] (by decide +kernel)
theorem g137 : Good adj 6 (mems 1078016) := directRow adj mems 6 1078016 0 1078016 0 [] (by decide +kernel)
theorem g138 : Good adj 6 (mems 1082908) := directRow adj mems 6 1082908 4096 1081864 4096 [(12,156162)] (by decide +kernel)
theorem g139 : Good adj 6 (mems 1085960) := directRow adj mems 6 1085960 0 1085960 0 [] (by decide +kernel)
theorem g140 : Good adj 6 (mems 1091088) := directRow adj mems 6 1091088 0 1091088 0 [] (by decide +kernel)
theorem g141 : Good adj 6 (mems 1099268) := directRow adj mems 6 1099268 0 1099268 0 [] (by decide +kernel)
theorem g142 : Good adj 6 (mems 1107456) := directRow adj mems 6 1107456 0 1107456 0 [] (by decide +kernel)
theorem g143 : Good adj 6 (mems 1115448) := directRow adj mems 6 1115448 131072 1114160 131072 [(17,45697)] (by decide +kernel)
theorem g144 : Good adj 6 (mems 1118504) := directRow adj mems 6 1118504 0 1118504 0 [] (by decide +kernel)
theorem g145 : Good adj 6 (mems 1123600) := directRow adj mems 6 1123600 0 1123600 0 [] (by decide +kernel)
theorem g146 : Good adj 6 (mems 1131808) := directRow adj mems 6 1131808 0 1131808 0 [] (by decide +kernel)
theorem g147 : Good adj 6 (mems 1134880) := directRow adj mems 6 1134880 0 1134880 0 [] (by decide +kernel)
theorem g148 : Good adj 6 (mems 1139968) := directRow adj mems 6 1139968 0 1139968 0 [] (by decide +kernel)
theorem g149 : Good adj 6 (mems 1147928) := directRow adj mems 6 1147928 0 1147928 0 [] (by decide +kernel)
theorem g150 : Good adj 6 (mems 1156112) := directRow adj mems 6 1156112 0 1156112 0 [] (by decide +kernel)
theorem g151 : Good adj 6 (mems 1180276) := directRow adj mems 6 1180276 65536 1179696 65536 [(16,282784)] (by decide +kernel)
theorem g152 : Good adj 6 (mems 1184352) := directRow adj mems 6 1184352 0 1184352 0 [] (by decide +kernel)
theorem g153 : Good adj 6 (mems 1188432) := directRow adj mems 6 1188432 0 1188432 0 [] (by decide +kernel)
theorem g154 : Good adj 6 (mems 1192512) := directRow adj mems 6 1192512 0 1192512 0 [] (by decide +kernel)
theorem g155 : Good adj 6 (mems 1196580) := directRow adj mems 6 1196580 0 1196580 0 [] (by decide +kernel)
theorem g156 : Good adj 6 (mems 1200672) := directRow adj mems 6 1200672 0 1200672 0 [] (by decide +kernel)
theorem g157 : Good adj 6 (mems 1212948) := directRow adj mems 6 1212948 0 1212948 0 [] (by decide +kernel)
theorem g158 : Good adj 6 (mems 1221136) := directRow adj mems 6 1221136 0 1221136 0 [] (by decide +kernel)
theorem g159 : Good adj 6 (mems 1229316) := directRow adj mems 6 1229316 0 1229316 0 [] (by decide +kernel)
theorem g160 : Good adj 6 (mems 1241600) := directRow adj mems 6 1241600 2 156160 0 [] (by decide +kernel)
theorem g161 : Good adj 6 (mems 1245232) := directRow adj mems 6 1245232 0 1245232 0 [] (by decide +kernel)
theorem g162 : Good adj 6 (mems 1311852) := directRow adj mems 6 1311852 8192 1311808 8192 [(13,55936)] (by decide +kernel)
theorem g163 : Good adj 6 (mems 1314920) := directRow adj mems 6 1314920 0 1314920 0 [] (by decide +kernel)
theorem g164 : Good adj 6 (mems 1320000) := directRow adj mems 6 1320000 0 1320000 0 [] (by decide +kernel)
theorem g165 : Good adj 6 (mems 1328164) := directRow adj mems 6 1328164 0 1328164 0 [] (by decide +kernel)
theorem g166 : Good adj 6 (mems 1344524) := directRow adj mems 6 1344524 0 1344524 0 [] (by decide +kernel)
theorem g167 : Good adj 6 (mems 1360900) := directRow adj mems 6 1360900 0 1360900 0 [] (by decide +kernel)
theorem g168 : Good adj 6 (mems 1377320) := directRow adj mems 6 1377320 0 1377320 0 [] (by decide +kernel)
theorem g169 : Good adj 6 (mems 1380392) := directRow adj mems 6 1380392 0 1380392 0 [] (by decide +kernel)
theorem g170 : Good adj 6 (mems 1393696) := directRow adj mems 6 1393696 0 1393696 0 [] (by decide +kernel)
theorem g171 : Good adj 6 (mems 1410056) := directRow adj mems 6 1410056 0 1410056 0 [] (by decide +kernel)
theorem g172 : Good adj 6 (mems 1434624) := directRow adj mems 6 1434624 64 1319936 0 [] (by decide +kernel)
theorem g173 : Good adj 6 (mems 1441892) := directRow adj mems 6 1441892 0 1441892 0 [] (by decide +kernel)
theorem g174 : Good adj 6 (mems 1445984) := directRow adj mems 6 1445984 0 1445984 0 [] (by decide +kernel)
theorem g175 : Good adj 6 (mems 1458212) := directRow adj mems 6 1458212 0 1458212 0 [] (by decide +kernel)
theorem g176 : Good adj 6 (mems 1527840) := directRow adj mems 6 1527840 16 1245216 0 [] (by decide +kernel)
theorem g177 : Good adj 6 (mems 1573212) := directRow adj mems 6 1573212 16384 1573124 16384 [(14,45697)] (by decide +kernel)
theorem g178 : Good adj 6 (mems 1577288) := directRow adj mems 6 1577288 0 1577288 0 [] (by decide +kernel)
theorem g179 : Good adj 6 (mems 1581392) := directRow adj mems 6 1581392 0 1581392 0 [] (by decide +kernel)
theorem g180 : Good adj 6 (mems 1585472) := directRow adj mems 6 1585472 0 1585472 0 [] (by decide +kernel)
theorem g181 : Good adj 6 (mems 1589508) := directRow adj mems 6 1589508 0 1589508 0 [] (by decide +kernel)
theorem g182 : Good adj 6 (mems 1605660) := directRow adj mems 6 1605660 0 1605660 0 [] (by decide +kernel)
theorem g183 : Good adj 6 (mems 1638680) := directRow adj mems 6 1638680 0 1638680 0 [] (by decide +kernel)
theorem g184 : Good adj 6 (mems 1642760) := directRow adj mems 6 1642760 0 1642760 0 [] (by decide +kernel)
theorem g185 : Good adj 6 (mems 1646864) := directRow adj mems 6 1646864 0 1646864 0 [] (by decide +kernel)
theorem g186 : Good adj 6 (mems 1667328) := directRow adj mems 6 1667328 1 78080 0 [] (by decide +kernel)
theorem g187 : Good adj 6 (mems 1671192) := directRow adj mems 6 1671192 0 1671192 0 [] (by decide +kernel)
theorem g188 : Good adj 6 (mems 1704020) := directRow adj mems 6 1704020 0 1704020 0 [] (by decide +kernel)
theorem g189 : Good adj 6 (mems 1712208) := directRow adj mems 6 1712208 0 1712208 0 [] (by decide +kernel)
theorem g190 : Good adj 6 (mems 1736724) := directRow adj mems 6 1736724 0 1736724 0 [] (by decide +kernel)
theorem g191 : Good adj 6 (mems 1810448) := directRow adj mems 6 1810448 32 1245200 0 [] (by decide +kernel)
theorem g192 : Good adj 6 (mems 1835084) := directRow adj mems 6 1835084 0 1835084 0 [] (by decide +kernel)
theorem g193 : Good adj 6 (mems 1839176) := directRow adj mems 6 1839176 0 1839176 0 [] (by decide +kernel)
theorem g194 : Good adj 6 (mems 1867788) := directRow adj mems 6 1867788 0 1867788 0 [] (by decide +kernel)
theorem g195 : Good adj 6 (mems 1937416) := directRow adj mems 6 1937416 2 851976 0 [] (by decide +kernel)
theorem g196 : Good adj 6 (mems 1966148) := directRow adj mems 6 1966148 0 1966148 0 [] (by decide +kernel)
theorem g197 : Good adj 6 (mems 1978432) := directRow adj mems 6 1978432 1024 1318976 0 [] (by decide +kernel)
theorem g198 : Good adj 6 (mems 2015236) := directRow adj mems 6 2015236 1 425988 0 [] (by decide +kernel)
theorem g199 : Good adj 6 (mems 1036288) := directRow adj mems 6 1036288 16 753664 0 [] (by decide +kernel)
theorem g200 : Good adj 6 (mems 1044480) := pivotRow adj mems 6 1044480 12 819200 0 [] 13 1036288 (by decide +kernel) g199
theorem g201 : Good adj 6 (mems 2093056) := pivotRow adj mems 6 2093056 131 270336 0 [] 20 1044480 (by decide +kernel) g200
theorem rootsSafe (i : Fin 197) : Safe 6 (zone i) := by
  fin_cases i
  · exact (fromGood g3)
  · exact (fromGood g4)
  · exact (fromGood g5)
  · exact (fromGood g6)
  · exact (fromGood g7)
  · exact (fromGood g8)
  · exact (fromGood g9)
  · exact (fromGood g10)
  · exact (fromGood g11)
  · exact (fromGood g12)
  · exact (fromGood g13)
  · exact (fromGood g14)
  · exact (fromGood g15)
  · exact (fromGood g16)
  · exact (fromGood g17)
  · exact (fromGood g18)
  · exact (fromGood g19)
  · exact (fromGood g20)
  · exact (fromGood g21)
  · exact (fromGood g22)
  · exact (fromGood g23)
  · exact (fromGood g24)
  · exact (fromGood g25)
  · exact (fromGood g26)
  · exact (fromGood g27)
  · exact (fromGood g28)
  · exact (fromGood g29)
  · exact (fromGood g30)
  · exact (fromGood g31)
  · exact (fromGood g32)
  · exact (fromGood g33)
  · exact (fromGood g34)
  · exact (fromGood g35)
  · exact (fromGood g36)
  · exact (fromGood g37)
  · exact (fromGood g38)
  · exact (fromGood g39)
  · exact (fromGood g40)
  · exact (fromGood g41)
  · exact (fromGood g42)
  · exact (fromGood g43)
  · exact (fromGood g44)
  · exact (fromGood g45)
  · exact (fromGood g46)
  · exact (fromGood g47)
  · exact (fromGood g48)
  · exact (fromGood g49)
  · exact (fromGood g50)
  · exact (fromGood g51)
  · exact (fromGood g52)
  · exact (fromGood g53)
  · exact (fromGood g54)
  · exact (fromGood g55)
  · exact (fromGood g56)
  · exact (fromGood g57)
  · exact (fromGood g58)
  · exact (fromGood g59)
  · exact (fromGood g60)
  · exact (fromGood g61)
  · exact (fromGood g62)
  · exact (fromGood g63)
  · exact (fromGood g64)
  · exact (fromGood g65)
  · exact (fromGood g66)
  · exact (fromGood g67)
  · exact (fromGood g68)
  · exact (fromGood g69)
  · exact (fromGood g70)
  · exact (fromGood g71)
  · exact (fromGood g72)
  · exact (fromGood g73)
  · exact (fromGood g74)
  · exact (fromGood g75)
  · exact (fromGood g76)
  · exact (fromGood g77)
  · exact (fromGood g78)
  · exact (fromGood g79)
  · exact (fromGood g80)
  · exact (fromGood g81)
  · exact (fromGood g82)
  · exact (fromGood g83)
  · exact (fromGood g84)
  · exact (fromGood g85)
  · exact (fromGood g86)
  · exact (fromGood g87)
  · exact (fromGood g88)
  · exact (fromGood g89)
  · exact (fromGood g90)
  · exact (fromGood g91)
  · exact (fromGood g92)
  · exact (fromGood g93)
  · exact (fromGood g94)
  · exact (fromGood g95)
  · exact (fromGood g96)
  · exact (fromGood g97)
  · exact (fromGood g98)
  · exact (fromGood g99)
  · exact (fromGood g100)
  · exact (fromGood g101)
  · exact (fromGood g102)
  · exact (fromGood g103)
  · exact (fromGood g104)
  · exact (fromGood g105)
  · exact (fromGood g106)
  · exact (fromGood g107)
  · exact (fromGood g108)
  · exact (fromGood g109)
  · exact (fromGood g110)
  · exact (fromGood g111)
  · exact (fromGood g112)
  · exact (fromGood g113)
  · exact (fromGood g114)
  · exact (fromGood g115)
  · exact (fromGood g116)
  · exact (fromGood g117)
  · exact (fromGood g118)
  · exact (fromGood g119)
  · exact (fromGood g120)
  · exact (fromGood g121)
  · exact (fromGood g122)
  · exact (fromGood g123)
  · exact (fromGood g124)
  · exact (fromGood g125)
  · exact (fromGood g126)
  · exact (fromGood g127)
  · exact (fromGood g128)
  · exact (fromGood g129)
  · exact (fromGood g130)
  · exact (fromGood g131)
  · exact (fromGood g132)
  · exact (fromGood g133)
  · exact (fromGood g134)
  · exact (fromGood g135)
  · exact (fromGood g136)
  · exact (fromGood g137)
  · exact (fromGood g138)
  · exact (fromGood g139)
  · exact (fromGood g140)
  · exact (fromGood g141)
  · exact (fromGood g142)
  · exact (fromGood g143)
  · exact (fromGood g144)
  · exact (fromGood g145)
  · exact (fromGood g146)
  · exact (fromGood g147)
  · exact (fromGood g148)
  · exact (fromGood g149)
  · exact (fromGood g150)
  · exact (fromGood g151)
  · exact (fromGood g152)
  · exact (fromGood g153)
  · exact (fromGood g154)
  · exact (fromGood g155)
  · exact (fromGood g156)
  · exact (fromGood g157)
  · exact (fromGood g158)
  · exact (fromGood g159)
  · exact (fromGood g160)
  · exact (fromGood g161)
  · exact (fromGood g162)
  · exact (fromGood g163)
  · exact (fromGood g164)
  · exact (fromGood g165)
  · exact (fromGood g166)
  · exact (fromGood g167)
  · exact (fromGood g168)
  · exact (fromGood g169)
  · exact (fromGood g170)
  · exact (fromGood g171)
  · exact (fromGood g172)
  · exact (fromGood g173)
  · exact (fromGood g174)
  · exact (fromGood g175)
  · exact (fromGood g176)
  · exact (fromGood g177)
  · exact (fromGood g178)
  · exact (fromGood g179)
  · exact (fromGood g180)
  · exact (fromGood g181)
  · exact (fromGood g182)
  · exact (fromGood g183)
  · exact (fromGood g184)
  · exact (fromGood g185)
  · exact (fromGood g186)
  · exact (fromGood g187)
  · exact (fromGood g188)
  · exact (fromGood g189)
  · exact (fromGood g190)
  · exact (fromGood g191)
  · exact (fromGood g192)
  · exact (fromGood g193)
  · exact (fromGood g194)
  · exact (fromGood g195)
  · exact (fromGood g196)
  · exact (fromGood g197)
  · exact (fromGood g198)
  · exact (fromGood g201)
end Level6
namespace Level5
theorem g0 : Good adj 5 (mems 3818) := directRow adj mems 5 3818 40960 1664 40960 [(13,312452),(15,29568)] (by decide +kernel)
theorem g1 : Good adj 5 (mems 3834) := pivotRow adj mems 5 3834 20480 2720 20480 [(12,182788),(14,45697)] 4 3818 (by decide +kernel) g0
theorem g2 : Good adj 5 (mems 4090) := pivotRow adj mems 5 4090 425984 0 0 [] 8 3834 (by decide +kernel) g1
theorem g3 : Good adj 5 (mems 4094) := pivotRow adj mems 5 4094 77824 256 0 [] 2 4090 (by decide +kernel) g2
theorem g4 : Good adj 5 (mems 3569) := directRow adj mems 5 3569 49152 3200 49152 [(14,563336),(15,156162)] (by decide +kernel)
theorem g5 : Good adj 5 (mems 3573) := pivotRow adj mems 5 3573 12288 449 12288 [(12,156162),(13,299145)] 2 3569 (by decide +kernel) g4
theorem g6 : Good adj 5 (mems 4085) := pivotRow adj mems 5 4085 851968 0 0 [] 9 3573 (by decide +kernel) g5
theorem g7 : Good adj 5 (mems 4093) := pivotRow adj mems 5 4093 155648 512 0 [] 3 4085 (by decide +kernel) g6
theorem g8 : Good adj 5 (mems 3770) := directRow adj mems 5 3770 135168 2592 135168 [(12,182788),(17,78081)] (by decide +kernel)
theorem g9 : Good adj 5 (mems 3771) := pivotRow adj mems 5 3771 1572864 24 0 [] 0 3770 (by decide +kernel) g8
theorem g10 : Good adj 5 (mems 4027) := pivotRow adj mems 5 4027 425984 1 32768 [(15,405569)] 8 3771 (by decide +kernel) g9
theorem g11 : Good adj 5 (mems 4091) := pivotRow adj mems 5 4091 114688 3072 65536 [(16,706564)] 6 4027 (by decide +kernel) g10
theorem g12 : Good adj 5 (mems 4087) := pivotRow adj mems 5 4087 1085440 512 0 [] 1 4085 (by decide +kernel) g6
theorem g13 : Good adj 5 (mems 3915) := directRow adj mems 5 3915 49152 3584 49152 [(14,565392),(15,154144)] (by decide +kernel)
theorem g14 : Good adj 5 (mems 3919) := pivotRow adj mems 5 3919 12288 833 12288 [(12,172561),(13,282784)] 2 3915 (by decide +kernel) g13
theorem g15 : Good adj 5 (mems 4047) := pivotRow adj mems 5 4047 1245184 0 0 [] 7 3919 (by decide +kernel) g14
theorem g16 : Good adj 5 (mems 4079) := pivotRow adj mems 5 4079 565248 128 0 [] 5 4047 (by decide +kernel) g15
theorem g17 : Good adj 5 (mems 4063) := pivotRow adj mems 5 4063 282624 128 0 [] 4 4047 (by decide +kernel) g15
theorem g18 : Good adj 5 (mems 4031) := pivotRow adj mems 5 4031 77824 257 65536 [(16,405569)] 2 4027 (by decide +kernel) g10
theorem g19 : Good adj 5 (mems 3387) := directRow adj mems 5 3387 20480 2336 20480 [(12,182788),(14,537024)] (by decide +kernel)
theorem g20 : Good adj 5 (mems 3899) := pivotRow adj mems 5 3899 786432 10 0 [] 9 3387 (by decide +kernel) g19
theorem g21 : Good adj 5 (mems 3963) := pivotRow adj mems 5 3963 114688 3072 65536 [(16,312452)] 6 3899 (by decide +kernel) g20
theorem g22 : Good adj 5 (mems 3967) := pivotRow adj mems 5 3967 77824 257 65536 [(16,307329)] 2 3963 (by decide +kernel) g21
theorem g23 : Good adj 5 (mems 3835) := pivotRow adj mems 5 3835 1589248 0 0 [] 0 3834 (by decide +kernel) g1
theorem g24 : Good adj 5 (mems 3839) := pivotRow adj mems 5 3839 77824 1 0 [] 2 3835 (by decide +kernel) g23
theorem g25 : Good adj 5 (mems 3515) := pivotRow adj mems 5 3515 1179648 48 0 [] 7 3387 (by decide +kernel) g19
theorem g26 : Good adj 5 (mems 3579) := pivotRow adj mems 5 3579 114688 3072 65536 [(16,182788)] 6 3515 (by decide +kernel) g25
theorem g27 : Good adj 5 (mems 3583) := pivotRow adj mems 5 3583 77824 257 65536 [(16,176641)] 2 3579 (by decide +kernel) g26
theorem g28 : Good adj 5 (mems 951) := directRow adj mems 5 951 36864 641 36864 [(12,59008),(15,143937)] (by decide +kernel)
theorem g29 : Good adj 5 (mems 2999) := pivotRow adj mems 5 2999 1310720 36 0 [] 11 951 (by decide +kernel) g28
theorem g30 : Good adj 5 (mems 3063) := pivotRow adj mems 5 3063 114688 2048 16384 [(14,628744)] 6 2999 (by decide +kernel) g29
theorem g31 : Good adj 5 (mems 3071) := pivotRow adj mems 5 3071 155648 514 131072 [(17,353282)] 3 3063 (by decide +kernel) g30
theorem g32 : Good adj 5 (mems 943) := directRow adj mems 5 943 40960 641 40960 [(13,55936),(15,143937)] (by decide +kernel)
theorem g33 : Good adj 5 (mems 1967) := pivotRow adj mems 5 1967 655360 6 0 [] 10 943 (by decide +kernel) g32
theorem g34 : Good adj 5 (mems 2031) := pivotRow adj mems 5 2031 114688 1024 16384 [(14,755728)] 6 1967 (by decide +kernel) g33
theorem g35 : Good adj 5 (mems 2047) := pivotRow adj mems 5 2047 282624 160 262144 [(18,219168)] 4 2031 (by decide +kernel) g34
theorem s36 : Safe 5 (mems 4095) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 4095) (mems 503808) (mems 1) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 4095 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskOne graph live correct (by omega) (mems 2093056) (mems 503808) (mems 4095) stable (by decide +kernel) (by rw [eq]) (by decide +kernel)
    have num : 37+(mems 1).card+2*(mems 503808).card+1 ≤ 41+(mems 0).card+(masks adj (mems 503808) (mems 4095)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 4095).erase 0=mems 4094 := by decide +kernel
      change Safe 5 ((mems 4095).erase (0 : V))
      rw [eq]; exact (fromGood g3)
    · intro _; have eq : (mems 4095).erase 1=mems 4093 := by decide +kernel
      change Safe 5 ((mems 4095).erase (1 : V))
      rw [eq]; exact (fromGood g7)
    · intro _; have eq : (mems 4095).erase 2=mems 4091 := by decide +kernel
      change Safe 5 ((mems 4095).erase (2 : V))
      rw [eq]; exact (fromGood g11)
    · intro _; have eq : (mems 4095).erase 3=mems 4087 := by decide +kernel
      change Safe 5 ((mems 4095).erase (3 : V))
      rw [eq]; exact (fromGood g12)
    · intro _; have eq : (mems 4095).erase 4=mems 4079 := by decide +kernel
      change Safe 5 ((mems 4095).erase (4 : V))
      rw [eq]; exact (fromGood g16)
    · intro _; have eq : (mems 4095).erase 5=mems 4063 := by decide +kernel
      change Safe 5 ((mems 4095).erase (5 : V))
      rw [eq]; exact (fromGood g17)
    · intro _; have eq : (mems 4095).erase 6=mems 4031 := by decide +kernel
      change Safe 5 ((mems 4095).erase (6 : V))
      rw [eq]; exact (fromGood g18)
    · intro _; have eq : (mems 4095).erase 7=mems 3967 := by decide +kernel
      change Safe 5 ((mems 4095).erase (7 : V))
      rw [eq]; exact (fromGood g22)
    · intro _; have eq : (mems 4095).erase 8=mems 3839 := by decide +kernel
      change Safe 5 ((mems 4095).erase (8 : V))
      rw [eq]; exact (fromGood g24)
    · intro _; have eq : (mems 4095).erase 9=mems 3583 := by decide +kernel
      change Safe 5 ((mems 4095).erase (9 : V))
      rw [eq]; exact (fromGood g27)
    · intro _; have eq : (mems 4095).erase 10=mems 3071 := by decide +kernel
      change Safe 5 ((mems 4095).erase (10 : V))
      rw [eq]; exact (fromGood g31)
    · intro _; have eq : (mems 4095).erase 11=mems 2047 := by decide +kernel
      change Safe 5 ((mems 4095).erase (11 : V))
      rw [eq]; exact (fromGood g35)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g37 : Good adj 5 (mems 7137) := directRow adj mems 5 7137 98304 6145 98304 [(15,204819),(16,425989)] (by decide +kernel)
theorem g38 : Good adj 5 (mems 7145) := pivotRow adj mems 5 7145 24576 4992 24576 [(13,312452),(14,565392)] 3 7137 (by decide +kernel) g37
theorem g39 : Good adj 5 (mems 10179) := directRow adj mems 5 10179 98304 9217 98304 [(15,202785),(16,425989)] (by decide +kernel)
theorem g40 : Good adj 5 (mems 10195) := pivotRow adj mems 5 10195 20480 9088 20480 [(12,182788),(14,563336)] 4 10179 (by decide +kernel) g39
theorem g41 : Good adj 5 (mems 13249) := directRow adj mems 5 13249 65536 12545 65536 [(16,409638)] (by decide +kernel)
theorem g42 : Good adj 5 (mems 20386) := directRow adj mems 5 20386 163840 18944 163840 [(15,143937),(17,104457)] (by decide +kernel)
theorem g43 : Good adj 5 (mems 20390) := pivotRow adj mems 5 20390 12288 17280 12288 [(12,172561),(13,299145)] 2 20386 (by decide +kernel) g42
theorem g44 : Good adj 5 (mems 23456) := directRow adj mems 5 23456 262144 20640 262144 [(18,107537)] (by decide +kernel)
theorem g45 : Good adj 5 (mems 26498) := directRow adj mems 5 26498 131072 25090 131072 [(17,104457)] (by decide +kernel)
theorem g46 : Good adj 5 (mems 29568) := directRow adj mems 5 29568 4 17280 4 [(2,68923)] (by decide +kernel)
theorem g47 : Good adj 5 (mems 36505) := directRow adj mems 5 36505 147456 35328 147456 [(14,661568),(17,88352)] (by decide +kernel)
theorem g48 : Good adj 5 (mems 36509) := pivotRow adj mems 5 36509 12288 33409 12288 [(12,156162),(13,282784)] 2 36505 (by decide +kernel) g47
theorem g49 : Good adj 5 (mems 39561) := directRow adj mems 5 39561 1048576 37384 1048576 [(20,91394)] (by decide +kernel)
theorem g50 : Good adj 5 (mems 42641) := directRow adj mems 5 42641 524288 41104 524288 [(19,88352)] (by decide +kernel)
theorem g51 : Good adj 5 (mems 45697) := directRow adj mems 5 45697 2 8833 2 [(1,1050492)] (by decide +kernel)
theorem g52 : Good adj 5 (mems 52868) := directRow adj mems 5 52868 65536 52224 65536 [(16,397409)] (by decide +kernel)
theorem g53 : Good adj 5 (mems 55936) := directRow adj mems 5 55936 2 19072 2 [(1,1050492)] (by decide +kernel)
theorem g54 : Good adj 5 (mems 59008) := directRow adj mems 5 59008 8 34432 8 [(3,133751)] (by decide +kernel)
theorem g55 : Good adj 5 (mems 62080) := directRow adj mems 5 62080 2 25216 2 [(1,1050492)] (by decide +kernel)
theorem g56 : Good adj 5 (mems 68907) := directRow adj mems 5 68907 40960 66561 40960 [(13,312452),(15,143937)] (by decide +kernel)
theorem g57 : Good adj 5 (mems 68923) := pivotRow adj mems 5 68923 20480 67872 20480 [(12,182788),(14,537024)] 4 68907 (by decide +kernel) g56
theorem g58 : Good adj 5 (mems 71977) := directRow adj mems 5 71977 8192 69889 8192 [(13,312452)] (by decide +kernel)
theorem g59 : Good adj 5 (mems 75027) := directRow adj mems 5 75027 4096 73985 4096 [(12,182788)] (by decide +kernel)
theorem g60 : Good adj 5 (mems 78081) := directRow adj mems 5 78081 0 78081 0 [] (by decide +kernel)
theorem g61 : Good adj 5 (mems 85282) := directRow adj mems 5 85282 32768 84992 32768 [(15,143937)] (by decide +kernel)
theorem g62 : Good adj 5 (mems 88352) := directRow adj mems 5 88352 4 18720 4 [(2,10195)] (by decide +kernel)
theorem g63 : Good adj 5 (mems 91394) := directRow adj mems 5 91394 4 17666 4 [(2,7145)] (by decide +kernel)
theorem g64 : Good adj 5 (mems 101401) := directRow adj mems 5 101401 16384 101376 16384 [(14,537024)] (by decide +kernel)
theorem g65 : Good adj 5 (mems 104457) := directRow adj mems 5 104457 2 67593 2 [(1,1050492)] (by decide +kernel)
theorem g66 : Good adj 5 (mems 107537) := directRow adj mems 5 107537 4 33809 4 [(2,7145)] (by decide +kernel)
theorem g67 : Good adj 5 (mems 117760) := directRow adj mems 5 117760 0 117760 0 [] (by decide +kernel)
theorem g68 : Good adj 5 (mems 133747) := directRow adj mems 5 133747 49152 133632 49152 [(14,563336),(15,29568)] (by decide +kernel)
theorem g69 : Good adj 5 (mems 133751) := pivotRow adj mems 5 133751 12288 131649 12288 [(12,59008),(13,299145)] 2 133747 (by decide +kernel) g68
theorem g70 : Good adj 5 (mems 137825) := directRow adj mems 5 137825 524288 137280 524288 [(19,91394)] (by decide +kernel)
theorem g71 : Good adj 5 (mems 139859) := directRow adj mems 5 139859 16384 139778 16384 [(14,563336)] (by decide +kernel)
theorem g72 : Good adj 5 (mems 143937) := directRow adj mems 5 143937 4 131649 4 [(2,68923)] (by decide +kernel)
theorem g73 : Good adj 5 (mems 150054) := directRow adj mems 5 150054 8192 147970 8192 [(13,299145)] (by decide +kernel)
theorem g74 : Good adj 5 (mems 154144) := directRow adj mems 5 154144 8 6688 8 [(3,10195)] (by decide +kernel)
theorem g75 : Good adj 5 (mems 156162) := directRow adj mems 5 156162 0 156162 0 [] (by decide +kernel)
theorem g76 : Good adj 5 (mems 166421) := directRow adj mems 5 166421 262144 163845 262144 [(18,78081)] (by decide +kernel)
theorem g77 : Good adj 5 (mems 170497) := directRow adj mems 5 170497 2 133633 2 [(1,1050492)] (by decide +kernel)
theorem g78 : Good adj 5 (mems 172561) := directRow adj mems 5 172561 8 33297 8 [(3,20390)] (by decide +kernel)
theorem g79 : Good adj 5 (mems 176641) := directRow adj mems 5 176641 2 139777 2 [(1,1050492)] (by decide +kernel)
theorem g80 : Good adj 5 (mems 182788) := directRow adj mems 5 182788 8 35332 8 [(3,10195)] (by decide +kernel)
theorem g81 : Good adj 5 (mems 186880) := directRow adj mems 5 186880 2 150016 2 [(1,1050492)] (by decide +kernel)
theorem g82 : Good adj 5 (mems 198707) := directRow adj mems 5 198707 1048576 196656 1048576 [(20,29568)] (by decide +kernel)
theorem g83 : Good adj 5 (mems 202785) := directRow adj mems 5 202785 4 133153 4 [(2,10195)] (by decide +kernel)
theorem g84 : Good adj 5 (mems 204819) := directRow adj mems 5 204819 4 131091 4 [(2,7145)] (by decide +kernel)
theorem g85 : Good adj 5 (mems 215074) := directRow adj mems 5 215074 8 67618 8 [(3,10195)] (by decide +kernel)
theorem g86 : Good adj 5 (mems 219168) := directRow adj mems 5 219168 4 149536 4 [(2,10195)] (by decide +kernel)
theorem g87 : Good adj 5 (mems 231441) := directRow adj mems 5 231441 64 133137 64 [(6,20390)] (by decide +kernel)
theorem g88 : Good adj 5 (mems 235521) := directRow adj mems 5 235521 2 198657 2 [(1,1050492)] (by decide +kernel)
theorem g89 : Good adj 5 (mems 237585) := directRow adj mems 5 237585 4 163857 4 [(2,7145)] (by decide +kernel)
theorem g90 : Good adj 5 (mems 263403) := directRow adj mems 5 263403 49152 263296 49152 [(14,565392),(15,29568)] (by decide +kernel)
theorem g91 : Good adj 5 (mems 263407) := pivotRow adj mems 5 263407 12288 262337 12288 [(12,172561),(13,55936)] 2 263403 (by decide +kernel) g90
theorem g92 : Good adj 5 (mems 266473) := directRow adj mems 5 266473 16384 266400 16384 [(14,565392)] (by decide +kernel)
theorem g93 : Good adj 5 (mems 271555) := directRow adj mems 5 271555 1048576 271424 1048576 [(20,88352)] (by decide +kernel)
theorem g94 : Good adj 5 (mems 274625) := directRow adj mems 5 274625 4 262337 4 [(2,68923)] (by decide +kernel)
theorem g95 : Good adj 5 (mems 279718) := directRow adj mems 5 279718 4096 278688 4096 [(12,172561)] (by decide +kernel)
theorem g96 : Good adj 5 (mems 282784) := directRow adj mems 5 282784 0 282784 0 [] (by decide +kernel)
theorem g97 : Good adj 5 (mems 287874) := directRow adj mems 5 287874 8 263298 8 [(3,133751)] (by decide +kernel)
theorem g98 : Good adj 5 (mems 296077) := directRow adj mems 5 296077 131072 294917 131072 [(17,78081)] (by decide +kernel)
theorem g99 : Good adj 5 (mems 299145) := directRow adj mems 5 299145 2 262281 2 [(1,1050492)] (by decide +kernel)
theorem g100 : Good adj 5 (mems 304257) := directRow adj mems 5 304257 32 263297 32 [(5,526814)] (by decide +kernel)
theorem g101 : Good adj 5 (mems 307329) := directRow adj mems 5 307329 2 270465 2 [(1,1050492)] (by decide +kernel)
theorem g102 : Good adj 5 (mems 312452) := directRow adj mems 5 312452 16 33924 16 [(4,7145)] (by decide +kernel)
theorem g103 : Good adj 5 (mems 320640) := directRow adj mems 5 320640 8 296064 8 [(3,133751)] (by decide +kernel)
theorem g104 : Good adj 5 (mems 328747) := directRow adj mems 5 328747 524288 327690 524288 [(19,29568)] (by decide +kernel)
theorem g105 : Good adj 5 (mems 331817) := directRow adj mems 5 331817 4 262185 4 [(2,10195)] (by decide +kernel)
theorem g106 : Good adj 5 (mems 336899) := directRow adj mems 5 336899 4 263171 4 [(2,7145)] (by decide +kernel)
theorem g107 : Good adj 5 (mems 345122) := directRow adj mems 5 345122 16 66594 16 [(4,7145)] (by decide +kernel)
theorem g108 : Good adj 5 (mems 353282) := directRow adj mems 5 353282 4 279554 4 [(2,7145)] (by decide +kernel)
theorem g109 : Good adj 5 (mems 361481) := directRow adj mems 5 361481 64 263177 64 [(6,20390)] (by decide +kernel)
theorem g110 : Good adj 5 (mems 364553) := directRow adj mems 5 364553 2 327689 2 [(1,1050492)] (by decide +kernel)
theorem g111 : Good adj 5 (mems 369665) := directRow adj mems 5 369665 4 295937 4 [(2,7145)] (by decide +kernel)
theorem g112 : Good adj 5 (mems 393319) := directRow adj mems 5 393319 32768 393221 32768 [(15,29568)] (by decide +kernel)
theorem g113 : Good adj 5 (mems 397409) := directRow adj mems 5 397409 16 131169 16 [(4,20390)] (by decide +kernel)
theorem g114 : Good adj 5 (mems 401475) := directRow adj mems 5 401475 8 262211 8 [(3,20390)] (by decide +kernel)
theorem g115 : Good adj 5 (mems 405569) := directRow adj mems 5 405569 4 393281 4 [(2,68923)] (by decide +kernel)
theorem g116 : Good adj 5 (mems 409638) := directRow adj mems 5 409638 8 262182 8 [(3,10195)] (by decide +kernel)
theorem g117 : Good adj 5 (mems 425989) := directRow adj mems 5 425989 0 425989 0 [] (by decide +kernel)
theorem g118 : Good adj 5 (mems 458787) := directRow adj mems 5 458787 128 262179 128 [(7,1050492)] (by decide +kernel)
theorem g119 : Good adj 5 (mems 462881) := directRow adj mems 5 462881 4 393249 4 [(2,10195)] (by decide +kernel)
theorem g120 : Good adj 5 (mems 466947) := directRow adj mems 5 466947 4 393219 4 [(2,7145)] (by decide +kernel)
theorem g121 : Good adj 5 (mems 475170) := directRow adj mems 5 475170 8 327714 8 [(3,10195)] (by decide +kernel)
theorem g122 : Good adj 5 (mems 503809) := directRow adj mems 5 503809 260 1 0 [] (by decide +kernel)
theorem g123 : Good adj 5 (mems 526810) := directRow adj mems 5 526810 49152 526464 49152 [(14,45697),(15,154144)] (by decide +kernel)
theorem g124 : Good adj 5 (mems 526814) := pivotRow adj mems 5 526814 12288 524736 12288 [(12,59008),(13,282784)] 2 526810 (by decide +kernel) g123
theorem g125 : Good adj 5 (mems 530888) := directRow adj mems 5 530888 131072 530496 131072 [(17,107537)] (by decide +kernel)
theorem g126 : Good adj 5 (mems 532946) := directRow adj mems 5 532946 32768 532624 32768 [(15,154144)] (by decide +kernel)
theorem g127 : Good adj 5 (mems 537024) := directRow adj mems 5 537024 4 524736 4 [(2,68923)] (by decide +kernel)
theorem g128 : Good adj 5 (mems 543110) := directRow adj mems 5 543110 1048576 540932 1048576 [(20,78081)] (by decide +kernel)
theorem g129 : Good adj 5 (mems 547200) := directRow adj mems 5 547200 1 6528 1 [(0,1050492)] (by decide +kernel)
theorem g130 : Good adj 5 (mems 549250) := directRow adj mems 5 549250 1 8578 1 [(0,1050492)] (by decide +kernel)
theorem g131 : Good adj 5 (mems 553344) := directRow adj mems 5 553344 1 12672 1 [(0,1050492)] (by decide +kernel)
theorem g132 : Good adj 5 (mems 559260) := directRow adj mems 5 559260 8192 557200 8192 [(13,282784)] (by decide +kernel)
theorem g133 : Good adj 5 (mems 563336) := directRow adj mems 5 563336 2 526472 2 [(1,1050492)] (by decide +kernel)
theorem g134 : Good adj 5 (mems 565392) := directRow adj mems 5 565392 0 565392 0 [] (by decide +kernel)
theorem g135 : Good adj 5 (mems 575620) := directRow adj mems 5 575620 1 34948 1 [(0,1050492)] (by decide +kernel)
theorem g136 : Good adj 5 (mems 579712) := directRow adj mems 5 579712 1 39040 1 [(0,1050492)] (by decide +kernel)
theorem g137 : Good adj 5 (mems 592154) := directRow adj mems 5 592154 262144 589834 262144 [(18,45697)] (by decide +kernel)
theorem g138 : Good adj 5 (mems 596232) := directRow adj mems 5 596232 4 526600 4 [(2,10195)] (by decide +kernel)
theorem g139 : Good adj 5 (mems 598290) := directRow adj mems 5 598290 4 524562 4 [(2,7145)] (by decide +kernel)
theorem g140 : Good adj 5 (mems 608514) := directRow adj mems 5 608514 1 67842 1 [(0,1050492)] (by decide +kernel)
theorem g141 : Good adj 5 (mems 612608) := directRow adj mems 5 612608 1 71936 1 [(0,1050492)] (by decide +kernel)
theorem g142 : Good adj 5 (mems 614658) := directRow adj mems 5 614658 1 73986 1 [(0,1050492)] (by decide +kernel)
theorem g143 : Good adj 5 (mems 624664) := directRow adj mems 5 624664 32 67608 32 [(5,10195)] (by decide +kernel)
theorem g144 : Good adj 5 (mems 628744) := directRow adj mems 5 628744 2 591880 2 [(1,1050492)] (by decide +kernel)
theorem g145 : Good adj 5 (mems 657494) := directRow adj mems 5 657494 4096 657472 4096 [(12,59008)] (by decide +kernel)
theorem g146 : Good adj 5 (mems 661568) := directRow adj mems 5 661568 0 661568 0 [] (by decide +kernel)
theorem g147 : Good adj 5 (mems 663634) := directRow adj mems 5 663634 8 524370 8 [(3,20390)] (by decide +kernel)
theorem g148 : Good adj 5 (mems 673798) := directRow adj mems 5 673798 1 133126 1 [(0,1050492)] (by decide +kernel)
theorem g149 : Good adj 5 (mems 690196) := directRow adj mems 5 690196 32 133140 32 [(5,10195)] (by decide +kernel)
theorem g150 : Good adj 5 (mems 706564) := directRow adj mems 5 706564 1 165892 1 [(0,1050492)] (by decide +kernel)
theorem g151 : Good adj 5 (mems 722962) := directRow adj mems 5 722962 128 526354 128 [(7,1050492)] (by decide +kernel)
theorem g152 : Good adj 5 (mems 729106) := directRow adj mems 5 729106 4 655378 4 [(2,7145)] (by decide +kernel)
theorem g153 : Good adj 5 (mems 739330) := directRow adj mems 5 739330 1 198658 1 [(0,1050492)] (by decide +kernel)
theorem g154 : Good adj 5 (mems 755728) := directRow adj mems 5 755728 32 198672 32 [(5,10195)] (by decide +kernel)
theorem g155 : Good adj 5 (mems 776192) := directRow adj mems 5 776192 1088 2048 0 [] (by decide +kernel)
theorem g156 : Good adj 5 (mems 786638) := directRow adj mems 5 786638 65536 786442 65536 [(16,154144)] (by decide +kernel)
theorem g157 : Good adj 5 (mems 790728) := directRow adj mems 5 790728 16 524488 16 [(4,20390)] (by decide +kernel)
theorem g158 : Good adj 5 (mems 794818) := directRow adj mems 5 794818 32 262338 32 [(5,36509)] (by decide +kernel)
theorem g159 : Good adj 5 (mems 798912) := directRow adj mems 5 798912 4 786624 4 [(2,68923)] (by decide +kernel)
theorem g160 : Good adj 5 (mems 802950) := directRow adj mems 5 802950 1 262278 1 [(0,1050492)] (by decide +kernel)
theorem g161 : Good adj 5 (mems 811138) := directRow adj mems 5 811138 1 270466 1 [(0,1050492)] (by decide +kernel)
theorem g162 : Good adj 5 (mems 819340) := directRow adj mems 5 819340 32 262284 32 [(5,10195)] (by decide +kernel)
theorem g163 : Good adj 5 (mems 823432) := directRow adj mems 5 823432 2 786568 2 [(1,1050492)] (by decide +kernel)
theorem g164 : Good adj 5 (mems 835716) := directRow adj mems 5 835716 1 295044 1 [(0,1050492)] (by decide +kernel)
theorem g165 : Good adj 5 (mems 848000) := directRow adj mems 5 848000 48 128 0 [] (by decide +kernel)
theorem g166 : Good adj 5 (mems 851978) := directRow adj mems 5 851978 0 851978 0 [] (by decide +kernel)
theorem g167 : Good adj 5 (mems 917574) := directRow adj mems 5 917574 256 524358 256 [(8,36509)] (by decide +kernel)
theorem g168 : Good adj 5 (mems 925762) := directRow adj mems 5 925762 8 786498 8 [(3,20390)] (by decide +kernel)
theorem g169 : Good adj 5 (mems 933894) := directRow adj mems 5 933894 1 393222 1 [(0,1050492)] (by decide +kernel)
theorem g170 : Good adj 5 (mems 1007618) := directRow adj mems 5 1007618 520 2 0 [] (by decide +kernel)
theorem g171 : Good adj 5 (mems 1050488) := directRow adj mems 5 1050488 49152 1050112 49152 [(14,45697),(15,156162)] (by decide +kernel)
theorem g172 : Good adj 5 (mems 1050492) := pivotRow adj mems 5 1050492 12288 1049408 12288 [(12,156162),(13,55936)] 2 1050488 (by decide +kernel) g171
theorem g173 : Good adj 5 (mems 1053544) := directRow adj mems 5 1053544 32768 1053192 32768 [(15,156162)] (by decide +kernel)
theorem g174 : Good adj 5 (mems 1058640) := directRow adj mems 5 1058640 262144 1057856 262144 [(18,104457)] (by decide +kernel)
theorem g175 : Good adj 5 (mems 1061696) := directRow adj mems 5 1061696 2 9024 2 [(1,36509)] (by decide +kernel)
theorem g176 : Good adj 5 (mems 1066788) := directRow adj mems 5 1066788 524288 1065220 524288 [(19,78081)] (by decide +kernel)
theorem g177 : Good adj 5 (mems 1069856) := directRow adj mems 5 1069856 1 4896 1 [(0,526814)] (by decide +kernel)
theorem g178 : Good adj 5 (mems 1074944) := directRow adj mems 5 1074944 1 9984 1 [(0,526814)] (by decide +kernel)
theorem g179 : Good adj 5 (mems 1078016) := directRow adj mems 5 1078016 1 13056 1 [(0,526814)] (by decide +kernel)
theorem g180 : Good adj 5 (mems 1082908) := directRow adj mems 5 1082908 4096 1081864 4096 [(12,156162)] (by decide +kernel)
theorem g181 : Good adj 5 (mems 1085960) := directRow adj mems 5 1085960 0 1085960 0 [] (by decide +kernel)
theorem g182 : Good adj 5 (mems 1091088) := directRow adj mems 5 1091088 2 9744 2 [(1,7145)] (by decide +kernel)
theorem g183 : Good adj 5 (mems 1099268) := directRow adj mems 5 1099268 1 34308 1 [(0,526814)] (by decide +kernel)
theorem g184 : Good adj 5 (mems 1107456) := directRow adj mems 5 1107456 1 42496 1 [(0,526814)] (by decide +kernel)
theorem g185 : Good adj 5 (mems 1115448) := directRow adj mems 5 1115448 131072 1114160 131072 [(17,45697)] (by decide +kernel)
theorem g186 : Good adj 5 (mems 1118504) := directRow adj mems 5 1118504 2 65832 2 [(1,36509)] (by decide +kernel)
theorem g187 : Good adj 5 (mems 1123600) := directRow adj mems 5 1123600 4 1049872 4 [(2,7145)] (by decide +kernel)
theorem g188 : Good adj 5 (mems 1131808) := directRow adj mems 5 1131808 1 66848 1 [(0,526814)] (by decide +kernel)
theorem g189 : Good adj 5 (mems 1134880) := directRow adj mems 5 1134880 1 69920 1 [(0,526814)] (by decide +kernel)
theorem g190 : Good adj 5 (mems 1139968) := directRow adj mems 5 1139968 1 75008 1 [(0,526814)] (by decide +kernel)
theorem g191 : Good adj 5 (mems 1147928) := directRow adj mems 5 1147928 2 66584 2 [(1,7145)] (by decide +kernel)
theorem g192 : Good adj 5 (mems 1156112) := directRow adj mems 5 1156112 2 74768 2 [(1,7145)] (by decide +kernel)
theorem g193 : Good adj 5 (mems 1180276) := directRow adj mems 5 1180276 65536 1179696 65536 [(16,282784)] (by decide +kernel)
theorem g194 : Good adj 5 (mems 1184352) := directRow adj mems 5 1184352 2 131680 2 [(1,36509)] (by decide +kernel)
theorem g195 : Good adj 5 (mems 1188432) := directRow adj mems 5 1188432 8 1049168 8 [(3,20390)] (by decide +kernel)
theorem g196 : Good adj 5 (mems 1192512) := directRow adj mems 5 1192512 2 139840 2 [(1,36509)] (by decide +kernel)
theorem g197 : Good adj 5 (mems 1196580) := directRow adj mems 5 1196580 1 131620 1 [(0,526814)] (by decide +kernel)
theorem g198 : Good adj 5 (mems 1200672) := directRow adj mems 5 1200672 1 135712 1 [(0,526814)] (by decide +kernel)
theorem g199 : Good adj 5 (mems 1212948) := directRow adj mems 5 1212948 2 131604 2 [(1,7145)] (by decide +kernel)
theorem g200 : Good adj 5 (mems 1221136) := directRow adj mems 5 1221136 2 139792 2 [(1,7145)] (by decide +kernel)
theorem g201 : Good adj 5 (mems 1229316) := directRow adj mems 5 1229316 1 164356 1 [(0,526814)] (by decide +kernel)
theorem g202 : Good adj 5 (mems 1241600) := directRow adj mems 5 1241600 10 512 0 [] (by decide +kernel)
theorem g203 : Good adj 5 (mems 1245232) := directRow adj mems 5 1245232 0 1245232 0 [] (by decide +kernel)
theorem g204 : Good adj 5 (mems 1311852) := directRow adj mems 5 1311852 8192 1311808 8192 [(13,55936)] (by decide +kernel)
theorem g205 : Good adj 5 (mems 1314920) := directRow adj mems 5 1314920 2 262248 2 [(1,36509)] (by decide +kernel)
theorem g206 : Good adj 5 (mems 1320000) := directRow adj mems 5 1320000 0 1320000 0 [] (by decide +kernel)
theorem g207 : Good adj 5 (mems 1328164) := directRow adj mems 5 1328164 1 263204 1 [(0,526814)] (by decide +kernel)
theorem g208 : Good adj 5 (mems 1344524) := directRow adj mems 5 1344524 2 263180 2 [(1,7145)] (by decide +kernel)
theorem g209 : Good adj 5 (mems 1360900) := directRow adj mems 5 1360900 1 295940 1 [(0,526814)] (by decide +kernel)
theorem g210 : Good adj 5 (mems 1377320) := directRow adj mems 5 1377320 128 263208 128 [(7,133751)] (by decide +kernel)
theorem g211 : Good adj 5 (mems 1380392) := directRow adj mems 5 1380392 2 327720 2 [(1,36509)] (by decide +kernel)
theorem g212 : Good adj 5 (mems 1393696) := directRow adj mems 5 1393696 1 328736 1 [(0,526814)] (by decide +kernel)
theorem g213 : Good adj 5 (mems 1410056) := directRow adj mems 5 1410056 2 328712 2 [(1,7145)] (by decide +kernel)
theorem g214 : Good adj 5 (mems 1434624) := directRow adj mems 5 1434624 2112 1024 0 [] (by decide +kernel)
theorem g215 : Good adj 5 (mems 1441892) := directRow adj mems 5 1441892 128 262244 128 [(7,68923)] (by decide +kernel)
theorem g216 : Good adj 5 (mems 1445984) := directRow adj mems 5 1445984 2 393312 2 [(1,36509)] (by decide +kernel)
theorem g217 : Good adj 5 (mems 1458212) := directRow adj mems 5 1458212 1 393252 1 [(0,526814)] (by decide +kernel)
theorem g218 : Good adj 5 (mems 1527840) := directRow adj mems 5 1527840 144 32 0 [] (by decide +kernel)
theorem g219 : Good adj 5 (mems 1573212) := directRow adj mems 5 1573212 16384 1573124 16384 [(14,45697)] (by decide +kernel)
theorem g220 : Good adj 5 (mems 1577288) := directRow adj mems 5 1577288 1 4424 1 [(0,20390)] (by decide +kernel)
theorem g221 : Good adj 5 (mems 1581392) := directRow adj mems 5 1581392 1 8528 1 [(0,20390)] (by decide +kernel)
theorem g222 : Good adj 5 (mems 1585472) := directRow adj mems 5 1585472 1 12608 1 [(0,20390)] (by decide +kernel)
theorem g223 : Good adj 5 (mems 1589508) := directRow adj mems 5 1589508 0 1589508 0 [] (by decide +kernel)
theorem g224 : Good adj 5 (mems 1605660) := directRow adj mems 5 1605660 1 32796 1 [(0,20390)] (by decide +kernel)
theorem g225 : Good adj 5 (mems 1638680) := directRow adj mems 5 1638680 1 65816 1 [(0,20390)] (by decide +kernel)
theorem g226 : Good adj 5 (mems 1642760) := directRow adj mems 5 1642760 1 69896 1 [(0,20390)] (by decide +kernel)
theorem g227 : Good adj 5 (mems 1646864) := directRow adj mems 5 1646864 1 74000 1 [(0,20390)] (by decide +kernel)
theorem g228 : Good adj 5 (mems 1667328) := directRow adj mems 5 1667328 5 256 0 [] (by decide +kernel)
theorem g229 : Good adj 5 (mems 1671192) := directRow adj mems 5 1671192 1 98328 1 [(0,20390)] (by decide +kernel)
theorem g230 : Good adj 5 (mems 1704020) := directRow adj mems 5 1704020 1 131156 1 [(0,20390)] (by decide +kernel)
theorem g231 : Good adj 5 (mems 1712208) := directRow adj mems 5 1712208 1 139344 1 [(0,20390)] (by decide +kernel)
theorem g232 : Good adj 5 (mems 1736724) := directRow adj mems 5 1736724 1 163860 1 [(0,20390)] (by decide +kernel)
theorem g233 : Good adj 5 (mems 1810448) := directRow adj mems 5 1810448 160 16 0 [] (by decide +kernel)
theorem g234 : Good adj 5 (mems 1835084) := directRow adj mems 5 1835084 1 262220 1 [(0,20390)] (by decide +kernel)
theorem g235 : Good adj 5 (mems 1839176) := directRow adj mems 5 1839176 1 266312 1 [(0,20390)] (by decide +kernel)
theorem g236 : Good adj 5 (mems 1867788) := directRow adj mems 5 1867788 1 294924 1 [(0,20390)] (by decide +kernel)
theorem g237 : Good adj 5 (mems 1937416) := directRow adj mems 5 1937416 514 8 0 [] (by decide +kernel)
theorem g238 : Good adj 5 (mems 1966148) := directRow adj mems 5 1966148 1 393284 1 [(0,20390)] (by decide +kernel)
theorem g239 : Good adj 5 (mems 1978432) := directRow adj mems 5 1978432 3072 64 0 [] (by decide +kernel)
theorem g240 : Good adj 5 (mems 2015236) := directRow adj mems 5 2015236 257 4 0 [] (by decide +kernel)
theorem g241 : Good adj 5 (mems 1019904) := directRow adj mems 5 1019904 256 593920 0 [] (by decide +kernel)
theorem g242 : Good adj 5 (mems 1036288) := pivotRow adj mems 5 1036288 80 655360 0 [] 14 1019904 (by decide +kernel) g241
theorem g243 : Good adj 5 (mems 1044480) := pivotRow adj mems 5 1044480 44 262144 0 [] 13 1036288 (by decide +kernel) g242
theorem g244 : Good adj 5 (mems 2093056) := pivotRow adj mems 5 2093056 2179 0 0 [] 20 1044480 (by decide +kernel) g243
theorem rootsSafe (i : Fin 197) : Safe 5 (zone i) := by
  fin_cases i
  · exact s36
  · exact (fromGood g38)
  · exact (fromGood g40)
  · exact (fromGood g41)
  · exact (fromGood g43)
  · exact (fromGood g44)
  · exact (fromGood g45)
  · exact (fromGood g46)
  · exact (fromGood g48)
  · exact (fromGood g49)
  · exact (fromGood g50)
  · exact (fromGood g51)
  · exact (fromGood g52)
  · exact (fromGood g53)
  · exact (fromGood g54)
  · exact (fromGood g55)
  · exact (fromGood g57)
  · exact (fromGood g58)
  · exact (fromGood g59)
  · exact (fromGood g60)
  · exact (fromGood g61)
  · exact (fromGood g62)
  · exact (fromGood g63)
  · exact (fromGood g64)
  · exact (fromGood g65)
  · exact (fromGood g66)
  · exact (fromGood g67)
  · exact (fromGood g69)
  · exact (fromGood g70)
  · exact (fromGood g71)
  · exact (fromGood g72)
  · exact (fromGood g73)
  · exact (fromGood g74)
  · exact (fromGood g75)
  · exact (fromGood g76)
  · exact (fromGood g77)
  · exact (fromGood g78)
  · exact (fromGood g79)
  · exact (fromGood g80)
  · exact (fromGood g81)
  · exact (fromGood g82)
  · exact (fromGood g83)
  · exact (fromGood g84)
  · exact (fromGood g85)
  · exact (fromGood g86)
  · exact (fromGood g87)
  · exact (fromGood g88)
  · exact (fromGood g89)
  · exact (fromGood g91)
  · exact (fromGood g92)
  · exact (fromGood g93)
  · exact (fromGood g94)
  · exact (fromGood g95)
  · exact (fromGood g96)
  · exact (fromGood g97)
  · exact (fromGood g98)
  · exact (fromGood g99)
  · exact (fromGood g100)
  · exact (fromGood g101)
  · exact (fromGood g102)
  · exact (fromGood g103)
  · exact (fromGood g104)
  · exact (fromGood g105)
  · exact (fromGood g106)
  · exact (fromGood g107)
  · exact (fromGood g108)
  · exact (fromGood g109)
  · exact (fromGood g110)
  · exact (fromGood g111)
  · exact (fromGood g112)
  · exact (fromGood g113)
  · exact (fromGood g114)
  · exact (fromGood g115)
  · exact (fromGood g116)
  · exact (fromGood g117)
  · exact (fromGood g118)
  · exact (fromGood g119)
  · exact (fromGood g120)
  · exact (fromGood g121)
  · exact (fromGood g122)
  · exact (fromGood g124)
  · exact (fromGood g125)
  · exact (fromGood g126)
  · exact (fromGood g127)
  · exact (fromGood g128)
  · exact (fromGood g129)
  · exact (fromGood g130)
  · exact (fromGood g131)
  · exact (fromGood g132)
  · exact (fromGood g133)
  · exact (fromGood g134)
  · exact (fromGood g135)
  · exact (fromGood g136)
  · exact (fromGood g137)
  · exact (fromGood g138)
  · exact (fromGood g139)
  · exact (fromGood g140)
  · exact (fromGood g141)
  · exact (fromGood g142)
  · exact (fromGood g143)
  · exact (fromGood g144)
  · exact (fromGood g145)
  · exact (fromGood g146)
  · exact (fromGood g147)
  · exact (fromGood g148)
  · exact (fromGood g149)
  · exact (fromGood g150)
  · exact (fromGood g151)
  · exact (fromGood g152)
  · exact (fromGood g153)
  · exact (fromGood g154)
  · exact (fromGood g155)
  · exact (fromGood g156)
  · exact (fromGood g157)
  · exact (fromGood g158)
  · exact (fromGood g159)
  · exact (fromGood g160)
  · exact (fromGood g161)
  · exact (fromGood g162)
  · exact (fromGood g163)
  · exact (fromGood g164)
  · exact (fromGood g165)
  · exact (fromGood g166)
  · exact (fromGood g167)
  · exact (fromGood g168)
  · exact (fromGood g169)
  · exact (fromGood g170)
  · exact (fromGood g172)
  · exact (fromGood g173)
  · exact (fromGood g174)
  · exact (fromGood g175)
  · exact (fromGood g176)
  · exact (fromGood g177)
  · exact (fromGood g178)
  · exact (fromGood g179)
  · exact (fromGood g180)
  · exact (fromGood g181)
  · exact (fromGood g182)
  · exact (fromGood g183)
  · exact (fromGood g184)
  · exact (fromGood g185)
  · exact (fromGood g186)
  · exact (fromGood g187)
  · exact (fromGood g188)
  · exact (fromGood g189)
  · exact (fromGood g190)
  · exact (fromGood g191)
  · exact (fromGood g192)
  · exact (fromGood g193)
  · exact (fromGood g194)
  · exact (fromGood g195)
  · exact (fromGood g196)
  · exact (fromGood g197)
  · exact (fromGood g198)
  · exact (fromGood g199)
  · exact (fromGood g200)
  · exact (fromGood g201)
  · exact (fromGood g202)
  · exact (fromGood g203)
  · exact (fromGood g204)
  · exact (fromGood g205)
  · exact (fromGood g206)
  · exact (fromGood g207)
  · exact (fromGood g208)
  · exact (fromGood g209)
  · exact (fromGood g210)
  · exact (fromGood g211)
  · exact (fromGood g212)
  · exact (fromGood g213)
  · exact (fromGood g214)
  · exact (fromGood g215)
  · exact (fromGood g216)
  · exact (fromGood g217)
  · exact (fromGood g218)
  · exact (fromGood g219)
  · exact (fromGood g220)
  · exact (fromGood g221)
  · exact (fromGood g222)
  · exact (fromGood g223)
  · exact (fromGood g224)
  · exact (fromGood g225)
  · exact (fromGood g226)
  · exact (fromGood g227)
  · exact (fromGood g228)
  · exact (fromGood g229)
  · exact (fromGood g230)
  · exact (fromGood g231)
  · exact (fromGood g232)
  · exact (fromGood g233)
  · exact (fromGood g234)
  · exact (fromGood g235)
  · exact (fromGood g236)
  · exact (fromGood g237)
  · exact (fromGood g238)
  · exact (fromGood g239)
  · exact (fromGood g240)
  · exact (fromGood g244)
end Level5
namespace Level4
theorem g0 : Good adj 4 (mems 3824) := directRow adj mems 4 3824 327680 1056 327680 [(16,409638),(18,78081)] (by decide +kernel)
theorem g1 : Good adj 4 (mems 3832) := pivotRow adj mems 4 3832 24576 1664 24576 [(13,312452),(14,45697)] 3 3824 (by decide +kernel) g0
theorem g2 : Good adj 4 (mems 4088) := pivotRow adj mems 4 4088 425984 0 32768 [(15,466947)] 8 3832 (by decide +kernel) g1
theorem g3 : Good adj 4 (mems 4092) := pivotRow adj mems 4 4092 77824 256 4096 [(12,466947)] 2 4088 (by decide +kernel) g2
theorem g4 : Good adj 4 (mems 3786) := directRow adj mems 4 3786 196608 2050 196608 [(16,409638),(17,78081)] (by decide +kernel)
theorem g5 : Good adj 4 (mems 3818) := pivotRow adj mems 4 3818 40960 1664 40960 [(13,312452),(15,29568)] 5 3786 (by decide +kernel) g4
theorem g6 : Good adj 4 (mems 3834) := pivotRow adj mems 4 3834 282624 160 282624 [(12,835716),(14,307329),(18,553344)] 4 3818 (by decide +kernel) g5
theorem g7 : Good adj 4 (mems 4090) := pivotRow adj mems 4 4090 425984 0 0 [] 8 3834 (by decide +kernel) g6
theorem g8 : Good adj 4 (mems 3568) := directRow adj mems 4 3568 163840 2064 163840 [(15,156162),(17,104457)] (by decide +kernel)
theorem g9 : Good adj 4 (mems 3572) := pivotRow adj mems 4 3572 12288 448 12288 [(12,156162),(13,299145)] 2 3568 (by decide +kernel) g8
theorem g10 : Good adj 4 (mems 4084) := pivotRow adj mems 4 4084 851968 0 524288 [(19,364553)] 9 3572 (by decide +kernel) g9
theorem g11 : Good adj 4 (mems 4086) := pivotRow adj mems 4 4086 1085440 512 1048576 [(20,176641)] 1 4084 (by decide +kernel) g10
theorem g12 : Good adj 4 (mems 3914) := directRow adj mems 4 3914 163840 2560 163840 [(15,154144),(17,45697)] (by decide +kernel)
theorem g13 : Good adj 4 (mems 3918) := pivotRow adj mems 4 3918 12288 832 12288 [(12,172561),(13,282784)] 2 3914 (by decide +kernel) g12
theorem g14 : Good adj 4 (mems 4046) := pivotRow adj mems 4 4046 1245184 0 1048576 [(20,237585)] 7 3918 (by decide +kernel) g13
theorem g15 : Good adj 4 (mems 4078) := pivotRow adj mems 4 4078 565248 128 524288 [(19,237585)] 5 4046 (by decide +kernel) g14
theorem g16 : Good adj 4 (mems 3802) := pivotRow adj mems 4 3802 20480 2688 20480 [(12,182788),(14,45697)] 4 3786 (by decide +kernel) g4
theorem g17 : Good adj 4 (mems 4058) := pivotRow adj mems 4 4058 425984 0 32768 [(15,462881)] 8 3802 (by decide +kernel) g16
theorem g18 : Good adj 4 (mems 4062) := pivotRow adj mems 4 4062 77824 256 8192 [(13,462881)] 2 4058 (by decide +kernel) g17
theorem g19 : Good adj 4 (mems 2746) := directRow adj mems 4 2746 270336 130 270336 [(13,312452),(18,78081)] (by decide +kernel)
theorem g20 : Good adj 4 (mems 3770) := pivotRow adj mems 4 3770 135168 2592 135168 [(12,182788),(17,78081)] 10 2746 (by decide +kernel) g19
theorem g21 : Good adj 4 (mems 4026) := pivotRow adj mems 4 4026 425984 0 32768 [(15,405569)] 8 3770 (by decide +kernel) g20
theorem g22 : Good adj 4 (mems 4030) := pivotRow adj mems 4 4030 77824 256 65536 [(16,405569)] 2 4026 (by decide +kernel) g21
theorem g23 : Good adj 4 (mems 3690) := directRow adj mems 4 3690 40960 1536 40960 [(13,312452),(15,29568)] (by decide +kernel)
theorem g24 : Good adj 4 (mems 3706) := pivotRow adj mems 4 3706 20480 2592 20480 [(12,182788),(14,45697)] 4 3690 (by decide +kernel) g23
theorem g25 : Good adj 4 (mems 3962) := pivotRow adj mems 4 3962 425984 0 131072 [(17,307329)] 8 3706 (by decide +kernel) g24
theorem g26 : Good adj 4 (mems 3966) := pivotRow adj mems 4 3966 77824 256 65536 [(16,307329)] 2 3962 (by decide +kernel) g25
theorem g27 : Good adj 4 (mems 3838) := pivotRow adj mems 4 3838 77824 0 0 [] 2 3834 (by decide +kernel) g6
theorem g28 : Good adj 4 (mems 3306) := directRow adj mems 4 3306 40960 1152 40960 [(13,312452),(15,29568)] (by decide +kernel)
theorem g29 : Good adj 4 (mems 3322) := pivotRow adj mems 4 3322 20480 2208 20480 [(12,182788),(14,45697)] 4 3306 (by decide +kernel) g28
theorem g30 : Good adj 4 (mems 3578) := pivotRow adj mems 4 3578 425984 0 262144 [(18,176641)] 8 3322 (by decide +kernel) g29
theorem g31 : Good adj 4 (mems 3582) := pivotRow adj mems 4 3582 77824 256 65536 [(16,176641)] 2 3578 (by decide +kernel) g30
theorem g32 : Good adj 4 (mems 2802) := directRow adj mems 4 2802 98304 2064 98304 [(15,78081),(16,425989)] (by decide +kernel)
theorem g33 : Good adj 4 (mems 2810) := pivotRow adj mems 4 2810 24576 642 24576 [(13,312452),(14,45697)] 3 2802 (by decide +kernel) g32
theorem g34 : Good adj 4 (mems 3066) := pivotRow adj mems 4 3066 425984 0 131072 [(17,369665)] 8 2810 (by decide +kernel) g33
theorem g35 : Good adj 4 (mems 3070) := pivotRow adj mems 4 3070 77824 256 4096 [(12,369665)] 2 3066 (by decide +kernel) g34
theorem g36 : Good adj 4 (mems 1770) := directRow adj mems 4 1770 98304 1032 98304 [(15,78081),(16,425989)] (by decide +kernel)
theorem g37 : Good adj 4 (mems 1786) := pivotRow adj mems 4 1786 20480 672 20480 [(12,182788),(14,45697)] 4 1770 (by decide +kernel) g36
theorem g38 : Good adj 4 (mems 2042) := pivotRow adj mems 4 2042 425984 0 262144 [(18,235521)] 8 1786 (by decide +kernel) g37
theorem g39 : Good adj 4 (mems 2046) := pivotRow adj mems 4 2046 77824 256 8192 [(13,235521)] 2 2042 (by decide +kernel) g38
theorem s40 : Safe 4 (mems 4094) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 4094) (mems 503808) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 4094 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 503808) (mems 4094) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 503808).card+0 ≤ 41+(mems 0).card+(masks adj (mems 503808) (mems 4094)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 4094).erase 1=mems 4092 := by decide +kernel
      change Safe 4 ((mems 4094).erase (1 : V))
      rw [eq]; exact (fromGood g3)
    · intro _; have eq : (mems 4094).erase 2=mems 4090 := by decide +kernel
      change Safe 4 ((mems 4094).erase (2 : V))
      rw [eq]; exact (fromGood g7)
    · intro _; have eq : (mems 4094).erase 3=mems 4086 := by decide +kernel
      change Safe 4 ((mems 4094).erase (3 : V))
      rw [eq]; exact (fromGood g11)
    · intro _; have eq : (mems 4094).erase 4=mems 4078 := by decide +kernel
      change Safe 4 ((mems 4094).erase (4 : V))
      rw [eq]; exact (fromGood g15)
    · intro _; have eq : (mems 4094).erase 5=mems 4062 := by decide +kernel
      change Safe 4 ((mems 4094).erase (5 : V))
      rw [eq]; exact (fromGood g18)
    · intro _; have eq : (mems 4094).erase 6=mems 4030 := by decide +kernel
      change Safe 4 ((mems 4094).erase (6 : V))
      rw [eq]; exact (fromGood g22)
    · intro _; have eq : (mems 4094).erase 7=mems 3966 := by decide +kernel
      change Safe 4 ((mems 4094).erase (7 : V))
      rw [eq]; exact (fromGood g26)
    · intro _; have eq : (mems 4094).erase 8=mems 3838 := by decide +kernel
      change Safe 4 ((mems 4094).erase (8 : V))
      rw [eq]; exact (fromGood g27)
    · intro _; have eq : (mems 4094).erase 9=mems 3582 := by decide +kernel
      change Safe 4 ((mems 4094).erase (9 : V))
      rw [eq]; exact (fromGood g31)
    · intro _; have eq : (mems 4094).erase 10=mems 3070 := by decide +kernel
      change Safe 4 ((mems 4094).erase (10 : V))
      rw [eq]; exact (fromGood g35)
    · intro _; have eq : (mems 4094).erase 11=mems 2046 := by decide +kernel
      change Safe 4 ((mems 4094).erase (11 : V))
      rw [eq]; exact (fromGood g39)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g41 : Good adj 4 (mems 3505) := directRow adj mems 4 3505 393216 33 393216 [(17,331817),(18,143937)] (by decide +kernel)
theorem g42 : Good adj 4 (mems 3569) := pivotRow adj mems 4 3569 49152 3200 49152 [(14,563336),(15,156162)] 6 3505 (by decide +kernel) g41
theorem g43 : Good adj 4 (mems 4081) := pivotRow adj mems 4 4081 851968 0 65536 [(16,933894)] 9 3569 (by decide +kernel) g42
theorem g44 : Good adj 4 (mems 4089) := pivotRow adj mems 4 4089 155648 512 8192 [(13,933894)] 3 4081 (by decide +kernel) g43
theorem g45 : Good adj 4 (mems 3573) := pivotRow adj mems 4 3573 77824 257 77824 [(12,466947),(13,364553),(16,176641)] 2 3569 (by decide +kernel) g42
theorem g46 : Good adj 4 (mems 4085) := pivotRow adj mems 4 4085 851968 0 0 [] 9 3573 (by decide +kernel) g45
theorem g47 : Good adj 4 (mems 3525) := directRow adj mems 4 3525 196608 2049 196608 [(16,154144),(17,104457)] (by decide +kernel)
theorem g48 : Good adj 4 (mems 3557) := pivotRow adj mems 4 3557 40960 1153 40960 [(13,299145),(15,156162)] 5 3525 (by decide +kernel) g47
theorem g49 : Good adj 4 (mems 4069) := pivotRow adj mems 4 4069 851968 0 262144 [(18,729106)] 9 3557 (by decide +kernel) g48
theorem g50 : Good adj 4 (mems 4077) := pivotRow adj mems 4 4077 155648 512 16384 [(14,729106)] 3 4069 (by decide +kernel) g49
theorem g51 : Good adj 4 (mems 3541) := pivotRow adj mems 4 3541 20480 2432 20480 [(12,156162),(14,563336)] 4 3525 (by decide +kernel) g47
theorem g52 : Good adj 4 (mems 4053) := pivotRow adj mems 4 4053 851968 0 524288 [(19,475170)] 9 3541 (by decide +kernel) g51
theorem g53 : Good adj 4 (mems 4061) := pivotRow adj mems 4 4061 155648 512 8192 [(13,475170)] 3 4053 (by decide +kernel) g52
theorem g54 : Good adj 4 (mems 3509) := pivotRow adj mems 4 3509 12288 385 12288 [(12,156162),(13,299145)] 2 3505 (by decide +kernel) g41
theorem g55 : Good adj 4 (mems 4021) := pivotRow adj mems 4 4021 851968 0 65536 [(16,925762)] 9 3509 (by decide +kernel) g54
theorem g56 : Good adj 4 (mems 4029) := pivotRow adj mems 4 4029 155648 512 16384 [(14,925762)] 3 4021 (by decide +kernel) g55
theorem g57 : Good adj 4 (mems 3441) := directRow adj mems 4 3441 49152 3072 49152 [(14,563336),(15,156162)] (by decide +kernel)
theorem g58 : Good adj 4 (mems 3445) := pivotRow adj mems 4 3445 12288 321 12288 [(12,156162),(13,299145)] 2 3441 (by decide +kernel) g57
theorem g59 : Good adj 4 (mems 3957) := pivotRow adj mems 4 3957 851968 0 65536 [(16,811138)] 9 3445 (by decide +kernel) g58
theorem g60 : Good adj 4 (mems 3965) := pivotRow adj mems 4 3965 155648 512 131072 [(17,62080)] 3 3957 (by decide +kernel) g59
theorem g61 : Good adj 4 (mems 3313) := directRow adj mems 4 3313 540672 2176 540672 [(14,563336),(19,29568)] (by decide +kernel)
theorem g62 : Good adj 4 (mems 3317) := pivotRow adj mems 4 3317 12288 193 12288 [(12,156162),(13,299145)] 2 3313 (by decide +kernel) g61
theorem g63 : Good adj 4 (mems 3829) := pivotRow adj mems 4 3829 851968 0 262144 [(18,614658)] 9 3317 (by decide +kernel) g62
theorem g64 : Good adj 4 (mems 3837) := pivotRow adj mems 4 3837 155648 512 131072 [(17,614658)] 3 3829 (by decide +kernel) g63
theorem g65 : Good adj 4 (mems 3581) := pivotRow adj mems 4 3581 155648 0 0 [] 3 3573 (by decide +kernel) g45
theorem g66 : Good adj 4 (mems 2517) := directRow adj mems 4 2517 81920 2304 81920 [(14,596232),(16,154144)] (by decide +kernel)
theorem g67 : Good adj 4 (mems 2549) := pivotRow adj mems 4 2549 40960 145 40960 [(13,299145),(15,156162)] 5 2517 (by decide +kernel) g66
theorem g68 : Good adj 4 (mems 3061) := pivotRow adj mems 4 3061 851968 0 524288 [(19,353282)] 9 2549 (by decide +kernel) g67
theorem g69 : Good adj 4 (mems 3069) := pivotRow adj mems 4 3069 155648 512 131072 [(17,353282)] 3 3061 (by decide +kernel) g68
theorem g70 : Good adj 4 (mems 949) := directRow adj mems 4 949 327680 33 327680 [(16,397409),(18,104457)] (by decide +kernel)
theorem g71 : Good adj 4 (mems 957) := pivotRow adj mems 4 957 24576 896 24576 [(13,55936),(14,537024)] 3 949 (by decide +kernel) g70
theorem g72 : Good adj 4 (mems 1981) := pivotRow adj mems 4 1981 659456 0 4096 [(12,739330)] 10 957 (by decide +kernel) g71
theorem g73 : Good adj 4 (mems 2045) := pivotRow adj mems 4 2045 114688 1024 32768 [(15,353282)] 6 1981 (by decide +kernel) g72
theorem s74 : Safe 4 (mems 4093) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 4093) (mems 1007616) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 4093 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 1007616) (mems 4093) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 1007616).card+0 ≤ 41+(mems 0).card+(masks adj (mems 1007616) (mems 4093)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 4093).erase 0=mems 4092 := by decide +kernel
      change Safe 4 ((mems 4093).erase (0 : V))
      rw [eq]; exact (fromGood g3)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 4093).erase 2=mems 4089 := by decide +kernel
      change Safe 4 ((mems 4093).erase (2 : V))
      rw [eq]; exact (fromGood g44)
    · intro _; have eq : (mems 4093).erase 3=mems 4085 := by decide +kernel
      change Safe 4 ((mems 4093).erase (3 : V))
      rw [eq]; exact (fromGood g46)
    · intro _; have eq : (mems 4093).erase 4=mems 4077 := by decide +kernel
      change Safe 4 ((mems 4093).erase (4 : V))
      rw [eq]; exact (fromGood g50)
    · intro _; have eq : (mems 4093).erase 5=mems 4061 := by decide +kernel
      change Safe 4 ((mems 4093).erase (5 : V))
      rw [eq]; exact (fromGood g53)
    · intro _; have eq : (mems 4093).erase 6=mems 4029 := by decide +kernel
      change Safe 4 ((mems 4093).erase (6 : V))
      rw [eq]; exact (fromGood g56)
    · intro _; have eq : (mems 4093).erase 7=mems 3965 := by decide +kernel
      change Safe 4 ((mems 4093).erase (7 : V))
      rw [eq]; exact (fromGood g60)
    · intro _; have eq : (mems 4093).erase 8=mems 3837 := by decide +kernel
      change Safe 4 ((mems 4093).erase (8 : V))
      rw [eq]; exact (fromGood g64)
    · intro _; have eq : (mems 4093).erase 9=mems 3581 := by decide +kernel
      change Safe 4 ((mems 4093).erase (9 : V))
      rw [eq]; exact (fromGood g65)
    · intro _; have eq : (mems 4093).erase 10=mems 3069 := by decide +kernel
      change Safe 4 ((mems 4093).erase (10 : V))
      rw [eq]; exact (fromGood g69)
    · intro _; have eq : (mems 4093).erase 11=mems 2045 := by decide +kernel
      change Safe 4 ((mems 4093).erase (11 : V))
      rw [eq]; exact (fromGood g73)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g75 : Good adj 4 (mems 3826) := pivotRow adj mems 4 3826 36864 2688 36864 [(12,182788),(15,29568)] 1 3824 (by decide +kernel) g0
theorem g76 : Good adj 4 (mems 3827) := pivotRow adj mems 4 3827 1589248 0 16384 [(14,1642760)] 0 3826 (by decide +kernel) g75
theorem g77 : Good adj 4 (mems 4083) := pivotRow adj mems 4 4083 425984 1 131072 [(17,364553)] 8 3827 (by decide +kernel) g76
theorem g78 : Good adj 4 (mems 3819) := pivotRow adj mems 4 3819 1589248 0 16384 [(14,1646864)] 0 3818 (by decide +kernel) g5
theorem g79 : Good adj 4 (mems 4075) := pivotRow adj mems 4 4075 425984 1 262144 [(18,237585)] 8 3819 (by decide +kernel) g78
theorem g80 : Good adj 4 (mems 3851) := directRow adj mems 4 3851 393216 3 393216 [(17,274625),(18,204819)] (by decide +kernel)
theorem g81 : Good adj 4 (mems 3915) := pivotRow adj mems 4 3915 49152 3584 49152 [(14,565392),(15,154144)] 6 3851 (by decide +kernel) g80
theorem g82 : Good adj 4 (mems 4043) := pivotRow adj mems 4 4043 1245184 0 65536 [(16,1458212)] 7 3915 (by decide +kernel) g81
theorem g83 : Good adj 4 (mems 4059) := pivotRow adj mems 4 4059 282624 128 4096 [(12,835716)] 4 4043 (by decide +kernel) g82
theorem g84 : Good adj 4 (mems 3771) := pivotRow adj mems 4 3771 1589248 0 16384 [(14,1585472)] 0 3770 (by decide +kernel) g20
theorem g85 : Good adj 4 (mems 4027) := pivotRow adj mems 4 4027 425984 1 32768 [(15,405569)] 8 3771 (by decide +kernel) g84
theorem g86 : Good adj 4 (mems 3947) := pivotRow adj mems 4 3947 565248 0 8192 [(13,835716)] 5 3915 (by decide +kernel) g81
theorem g87 : Good adj 4 (mems 3963) := pivotRow adj mems 4 3963 282624 32 4096 [(12,835716)] 4 3947 (by decide +kernel) g86
theorem g88 : Good adj 4 (mems 3835) := pivotRow adj mems 4 3835 1589248 0 0 [] 0 3834 (by decide +kernel) g6
theorem g89 : Good adj 4 (mems 3571) := pivotRow adj mems 4 3571 1085440 0 4096 [(12,1229316)] 1 3569 (by decide +kernel) g42
theorem g90 : Good adj 4 (mems 3579) := pivotRow adj mems 4 3579 155648 2 8192 [(13,933894)] 3 3571 (by decide +kernel) g89
theorem g91 : Good adj 4 (mems 947) := directRow adj mems 4 947 294912 129 294912 [(15,274625),(18,104457)] (by decide +kernel)
theorem g92 : Good adj 4 (mems 955) := pivotRow adj mems 4 955 147456 546 147456 [(14,661568),(17,117760)] 3 947 (by decide +kernel) g91
theorem g93 : Good adj 4 (mems 3003) := pivotRow adj mems 4 3003 1318912 0 8192 [(13,1360900)] 11 955 (by decide +kernel) g92
theorem g94 : Good adj 4 (mems 3067) := pivotRow adj mems 4 3067 114688 2048 65536 [(16,706564)] 6 3003 (by decide +kernel) g93
theorem g95 : Good adj 4 (mems 1979) := pivotRow adj mems 4 1979 659456 0 4096 [(12,706564)] 10 955 (by decide +kernel) g92
theorem g96 : Good adj 4 (mems 2043) := pivotRow adj mems 4 2043 114688 1024 65536 [(16,706564)] 6 1979 (by decide +kernel) g95
theorem s97 : Safe 4 (mems 4091) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 4091) (mems 2015232) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 4091 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 2015232) (mems 4091) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 2015232).card+0 ≤ 41+(mems 0).card+(masks adj (mems 2015232) (mems 4091)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 4091).erase 0=mems 4090 := by decide +kernel
      change Safe 4 ((mems 4091).erase (0 : V))
      rw [eq]; exact (fromGood g7)
    · intro _; have eq : (mems 4091).erase 1=mems 4089 := by decide +kernel
      change Safe 4 ((mems 4091).erase (1 : V))
      rw [eq]; exact (fromGood g44)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 4091).erase 3=mems 4083 := by decide +kernel
      change Safe 4 ((mems 4091).erase (3 : V))
      rw [eq]; exact (fromGood g77)
    · intro _; have eq : (mems 4091).erase 4=mems 4075 := by decide +kernel
      change Safe 4 ((mems 4091).erase (4 : V))
      rw [eq]; exact (fromGood g79)
    · intro _; have eq : (mems 4091).erase 5=mems 4059 := by decide +kernel
      change Safe 4 ((mems 4091).erase (5 : V))
      rw [eq]; exact (fromGood g83)
    · intro _; have eq : (mems 4091).erase 6=mems 4027 := by decide +kernel
      change Safe 4 ((mems 4091).erase (6 : V))
      rw [eq]; exact (fromGood g85)
    · intro _; have eq : (mems 4091).erase 7=mems 3963 := by decide +kernel
      change Safe 4 ((mems 4091).erase (7 : V))
      rw [eq]; exact (fromGood g87)
    · intro _; have eq : (mems 4091).erase 8=mems 3835 := by decide +kernel
      change Safe 4 ((mems 4091).erase (8 : V))
      rw [eq]; exact (fromGood g88)
    · intro _; have eq : (mems 4091).erase 9=mems 3579 := by decide +kernel
      change Safe 4 ((mems 4091).erase (9 : V))
      rw [eq]; exact (fromGood g90)
    · intro _; have eq : (mems 4091).erase 10=mems 3067 := by decide +kernel
      change Safe 4 ((mems 4091).erase (10 : V))
      rw [eq]; exact (fromGood g94)
    · intro _; have eq : (mems 4091).erase 11=mems 2043 := by decide +kernel
      change Safe 4 ((mems 4091).erase (11 : V))
      rw [eq]; exact (fromGood g96)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g98 : Good adj 4 (mems 3909) := directRow adj mems 4 3909 327680 1025 327680 [(16,282784),(18,107537)] (by decide +kernel)
theorem g99 : Good adj 4 (mems 3911) := pivotRow adj mems 4 3911 36864 2561 36864 [(12,172561),(15,154144)] 1 3909 (by decide +kernel) g98
theorem g100 : Good adj 4 (mems 4039) := pivotRow adj mems 4 4039 1245184 0 131072 [(17,1380392)] 7 3911 (by decide +kernel) g99
theorem g101 : Good adj 4 (mems 4071) := pivotRow adj mems 4 4071 565248 128 8192 [(13,823432)] 5 4039 (by decide +kernel) g100
theorem g102 : Good adj 4 (mems 4055) := pivotRow adj mems 4 4055 282624 128 16384 [(14,823432)] 4 4039 (by decide +kernel) g100
theorem g103 : Good adj 4 (mems 951) := pivotRow adj mems 4 951 36864 641 36864 [(12,59008),(15,143937)] 1 949 (by decide +kernel) g70
theorem g104 : Good adj 4 (mems 2999) := pivotRow adj mems 4 2999 1318912 0 8192 [(13,1410056)] 11 951 (by decide +kernel) g103
theorem g105 : Good adj 4 (mems 4023) := pivotRow adj mems 4 4023 659456 2048 131072 [(17,628744)] 10 2999 (by decide +kernel) g104
theorem g106 : Good adj 4 (mems 3959) := pivotRow adj mems 4 3959 1085440 512 1048576 [(20,62080)] 1 3957 (by decide +kernel) g59
theorem g107 : Good adj 4 (mems 3831) := pivotRow adj mems 4 3831 77824 1 8192 [(13,364553)] 2 3827 (by decide +kernel) g76
theorem g108 : Good adj 4 (mems 3575) := pivotRow adj mems 4 3575 1085440 0 0 [] 1 3573 (by decide +kernel) g45
theorem g109 : Good adj 4 (mems 3063) := pivotRow adj mems 4 3063 114688 2048 16384 [(14,628744)] 6 2999 (by decide +kernel) g104
theorem g110 : Good adj 4 (mems 1509) := directRow adj mems 4 1509 98304 1025 98304 [(15,204819),(16,170497)] (by decide +kernel)
theorem g111 : Good adj 4 (mems 1525) := pivotRow adj mems 4 1525 20480 416 20480 [(12,156162),(14,563336)] 4 1509 (by decide +kernel) g110
theorem g112 : Good adj 4 (mems 2037) := pivotRow adj mems 4 2037 851968 0 262144 [(18,628744)] 9 1525 (by decide +kernel) g111
theorem g113 : Good adj 4 (mems 2039) := pivotRow adj mems 4 2039 1085440 512 1048576 [(20,186880)] 1 2037 (by decide +kernel) g112
theorem s114 : Safe 4 (mems 4087) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 4087) (mems 1937408) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 4087 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 1937408) (mems 4087) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 1937408).card+0 ≤ 41+(mems 0).card+(masks adj (mems 1937408) (mems 4087)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 4087).erase 0=mems 4086 := by decide +kernel
      change Safe 4 ((mems 4087).erase (0 : V))
      rw [eq]; exact (fromGood g11)
    · intro _; have eq : (mems 4087).erase 1=mems 4085 := by decide +kernel
      change Safe 4 ((mems 4087).erase (1 : V))
      rw [eq]; exact (fromGood g46)
    · intro _; have eq : (mems 4087).erase 2=mems 4083 := by decide +kernel
      change Safe 4 ((mems 4087).erase (2 : V))
      rw [eq]; exact (fromGood g77)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 4087).erase 4=mems 4071 := by decide +kernel
      change Safe 4 ((mems 4087).erase (4 : V))
      rw [eq]; exact (fromGood g101)
    · intro _; have eq : (mems 4087).erase 5=mems 4055 := by decide +kernel
      change Safe 4 ((mems 4087).erase (5 : V))
      rw [eq]; exact (fromGood g102)
    · intro _; have eq : (mems 4087).erase 6=mems 4023 := by decide +kernel
      change Safe 4 ((mems 4087).erase (6 : V))
      rw [eq]; exact (fromGood g105)
    · intro _; have eq : (mems 4087).erase 7=mems 3959 := by decide +kernel
      change Safe 4 ((mems 4087).erase (7 : V))
      rw [eq]; exact (fromGood g106)
    · intro _; have eq : (mems 4087).erase 8=mems 3831 := by decide +kernel
      change Safe 4 ((mems 4087).erase (8 : V))
      rw [eq]; exact (fromGood g107)
    · intro _; have eq : (mems 4087).erase 9=mems 3575 := by decide +kernel
      change Safe 4 ((mems 4087).erase (9 : V))
      rw [eq]; exact (fromGood g108)
    · intro _; have eq : (mems 4087).erase 10=mems 3063 := by decide +kernel
      change Safe 4 ((mems 4087).erase (10 : V))
      rw [eq]; exact (fromGood g109)
    · intro _; have eq : (mems 4087).erase 11=mems 2039 := by decide +kernel
      change Safe 4 ((mems 4087).erase (11 : V))
      rw [eq]; exact (fromGood g113)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g115 : Good adj 4 (mems 3919) := pivotRow adj mems 4 3919 77824 257 77824 [(12,237585),(13,462881),(16,307329)] 2 3915 (by decide +kernel) g81
theorem g116 : Good adj 4 (mems 4047) := pivotRow adj mems 4 4047 1245184 0 0 [] 7 3919 (by decide +kernel) g115
theorem g117 : Good adj 4 (mems 3855) := pivotRow adj mems 4 3855 12288 769 12288 [(12,172561),(13,282784)] 2 3851 (by decide +kernel) g80
theorem g118 : Good adj 4 (mems 3983) := pivotRow adj mems 4 3983 1245184 0 65536 [(16,1445984)] 7 3855 (by decide +kernel) g117
theorem g119 : Good adj 4 (mems 4015) := pivotRow adj mems 4 4015 565248 128 32768 [(15,798912)] 5 3983 (by decide +kernel) g118
theorem g120 : Good adj 4 (mems 3951) := pivotRow adj mems 4 3951 565248 0 0 [] 5 3919 (by decide +kernel) g115
theorem g121 : Good adj 4 (mems 3823) := pivotRow adj mems 4 3823 77824 1 4096 [(12,237585)] 2 3819 (by decide +kernel) g78
theorem g122 : Good adj 4 (mems 3403) := directRow adj mems 4 3403 49152 3072 49152 [(14,565392),(15,154144)] (by decide +kernel)
theorem g123 : Good adj 4 (mems 3407) := pivotRow adj mems 4 3407 12288 321 12288 [(12,172561),(13,282784)] 2 3403 (by decide +kernel) g122
theorem g124 : Good adj 4 (mems 3535) := pivotRow adj mems 4 3535 1245184 0 65536 [(16,1200672)] 7 3407 (by decide +kernel) g123
theorem g125 : Good adj 4 (mems 3567) := pivotRow adj mems 4 3567 565248 128 524288 [(19,62080)] 5 3535 (by decide +kernel) g124
theorem g126 : Good adj 4 (mems 2887) := directRow adj mems 4 2887 98304 2049 98304 [(15,202785),(16,299145)] (by decide +kernel)
theorem g127 : Good adj 4 (mems 2895) := pivotRow adj mems 4 2895 24576 770 24576 [(13,282784),(14,565392)] 3 2887 (by decide +kernel) g126
theorem g128 : Good adj 4 (mems 3023) := pivotRow adj mems 4 3023 1245184 0 131072 [(17,1156112)] 7 2895 (by decide +kernel) g127
theorem g129 : Good adj 4 (mems 3055) := pivotRow adj mems 4 3055 565248 128 524288 [(19,320640)] 5 3023 (by decide +kernel) g128
theorem g130 : Good adj 4 (mems 911) := directRow adj mems 4 911 196608 3 196608 [(16,397409),(17,107537)] (by decide +kernel)
theorem g131 : Good adj 4 (mems 943) := pivotRow adj mems 4 943 40960 641 40960 [(13,55936),(15,143937)] 5 911 (by decide +kernel) g130
theorem g132 : Good adj 4 (mems 1967) := pivotRow adj mems 4 1967 659456 0 4096 [(12,755728)] 10 943 (by decide +kernel) g131
theorem g133 : Good adj 4 (mems 2031) := pivotRow adj mems 4 2031 114688 1024 16384 [(14,755728)] 6 1967 (by decide +kernel) g132
theorem s134 : Safe 4 (mems 4079) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 4079) (mems 1810432) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 4079 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 1810432) (mems 4079) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 1810432).card+0 ≤ 41+(mems 0).card+(masks adj (mems 1810432) (mems 4079)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 4079).erase 0=mems 4078 := by decide +kernel
      change Safe 4 ((mems 4079).erase (0 : V))
      rw [eq]; exact (fromGood g15)
    · intro _; have eq : (mems 4079).erase 1=mems 4077 := by decide +kernel
      change Safe 4 ((mems 4079).erase (1 : V))
      rw [eq]; exact (fromGood g50)
    · intro _; have eq : (mems 4079).erase 2=mems 4075 := by decide +kernel
      change Safe 4 ((mems 4079).erase (2 : V))
      rw [eq]; exact (fromGood g79)
    · intro _; have eq : (mems 4079).erase 3=mems 4071 := by decide +kernel
      change Safe 4 ((mems 4079).erase (3 : V))
      rw [eq]; exact (fromGood g101)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 4079).erase 5=mems 4047 := by decide +kernel
      change Safe 4 ((mems 4079).erase (5 : V))
      rw [eq]; exact (fromGood g116)
    · intro _; have eq : (mems 4079).erase 6=mems 4015 := by decide +kernel
      change Safe 4 ((mems 4079).erase (6 : V))
      rw [eq]; exact (fromGood g119)
    · intro _; have eq : (mems 4079).erase 7=mems 3951 := by decide +kernel
      change Safe 4 ((mems 4079).erase (7 : V))
      rw [eq]; exact (fromGood g120)
    · intro _; have eq : (mems 4079).erase 8=mems 3823 := by decide +kernel
      change Safe 4 ((mems 4079).erase (8 : V))
      rw [eq]; exact (fromGood g121)
    · intro _; have eq : (mems 4079).erase 9=mems 3567 := by decide +kernel
      change Safe 4 ((mems 4079).erase (9 : V))
      rw [eq]; exact (fromGood g125)
    · intro _; have eq : (mems 4079).erase 10=mems 3055 := by decide +kernel
      change Safe 4 ((mems 4079).erase (10 : V))
      rw [eq]; exact (fromGood g129)
    · intro _; have eq : (mems 4079).erase 11=mems 2031 := by decide +kernel
      change Safe 4 ((mems 4079).erase (11 : V))
      rw [eq]; exact (fromGood g133)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g135 : Good adj 4 (mems 927) := pivotRow adj mems 4 927 20480 896 20480 [(12,59008),(14,537024)] 4 911 (by decide +kernel) g130
theorem g136 : Good adj 4 (mems 2975) := pivotRow adj mems 4 2975 1318912 0 8192 [(13,1393696)] 11 927 (by decide +kernel) g135
theorem g137 : Good adj 4 (mems 3999) := pivotRow adj mems 4 3999 659456 2048 524288 [(19,219168)] 10 2975 (by decide +kernel) g136
theorem g138 : Good adj 4 (mems 3935) := pivotRow adj mems 4 3935 282624 0 0 [] 4 3919 (by decide +kernel) g115
theorem g139 : Good adj 4 (mems 3659) := directRow adj mems 4 3659 540672 2050 540672 [(14,565392),(19,88352)] (by decide +kernel)
theorem g140 : Good adj 4 (mems 3663) := pivotRow adj mems 4 3663 12288 577 12288 [(12,172561),(13,282784)] 2 3659 (by decide +kernel) g139
theorem g141 : Good adj 4 (mems 3791) := pivotRow adj mems 4 3791 1245184 0 131072 [(17,1134880)] 7 3663 (by decide +kernel) g140
theorem g142 : Good adj 4 (mems 3807) := pivotRow adj mems 4 3807 282624 128 262144 [(18,553344)] 4 3791 (by decide +kernel) g141
theorem g143 : Good adj 4 (mems 3551) := pivotRow adj mems 4 3551 282624 128 262144 [(18,62080)] 4 3535 (by decide +kernel) g124
theorem g144 : Good adj 4 (mems 3039) := pivotRow adj mems 4 3039 114688 2048 32768 [(15,219168)] 6 2975 (by decide +kernel) g136
theorem g145 : Good adj 4 (mems 1869) := directRow adj mems 4 1869 81920 1280 81920 [(14,598290),(16,282784)] (by decide +kernel)
theorem g146 : Good adj 4 (mems 1871) := pivotRow adj mems 4 1871 36864 521 36864 [(12,172561),(15,154144)] 1 1869 (by decide +kernel) g145
theorem g147 : Good adj 4 (mems 1999) := pivotRow adj mems 4 1999 1245184 0 1048576 [(20,219168)] 7 1871 (by decide +kernel) g146
theorem g148 : Good adj 4 (mems 2015) := pivotRow adj mems 4 2015 282624 128 262144 [(18,219168)] 4 1999 (by decide +kernel) g147
theorem s149 : Safe 4 (mems 4063) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 4063) (mems 1527808) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 4063 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 1527808) (mems 4063) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 1527808).card+0 ≤ 41+(mems 0).card+(masks adj (mems 1527808) (mems 4063)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 4063).erase 0=mems 4062 := by decide +kernel
      change Safe 4 ((mems 4063).erase (0 : V))
      rw [eq]; exact (fromGood g18)
    · intro _; have eq : (mems 4063).erase 1=mems 4061 := by decide +kernel
      change Safe 4 ((mems 4063).erase (1 : V))
      rw [eq]; exact (fromGood g53)
    · intro _; have eq : (mems 4063).erase 2=mems 4059 := by decide +kernel
      change Safe 4 ((mems 4063).erase (2 : V))
      rw [eq]; exact (fromGood g83)
    · intro _; have eq : (mems 4063).erase 3=mems 4055 := by decide +kernel
      change Safe 4 ((mems 4063).erase (3 : V))
      rw [eq]; exact (fromGood g102)
    · intro _; have eq : (mems 4063).erase 4=mems 4047 := by decide +kernel
      change Safe 4 ((mems 4063).erase (4 : V))
      rw [eq]; exact (fromGood g116)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 4063).erase 6=mems 3999 := by decide +kernel
      change Safe 4 ((mems 4063).erase (6 : V))
      rw [eq]; exact (fromGood g137)
    · intro _; have eq : (mems 4063).erase 7=mems 3935 := by decide +kernel
      change Safe 4 ((mems 4063).erase (7 : V))
      rw [eq]; exact (fromGood g138)
    · intro _; have eq : (mems 4063).erase 8=mems 3807 := by decide +kernel
      change Safe 4 ((mems 4063).erase (8 : V))
      rw [eq]; exact (fromGood g142)
    · intro _; have eq : (mems 4063).erase 9=mems 3551 := by decide +kernel
      change Safe 4 ((mems 4063).erase (9 : V))
      rw [eq]; exact (fromGood g143)
    · intro _; have eq : (mems 4063).erase 10=mems 3039 := by decide +kernel
      change Safe 4 ((mems 4063).erase (10 : V))
      rw [eq]; exact (fromGood g144)
    · intro _; have eq : (mems 4063).erase 11=mems 2015 := by decide +kernel
      change Safe 4 ((mems 4063).erase (11 : V))
      rw [eq]; exact (fromGood g148)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g150 : Good adj 4 (mems 3887) := pivotRow adj mems 4 3887 565248 0 32768 [(15,798912)] 5 3855 (by decide +kernel) g117
theorem g151 : Good adj 4 (mems 3903) := pivotRow adj mems 4 3903 282624 32 16384 [(14,798912)] 4 3887 (by decide +kernel) g150
theorem g152 : Good adj 4 (mems 3775) := pivotRow adj mems 4 3775 77824 1 65536 [(16,405569)] 2 3771 (by decide +kernel) g84
theorem g153 : Good adj 4 (mems 443) := directRow adj mems 4 443 147456 34 147456 [(14,661568),(17,117760)] (by decide +kernel)
theorem g154 : Good adj 4 (mems 447) := pivotRow adj mems 4 447 12288 385 12288 [(12,59008),(13,55936)] 2 443 (by decide +kernel) g153
theorem g155 : Good adj 4 (mems 2495) := pivotRow adj mems 4 2495 1318912 0 262144 [(18,1107456)] 11 447 (by decide +kernel) g154
theorem g156 : Good adj 4 (mems 3519) := pivotRow adj mems 4 3519 659456 2048 524288 [(19,186880)] 10 2495 (by decide +kernel) g155
theorem g157 : Good adj 4 (mems 959) := pivotRow adj mems 4 959 77824 257 77824 [(12,369665),(13,235521),(16,405569)] 2 955 (by decide +kernel) g92
theorem g158 : Good adj 4 (mems 3007) := pivotRow adj mems 4 3007 1318912 0 0 [] 11 959 (by decide +kernel) g157
theorem g159 : Good adj 4 (mems 1983) := pivotRow adj mems 4 1983 659456 0 0 [] 10 959 (by decide +kernel) g157
theorem s160 : Safe 4 (mems 4031) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 4031) (mems 1978368) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 4031 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 1978368) (mems 4031) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 1978368).card+0 ≤ 41+(mems 0).card+(masks adj (mems 1978368) (mems 4031)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 4031).erase 0=mems 4030 := by decide +kernel
      change Safe 4 ((mems 4031).erase (0 : V))
      rw [eq]; exact (fromGood g22)
    · intro _; have eq : (mems 4031).erase 1=mems 4029 := by decide +kernel
      change Safe 4 ((mems 4031).erase (1 : V))
      rw [eq]; exact (fromGood g56)
    · intro _; have eq : (mems 4031).erase 2=mems 4027 := by decide +kernel
      change Safe 4 ((mems 4031).erase (2 : V))
      rw [eq]; exact (fromGood g85)
    · intro _; have eq : (mems 4031).erase 3=mems 4023 := by decide +kernel
      change Safe 4 ((mems 4031).erase (3 : V))
      rw [eq]; exact (fromGood g105)
    · intro _; have eq : (mems 4031).erase 4=mems 4015 := by decide +kernel
      change Safe 4 ((mems 4031).erase (4 : V))
      rw [eq]; exact (fromGood g119)
    · intro _; have eq : (mems 4031).erase 5=mems 3999 := by decide +kernel
      change Safe 4 ((mems 4031).erase (5 : V))
      rw [eq]; exact (fromGood g137)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 4031).erase 7=mems 3903 := by decide +kernel
      change Safe 4 ((mems 4031).erase (7 : V))
      rw [eq]; exact (fromGood g151)
    · intro _; have eq : (mems 4031).erase 8=mems 3775 := by decide +kernel
      change Safe 4 ((mems 4031).erase (8 : V))
      rw [eq]; exact (fromGood g152)
    · intro _; have eq : (mems 4031).erase 9=mems 3519 := by decide +kernel
      change Safe 4 ((mems 4031).erase (9 : V))
      rw [eq]; exact (fromGood g156)
    · intro _; have eq : (mems 4031).erase 10=mems 3007 := by decide +kernel
      change Safe 4 ((mems 4031).erase (10 : V))
      rw [eq]; exact (fromGood g158)
    · intro _; have eq : (mems 4031).erase 11=mems 1983 := by decide +kernel
      change Safe 4 ((mems 4031).erase (11 : V))
      rw [eq]; exact (fromGood g159)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g161 : Good adj 4 (mems 3707) := pivotRow adj mems 4 3707 1589248 0 1048576 [(20,553344)] 0 3706 (by decide +kernel) g24
theorem g162 : Good adj 4 (mems 3711) := pivotRow adj mems 4 3711 77824 1 65536 [(16,307329)] 2 3707 (by decide +kernel) g161
theorem g163 : Good adj 4 (mems 3439) := pivotRow adj mems 4 3439 565248 0 524288 [(19,62080)] 5 3407 (by decide +kernel) g123
theorem g164 : Good adj 4 (mems 3455) := pivotRow adj mems 4 3455 282624 32 262144 [(18,62080)] 4 3439 (by decide +kernel) g163
theorem g165 : Good adj 4 (mems 2911) := pivotRow adj mems 4 2911 282624 0 4096 [(12,320640)] 4 2895 (by decide +kernel) g127
theorem g166 : Good adj 4 (mems 2943) := pivotRow adj mems 4 2943 565248 16 524288 [(19,320640)] 5 2911 (by decide +kernel) g165
theorem g167 : Good adj 4 (mems 1903) := pivotRow adj mems 4 1903 565248 0 8192 [(13,579712)] 5 1871 (by decide +kernel) g146
theorem g168 : Good adj 4 (mems 1919) := pivotRow adj mems 4 1919 282624 32 262144 [(18,219168)] 4 1903 (by decide +kernel) g167
theorem s169 : Safe 4 (mems 3967) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 3967) (mems 847872) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 3967 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 847872) (mems 3967) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 847872).card+0 ≤ 41+(mems 0).card+(masks adj (mems 847872) (mems 3967)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 3967).erase 0=mems 3966 := by decide +kernel
      change Safe 4 ((mems 3967).erase (0 : V))
      rw [eq]; exact (fromGood g26)
    · intro _; have eq : (mems 3967).erase 1=mems 3965 := by decide +kernel
      change Safe 4 ((mems 3967).erase (1 : V))
      rw [eq]; exact (fromGood g60)
    · intro _; have eq : (mems 3967).erase 2=mems 3963 := by decide +kernel
      change Safe 4 ((mems 3967).erase (2 : V))
      rw [eq]; exact (fromGood g87)
    · intro _; have eq : (mems 3967).erase 3=mems 3959 := by decide +kernel
      change Safe 4 ((mems 3967).erase (3 : V))
      rw [eq]; exact (fromGood g106)
    · intro _; have eq : (mems 3967).erase 4=mems 3951 := by decide +kernel
      change Safe 4 ((mems 3967).erase (4 : V))
      rw [eq]; exact (fromGood g120)
    · intro _; have eq : (mems 3967).erase 5=mems 3935 := by decide +kernel
      change Safe 4 ((mems 3967).erase (5 : V))
      rw [eq]; exact (fromGood g138)
    · intro _; have eq : (mems 3967).erase 6=mems 3903 := by decide +kernel
      change Safe 4 ((mems 3967).erase (6 : V))
      rw [eq]; exact (fromGood g151)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 3967).erase 8=mems 3711 := by decide +kernel
      change Safe 4 ((mems 3967).erase (8 : V))
      rw [eq]; exact (fromGood g162)
    · intro _; have eq : (mems 3967).erase 9=mems 3455 := by decide +kernel
      change Safe 4 ((mems 3967).erase (9 : V))
      rw [eq]; exact (fromGood g164)
    · intro _; have eq : (mems 3967).erase 10=mems 2943 := by decide +kernel
      change Safe 4 ((mems 3967).erase (10 : V))
      rw [eq]; exact (fromGood g166)
    · intro _; have eq : (mems 3967).erase 11=mems 1919 := by decide +kernel
      change Safe 4 ((mems 3967).erase (11 : V))
      rw [eq]; exact (fromGood g168)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g170 : Good adj 4 (mems 3323) := pivotRow adj mems 4 3323 1589248 0 524288 [(19,1078016)] 0 3322 (by decide +kernel) g29
theorem g171 : Good adj 4 (mems 3327) := pivotRow adj mems 4 3327 77824 1 65536 [(16,176641)] 2 3323 (by decide +kernel) g170
theorem g172 : Good adj 4 (mems 2811) := pivotRow adj mems 4 2811 1589248 0 524288 [(19,1139968)] 0 2810 (by decide +kernel) g33
theorem g173 : Good adj 4 (mems 2815) := pivotRow adj mems 4 2815 77824 1 4096 [(12,369665)] 2 2811 (by decide +kernel) g172
theorem g174 : Good adj 4 (mems 1787) := pivotRow adj mems 4 1787 1589248 0 1048576 [(20,612608)] 0 1786 (by decide +kernel) g37
theorem g175 : Good adj 4 (mems 1791) := pivotRow adj mems 4 1791 77824 1 8192 [(13,235521)] 2 1787 (by decide +kernel) g174
theorem s176 : Safe 4 (mems 3839) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 3839) (mems 1667072) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 3839 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 1667072) (mems 3839) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 1667072).card+0 ≤ 41+(mems 0).card+(masks adj (mems 1667072) (mems 3839)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 3839).erase 0=mems 3838 := by decide +kernel
      change Safe 4 ((mems 3839).erase (0 : V))
      rw [eq]; exact (fromGood g27)
    · intro _; have eq : (mems 3839).erase 1=mems 3837 := by decide +kernel
      change Safe 4 ((mems 3839).erase (1 : V))
      rw [eq]; exact (fromGood g64)
    · intro _; have eq : (mems 3839).erase 2=mems 3835 := by decide +kernel
      change Safe 4 ((mems 3839).erase (2 : V))
      rw [eq]; exact (fromGood g88)
    · intro _; have eq : (mems 3839).erase 3=mems 3831 := by decide +kernel
      change Safe 4 ((mems 3839).erase (3 : V))
      rw [eq]; exact (fromGood g107)
    · intro _; have eq : (mems 3839).erase 4=mems 3823 := by decide +kernel
      change Safe 4 ((mems 3839).erase (4 : V))
      rw [eq]; exact (fromGood g121)
    · intro _; have eq : (mems 3839).erase 5=mems 3807 := by decide +kernel
      change Safe 4 ((mems 3839).erase (5 : V))
      rw [eq]; exact (fromGood g142)
    · intro _; have eq : (mems 3839).erase 6=mems 3775 := by decide +kernel
      change Safe 4 ((mems 3839).erase (6 : V))
      rw [eq]; exact (fromGood g152)
    · intro _; have eq : (mems 3839).erase 7=mems 3711 := by decide +kernel
      change Safe 4 ((mems 3839).erase (7 : V))
      rw [eq]; exact (fromGood g162)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 3839).erase 9=mems 3327 := by decide +kernel
      change Safe 4 ((mems 3839).erase (9 : V))
      rw [eq]; exact (fromGood g171)
    · intro _; have eq : (mems 3839).erase 10=mems 2815 := by decide +kernel
      change Safe 4 ((mems 3839).erase (10 : V))
      rw [eq]; exact (fromGood g173)
    · intro _; have eq : (mems 3839).erase 11=mems 1791 := by decide +kernel
      change Safe 4 ((mems 3839).erase (11 : V))
      rw [eq]; exact (fromGood g175)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g177 : Good adj 4 (mems 2551) := pivotRow adj mems 4 2551 1085440 0 4096 [(12,1107456)] 1 2549 (by decide +kernel) g67
theorem g178 : Good adj 4 (mems 2559) := pivotRow adj mems 4 2559 155648 2 131072 [(17,353282)] 3 2551 (by decide +kernel) g177
theorem g179 : Good adj 4 (mems 1533) := pivotRow adj mems 4 1533 155648 0 8192 [(13,186880)] 3 1525 (by decide +kernel) g111
theorem g180 : Good adj 4 (mems 1535) := pivotRow adj mems 4 1535 1085440 8 1048576 [(20,186880)] 1 1533 (by decide +kernel) g179
theorem s181 : Safe 4 (mems 3583) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 3583) (mems 1241088) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 3583 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 1241088) (mems 3583) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 1241088).card+0 ≤ 41+(mems 0).card+(masks adj (mems 1241088) (mems 3583)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 3583).erase 0=mems 3582 := by decide +kernel
      change Safe 4 ((mems 3583).erase (0 : V))
      rw [eq]; exact (fromGood g31)
    · intro _; have eq : (mems 3583).erase 1=mems 3581 := by decide +kernel
      change Safe 4 ((mems 3583).erase (1 : V))
      rw [eq]; exact (fromGood g65)
    · intro _; have eq : (mems 3583).erase 2=mems 3579 := by decide +kernel
      change Safe 4 ((mems 3583).erase (2 : V))
      rw [eq]; exact (fromGood g90)
    · intro _; have eq : (mems 3583).erase 3=mems 3575 := by decide +kernel
      change Safe 4 ((mems 3583).erase (3 : V))
      rw [eq]; exact (fromGood g108)
    · intro _; have eq : (mems 3583).erase 4=mems 3567 := by decide +kernel
      change Safe 4 ((mems 3583).erase (4 : V))
      rw [eq]; exact (fromGood g125)
    · intro _; have eq : (mems 3583).erase 5=mems 3551 := by decide +kernel
      change Safe 4 ((mems 3583).erase (5 : V))
      rw [eq]; exact (fromGood g143)
    · intro _; have eq : (mems 3583).erase 6=mems 3519 := by decide +kernel
      change Safe 4 ((mems 3583).erase (6 : V))
      rw [eq]; exact (fromGood g156)
    · intro _; have eq : (mems 3583).erase 7=mems 3455 := by decide +kernel
      change Safe 4 ((mems 3583).erase (7 : V))
      rw [eq]; exact (fromGood g164)
    · intro _; have eq : (mems 3583).erase 8=mems 3327 := by decide +kernel
      change Safe 4 ((mems 3583).erase (8 : V))
      rw [eq]; exact (fromGood g171)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 3583).erase 10=mems 2559 := by decide +kernel
      change Safe 4 ((mems 3583).erase (10 : V))
      rw [eq]; exact (fromGood g178)
    · intro _; have eq : (mems 3583).erase 11=mems 1535 := by decide +kernel
      change Safe 4 ((mems 3583).erase (11 : V))
      rw [eq]; exact (fromGood g180)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g182 : Good adj 4 (mems 1023) := pivotRow adj mems 4 1023 114688 0 0 [] 6 959 (by decide +kernel) g157
theorem s183 : Safe 4 (mems 3071) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 3071) (mems 1433600) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 3071 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 1433600) (mems 3071) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 1433600).card+0 ≤ 41+(mems 0).card+(masks adj (mems 1433600) (mems 3071)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 3071).erase 0=mems 3070 := by decide +kernel
      change Safe 4 ((mems 3071).erase (0 : V))
      rw [eq]; exact (fromGood g35)
    · intro _; have eq : (mems 3071).erase 1=mems 3069 := by decide +kernel
      change Safe 4 ((mems 3071).erase (1 : V))
      rw [eq]; exact (fromGood g69)
    · intro _; have eq : (mems 3071).erase 2=mems 3067 := by decide +kernel
      change Safe 4 ((mems 3071).erase (2 : V))
      rw [eq]; exact (fromGood g94)
    · intro _; have eq : (mems 3071).erase 3=mems 3063 := by decide +kernel
      change Safe 4 ((mems 3071).erase (3 : V))
      rw [eq]; exact (fromGood g109)
    · intro _; have eq : (mems 3071).erase 4=mems 3055 := by decide +kernel
      change Safe 4 ((mems 3071).erase (4 : V))
      rw [eq]; exact (fromGood g129)
    · intro _; have eq : (mems 3071).erase 5=mems 3039 := by decide +kernel
      change Safe 4 ((mems 3071).erase (5 : V))
      rw [eq]; exact (fromGood g144)
    · intro _; have eq : (mems 3071).erase 6=mems 3007 := by decide +kernel
      change Safe 4 ((mems 3071).erase (6 : V))
      rw [eq]; exact (fromGood g158)
    · intro _; have eq : (mems 3071).erase 7=mems 2943 := by decide +kernel
      change Safe 4 ((mems 3071).erase (7 : V))
      rw [eq]; exact (fromGood g166)
    · intro _; have eq : (mems 3071).erase 8=mems 2815 := by decide +kernel
      change Safe 4 ((mems 3071).erase (8 : V))
      rw [eq]; exact (fromGood g173)
    · intro _; have eq : (mems 3071).erase 9=mems 2559 := by decide +kernel
      change Safe 4 ((mems 3071).erase (9 : V))
      rw [eq]; exact (fromGood g178)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 3071).erase 11=mems 1023 := by decide +kernel
      change Safe 4 ((mems 3071).erase (11 : V))
      rw [eq]; exact (fromGood g182)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem s184 : Safe 4 (mems 2047) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 2047) (mems 774144) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 2047 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 774144) (mems 2047) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 774144).card+0 ≤ 41+(mems 0).card+(masks adj (mems 774144) (mems 2047)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 2047).erase 0=mems 2046 := by decide +kernel
      change Safe 4 ((mems 2047).erase (0 : V))
      rw [eq]; exact (fromGood g39)
    · intro _; have eq : (mems 2047).erase 1=mems 2045 := by decide +kernel
      change Safe 4 ((mems 2047).erase (1 : V))
      rw [eq]; exact (fromGood g73)
    · intro _; have eq : (mems 2047).erase 2=mems 2043 := by decide +kernel
      change Safe 4 ((mems 2047).erase (2 : V))
      rw [eq]; exact (fromGood g96)
    · intro _; have eq : (mems 2047).erase 3=mems 2039 := by decide +kernel
      change Safe 4 ((mems 2047).erase (3 : V))
      rw [eq]; exact (fromGood g113)
    · intro _; have eq : (mems 2047).erase 4=mems 2031 := by decide +kernel
      change Safe 4 ((mems 2047).erase (4 : V))
      rw [eq]; exact (fromGood g133)
    · intro _; have eq : (mems 2047).erase 5=mems 2015 := by decide +kernel
      change Safe 4 ((mems 2047).erase (5 : V))
      rw [eq]; exact (fromGood g148)
    · intro _; have eq : (mems 2047).erase 6=mems 1983 := by decide +kernel
      change Safe 4 ((mems 2047).erase (6 : V))
      rw [eq]; exact (fromGood g159)
    · intro _; have eq : (mems 2047).erase 7=mems 1919 := by decide +kernel
      change Safe 4 ((mems 2047).erase (7 : V))
      rw [eq]; exact (fromGood g168)
    · intro _; have eq : (mems 2047).erase 8=mems 1791 := by decide +kernel
      change Safe 4 ((mems 2047).erase (8 : V))
      rw [eq]; exact (fromGood g175)
    · intro _; have eq : (mems 2047).erase 9=mems 1535 := by decide +kernel
      change Safe 4 ((mems 2047).erase (9 : V))
      rw [eq]; exact (fromGood g180)
    · intro _; have eq : (mems 2047).erase 10=mems 1023 := by decide +kernel
      change Safe 4 ((mems 2047).erase (10 : V))
      rw [eq]; exact (fromGood g182)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem s185 : Safe 4 (mems 4095) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 4095) (mems 503808) (mems 1) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 4095 from (by rw [eq])) datum
    have stable : ∀ a∈mems 2093056,∀ b∈mems 2093056,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 2093056) (mems 503808) (mems 4095) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 1).card+2*(mems 503808).card+0 ≤ 41+(mems 0).card+(masks adj (mems 503808) (mems 4095)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro _; have eq : (mems 4095).erase 0=mems 4094 := by decide +kernel
      change Safe 4 ((mems 4095).erase (0 : V))
      rw [eq]; exact s40
    · intro _; have eq : (mems 4095).erase 1=mems 4093 := by decide +kernel
      change Safe 4 ((mems 4095).erase (1 : V))
      rw [eq]; exact s74
    · intro _; have eq : (mems 4095).erase 2=mems 4091 := by decide +kernel
      change Safe 4 ((mems 4095).erase (2 : V))
      rw [eq]; exact s97
    · intro _; have eq : (mems 4095).erase 3=mems 4087 := by decide +kernel
      change Safe 4 ((mems 4095).erase (3 : V))
      rw [eq]; exact s114
    · intro _; have eq : (mems 4095).erase 4=mems 4079 := by decide +kernel
      change Safe 4 ((mems 4095).erase (4 : V))
      rw [eq]; exact s134
    · intro _; have eq : (mems 4095).erase 5=mems 4063 := by decide +kernel
      change Safe 4 ((mems 4095).erase (5 : V))
      rw [eq]; exact s149
    · intro _; have eq : (mems 4095).erase 6=mems 4031 := by decide +kernel
      change Safe 4 ((mems 4095).erase (6 : V))
      rw [eq]; exact s160
    · intro _; have eq : (mems 4095).erase 7=mems 3967 := by decide +kernel
      change Safe 4 ((mems 4095).erase (7 : V))
      rw [eq]; exact s169
    · intro _; have eq : (mems 4095).erase 8=mems 3839 := by decide +kernel
      change Safe 4 ((mems 4095).erase (8 : V))
      rw [eq]; exact s176
    · intro _; have eq : (mems 4095).erase 9=mems 3583 := by decide +kernel
      change Safe 4 ((mems 4095).erase (9 : V))
      rw [eq]; exact s181
    · intro _; have eq : (mems 4095).erase 10=mems 3071 := by decide +kernel
      change Safe 4 ((mems 4095).erase (10 : V))
      rw [eq]; exact s183
    · intro _; have eq : (mems 4095).erase 11=mems 2047 := by decide +kernel
      change Safe 4 ((mems 4095).erase (11 : V))
      rw [eq]; exact s184
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
theorem g186 : Good adj 4 (mems 7073) := directRow adj mems 4 7073 786432 4224 786432 [(18,565392),(19,287874)] (by decide +kernel)
theorem g187 : Good adj 4 (mems 7137) := pivotRow adj mems 4 7137 98304 6145 98304 [(15,204819),(16,425989)] 6 7073 (by decide +kernel) g186
theorem g188 : Good adj 4 (mems 7145) := pivotRow adj mems 4 7145 155648 4608 155648 [(13,933894),(14,729106),(17,353282)] 3 7137 (by decide +kernel) g187
theorem g189 : Good adj 4 (mems 10115) := directRow adj mems 4 10115 655360 8194 655360 [(17,624664),(19,215074)] (by decide +kernel)
theorem g190 : Good adj 4 (mems 10179) := pivotRow adj mems 4 10179 98304 9217 98304 [(15,202785),(16,425989)] 6 10115 (by decide +kernel) g189
theorem g191 : Good adj 4 (mems 10195) := pivotRow adj mems 4 10195 282624 8320 282624 [(12,835716),(14,823432),(18,219168)] 4 10179 (by decide +kernel) g190
theorem g192 : Good adj 4 (mems 13249) := directRow adj mems 4 13249 65540 257 65540 [(2,68923),(16,409638)] (by decide +kernel)
theorem g193 : Good adj 4 (mems 19106) := directRow adj mems 4 19106 1048576 16928 1048576 [(20,78081)] (by decide +kernel)
theorem g194 : Good adj 4 (mems 20130) := pivotRow adj mems 4 20130 528384 18560 528384 [(12,559260),(19,78081)] 10 19106 (by decide +kernel) g193
theorem g195 : Good adj 4 (mems 20386) := pivotRow adj mems 4 20386 163840 18944 163840 [(15,143937),(17,104457)] 8 20130 (by decide +kernel) g194
theorem g196 : Good adj 4 (mems 20390) := pivotRow adj mems 4 20390 77824 16640 77824 [(12,237585),(13,364553),(16,405569)] 2 20386 (by decide +kernel) g195
theorem g197 : Good adj 4 (mems 23456) := directRow adj mems 4 23456 262160 160 262160 [(4,263407),(18,107537)] (by decide +kernel)
theorem g198 : Good adj 4 (mems 26498) := directRow adj mems 4 26498 131080 514 131080 [(3,133751),(17,104457)] (by decide +kernel)
theorem g199 : Good adj 4 (mems 21376) := directRow adj mems 4 21376 16 896 16 [(4,263407)] (by decide +kernel)
theorem g200 : Good adj 4 (mems 29568) := pivotRow adj mems 4 29568 12 896 12 [(2,68923),(3,133751)] 13 21376 (by decide +kernel) g199
theorem g201 : Good adj 4 (mems 36497) := directRow adj mems 4 36497 786432 32896 786432 [(18,537024),(19,282784)] (by decide +kernel)
theorem g202 : Good adj 4 (mems 36505) := pivotRow adj mems 4 36505 147456 35328 147456 [(14,661568),(17,88352)] 3 36497 (by decide +kernel) g201
theorem g203 : Good adj 4 (mems 36509) := pivotRow adj mems 4 36509 77824 32769 77824 [(12,466947),(13,462881),(16,405569)] 2 36505 (by decide +kernel) g202
theorem g204 : Good adj 4 (mems 39561) := directRow adj mems 4 39561 1048578 520 1048578 [(1,1050492),(20,91394)] (by decide +kernel)
theorem g205 : Good adj 4 (mems 42641) := directRow adj mems 4 42641 524320 144 524320 [(5,526814),(19,88352)] (by decide +kernel)
theorem g206 : Good adj 4 (mems 41601) := directRow adj mems 4 41601 32 641 32 [(5,526814)] (by decide +kernel)
theorem g207 : Good adj 4 (mems 45697) := pivotRow adj mems 4 45697 6 641 6 [(1,1050492),(2,68923)] 12 41601 (by decide +kernel) g206
theorem g208 : Good adj 4 (mems 52868) := directRow adj mems 4 52868 65600 3072 65600 [(6,68923),(16,397409)] (by decide +kernel)
theorem g209 : Good adj 4 (mems 51840) := directRow adj mems 4 51840 64 2688 64 [(6,68923)] (by decide +kernel)
theorem g210 : Good adj 4 (mems 55936) := pivotRow adj mems 4 55936 18 2688 18 [(1,1050492),(4,263407)] 12 51840 (by decide +kernel) g209
theorem g211 : Good adj 4 (mems 50816) := directRow adj mems 4 50816 64 1664 64 [(6,68923)] (by decide +kernel)
theorem g212 : Good adj 4 (mems 59008) := pivotRow adj mems 4 59008 40 1664 40 [(3,133751),(5,526814)] 13 50816 (by decide +kernel) g211
theorem g213 : Good adj 4 (mems 57984) := directRow adj mems 4 57984 8 33408 8 [(3,133751)] (by decide +kernel)
theorem g214 : Good adj 4 (mems 62080) := pivotRow adj mems 4 62080 6 17024 6 [(1,1050492),(2,68923)] 12 57984 (by decide +kernel) g213
theorem g215 : Good adj 4 (mems 67851) := directRow adj mems 4 67851 1048576 65800 1048576 [(20,29568)] (by decide +kernel)
theorem g216 : Good adj 4 (mems 68875) := pivotRow adj mems 4 68875 135168 67585 135168 [(12,166421),(17,45697)] 10 67851 (by decide +kernel) g215
theorem g217 : Good adj 4 (mems 68907) := pivotRow adj mems 4 68907 40960 66561 40960 [(13,312452),(15,143937)] 5 68875 (by decide +kernel) g216
theorem g218 : Good adj 4 (mems 68923) := pivotRow adj mems 4 68923 282624 65568 282624 [(12,835716),(14,798912),(18,62080)] 4 68907 (by decide +kernel) g217
theorem g219 : Good adj 4 (mems 71977) := directRow adj mems 4 71977 8196 257 8196 [(2,10195),(13,312452)] (by decide +kernel)
theorem g220 : Good adj 4 (mems 75027) := directRow adj mems 4 75027 4100 257 4100 [(2,7145),(12,182788)] (by decide +kernel)
theorem g221 : Good adj 4 (mems 78081) := directRow adj mems 4 78081 4 257 0 [] (by decide +kernel)
theorem g222 : Good adj 4 (mems 85282) := directRow adj mems 4 85282 32832 3072 32832 [(6,36509),(15,143937)] (by decide +kernel)
theorem g223 : Good adj 4 (mems 84256) := directRow adj mems 4 84256 64 2336 64 [(6,36509)] (by decide +kernel)
theorem g224 : Good adj 4 (mems 88352) := pivotRow adj mems 4 88352 20 2336 20 [(2,10195),(4,263407)] 12 84256 (by decide +kernel) g223
theorem g225 : Good adj 4 (mems 83202) := directRow adj mems 4 83202 64 1282 64 [(6,36509)] (by decide +kernel)
theorem g226 : Good adj 4 (mems 91394) := pivotRow adj mems 4 91394 12 1282 12 [(2,7145),(3,133751)] 13 83202 (by decide +kernel) g225
theorem g227 : Good adj 4 (mems 101401) := directRow adj mems 4 101401 16448 3072 16448 [(6,20390),(14,537024)] (by decide +kernel)
theorem g228 : Good adj 4 (mems 100361) := directRow adj mems 4 100361 64 2057 64 [(6,20390)] (by decide +kernel)
theorem g229 : Good adj 4 (mems 104457) := pivotRow adj mems 4 104457 6 2057 6 [(1,1050492),(2,10195)] 12 100361 (by decide +kernel) g228
theorem g230 : Good adj 4 (mems 99345) := directRow adj mems 4 99345 64 1041 64 [(6,20390)] (by decide +kernel)
theorem g231 : Good adj 4 (mems 107537) := pivotRow adj mems 4 107537 36 1041 36 [(2,7145),(5,526814)] 13 99345 (by decide +kernel) g230
theorem g232 : Good adj 4 (mems 117760) := directRow adj mems 4 117760 64 3072 0 [] (by decide +kernel)
theorem g233 : Good adj 4 (mems 133683) := directRow adj mems 4 133683 786432 131074 786432 [(18,537024),(19,287874)] (by decide +kernel)
theorem g234 : Good adj 4 (mems 133747) := pivotRow adj mems 4 133747 49152 133632 49152 [(14,563336),(15,29568)] 6 133683 (by decide +kernel) g233
theorem g235 : Good adj 4 (mems 133751) := pivotRow adj mems 4 133751 77824 131073 77824 [(12,369665),(13,364553),(16,307329)] 2 133747 (by decide +kernel) g234
theorem g236 : Good adj 4 (mems 137825) := directRow adj mems 4 137825 525312 2112 525312 [(10,526814),(19,91394)] (by decide +kernel)
theorem g237 : Good adj 4 (mems 139859) := directRow adj mems 4 139859 16392 514 16392 [(3,20390),(14,563336)] (by decide +kernel)
theorem g238 : Good adj 4 (mems 135745) := directRow adj mems 4 135745 1024 577 1024 [(10,526814)] (by decide +kernel)
theorem g239 : Good adj 4 (mems 143937) := pivotRow adj mems 4 143937 12 577 12 [(2,68923),(3,20390)] 13 135745 (by decide +kernel) g238
theorem g240 : Good adj 4 (mems 150054) := directRow adj mems 4 150054 8200 514 8200 [(3,10195),(13,299145)] (by decide +kernel)
theorem g241 : Good adj 4 (mems 137760) := directRow adj mems 4 137760 1024 2592 1024 [(10,526814)] (by decide +kernel)
theorem g242 : Good adj 4 (mems 154144) := pivotRow adj mems 4 154144 24 2592 24 [(3,10195),(4,263407)] 14 137760 (by decide +kernel) g241
theorem g243 : Good adj 4 (mems 156162) := directRow adj mems 4 156162 8 514 0 [] (by decide +kernel)
theorem g244 : Good adj 4 (mems 166421) := directRow adj mems 4 166421 262400 5 262400 [(8,263407),(18,78081)] (by decide +kernel)
theorem g245 : Good adj 4 (mems 137729) := directRow adj mems 4 137729 1024 2561 1024 [(10,526814)] (by decide +kernel)
theorem g246 : Good adj 4 (mems 170497) := pivotRow adj mems 4 170497 258 2561 258 [(1,1050492),(8,263407)] 15 137729 (by decide +kernel) g245
theorem g247 : Good adj 4 (mems 164369) := directRow adj mems 4 164369 256 529 256 [(8,263407)] (by decide +kernel)
theorem g248 : Good adj 4 (mems 172561) := pivotRow adj mems 4 172561 40 529 40 [(3,20390),(5,526814)] 13 164369 (by decide +kernel) g247
theorem g249 : Good adj 4 (mems 172545) := directRow adj mems 4 172545 8 33281 8 [(3,20390)] (by decide +kernel)
theorem g250 : Good adj 4 (mems 176641) := pivotRow adj mems 4 176641 6 131585 6 [(1,1050492),(2,68923)] 12 172545 (by decide +kernel) g249
theorem g251 : Good adj 4 (mems 166404) := directRow adj mems 4 166404 256 2564 256 [(8,263407)] (by decide +kernel)
theorem g252 : Good adj 4 (mems 182788) := pivotRow adj mems 4 182788 72 2564 72 [(3,10195),(6,68923)] 14 166404 (by decide +kernel) g251
theorem g253 : Good adj 4 (mems 186880) := directRow adj mems 4 186880 10 2560 10 [(1,1050492),(3,10195)] (by decide +kernel)
theorem g254 : Good adj 4 (mems 198707) := directRow adj mems 4 198707 1048704 48 1048704 [(7,1050492),(20,29568)] (by decide +kernel)
theorem g255 : Good adj 4 (mems 137249) := directRow adj mems 4 137249 1024 2081 1024 [(10,526814)] (by decide +kernel)
theorem g256 : Good adj 4 (mems 202785) := pivotRow adj mems 4 202785 132 2081 132 [(2,10195),(7,1050492)] 16 137249 (by decide +kernel) g255
theorem g257 : Good adj 4 (mems 196627) := directRow adj mems 4 196627 128 19 128 [(7,1050492)] (by decide +kernel)
theorem g258 : Good adj 4 (mems 204819) := pivotRow adj mems 4 204819 12 19 12 [(2,7145),(3,20390)] 13 196627 (by decide +kernel) g257
theorem g259 : Good adj 4 (mems 198690) := directRow adj mems 4 198690 128 2082 128 [(7,1050492)] (by decide +kernel)
theorem g260 : Good adj 4 (mems 215074) := pivotRow adj mems 4 215074 72 2082 72 [(3,10195),(6,36509)] 14 198690 (by decide +kernel) g259
theorem g261 : Good adj 4 (mems 215072) := directRow adj mems 4 215072 8 67616 8 [(3,10195)] (by decide +kernel)
theorem g262 : Good adj 4 (mems 219168) := pivotRow adj mems 4 219168 20 133152 20 [(2,10195),(4,263407)] 12 215072 (by decide +kernel) g261
theorem g263 : Good adj 4 (mems 165905) := directRow adj mems 4 165905 256 2065 256 [(8,263407)] (by decide +kernel)
theorem g264 : Good adj 4 (mems 231441) := pivotRow adj mems 4 231441 192 2065 192 [(6,20390),(7,1050492)] 16 165905 (by decide +kernel) g263
theorem g265 : Good adj 4 (mems 231425) := directRow adj mems 4 231425 64 133121 64 [(6,20390)] (by decide +kernel)
theorem g266 : Good adj 4 (mems 235521) := pivotRow adj mems 4 235521 6 133121 6 [(1,1050492),(2,10195)] 12 231425 (by decide +kernel) g265
theorem g267 : Good adj 4 (mems 229393) := directRow adj mems 4 229393 64 131089 64 [(6,20390)] (by decide +kernel)
theorem g268 : Good adj 4 (mems 237585) := pivotRow adj mems 4 237585 12 32785 12 [(2,7145),(3,20390)] 13 229393 (by decide +kernel) g267
theorem g269 : Good adj 4 (mems 263339) := directRow adj mems 4 263339 655360 262146 655360 [(17,598290),(19,156162)] (by decide +kernel)
theorem g270 : Good adj 4 (mems 263403) := pivotRow adj mems 4 263403 49152 263296 49152 [(14,565392),(15,29568)] 6 263339 (by decide +kernel) g269
theorem g271 : Good adj 4 (mems 263407) := pivotRow adj mems 4 263407 77824 262145 77824 [(12,237585),(13,235521),(16,176641)] 2 263403 (by decide +kernel) g270
theorem g272 : Good adj 4 (mems 266473) := directRow adj mems 4 266473 16400 160 16400 [(4,20390),(14,565392)] (by decide +kernel)
theorem g273 : Good adj 4 (mems 271555) := directRow adj mems 4 271555 1050624 1088 1050624 [(11,1050492),(20,88352)] (by decide +kernel)
theorem g274 : Good adj 4 (mems 270529) := directRow adj mems 4 270529 2048 193 2048 [(11,1050492)] (by decide +kernel)
theorem g275 : Good adj 4 (mems 274625) := pivotRow adj mems 4 274625 20 193 20 [(2,68923),(4,20390)] 12 270529 (by decide +kernel) g274
theorem g276 : Good adj 4 (mems 279718) := directRow adj mems 4 279718 4112 160 4112 [(4,7145),(12,172561)] (by decide +kernel)
theorem g277 : Good adj 4 (mems 282784) := directRow adj mems 4 282784 16 160 0 [] (by decide +kernel)
theorem g278 : Good adj 4 (mems 271490) := directRow adj mems 4 271490 2048 1154 2048 [(11,1050492)] (by decide +kernel)
theorem g279 : Good adj 4 (mems 287874) := pivotRow adj mems 4 287874 24 1154 24 [(3,133751),(4,7145)] 14 271490 (by decide +kernel) g278
theorem g280 : Good adj 4 (mems 296077) := directRow adj mems 4 296077 131328 5 131328 [(8,133751),(17,78081)] (by decide +kernel)
theorem g281 : Good adj 4 (mems 295049) := directRow adj mems 4 295049 256 137 256 [(8,133751)] (by decide +kernel)
theorem g282 : Good adj 4 (mems 299145) := pivotRow adj mems 4 299145 18 137 18 [(1,1050492),(4,20390)] 12 295049 (by decide +kernel) g281
theorem g283 : Good adj 4 (mems 271489) := directRow adj mems 4 271489 2048 1153 2048 [(11,1050492)] (by decide +kernel)
theorem g284 : Good adj 4 (mems 304257) := pivotRow adj mems 4 304257 288 1153 288 [(5,526814),(8,133751)] 15 271489 (by decide +kernel) g283
theorem g285 : Good adj 4 (mems 303233) := directRow adj mems 4 303233 32 262273 32 [(5,526814)] (by decide +kernel)
theorem g286 : Good adj 4 (mems 307329) := pivotRow adj mems 4 307329 6 262273 6 [(1,1050492),(2,68923)] 12 303233 (by decide +kernel) g285
theorem g287 : Good adj 4 (mems 296068) := directRow adj mems 4 296068 256 1156 256 [(8,133751)] (by decide +kernel)
theorem g288 : Good adj 4 (mems 312452) := pivotRow adj mems 4 312452 80 1156 80 [(4,7145),(6,68923)] 14 296068 (by decide +kernel) g287
theorem g289 : Good adj 4 (mems 304256) := directRow adj mems 4 304256 32 263296 32 [(5,526814)] (by decide +kernel)
theorem g290 : Good adj 4 (mems 320640) := pivotRow adj mems 4 320640 24 33920 24 [(3,133751),(4,7145)] 14 304256 (by decide +kernel) g289
theorem g291 : Good adj 4 (mems 328747) := directRow adj mems 4 328747 524800 10 524800 [(9,526814),(19,29568)] (by decide +kernel)
theorem g292 : Good adj 4 (mems 327721) := directRow adj mems 4 327721 512 41 512 [(9,526814)] (by decide +kernel)
theorem g293 : Good adj 4 (mems 331817) := pivotRow adj mems 4 331817 20 41 20 [(2,10195),(4,20390)] 12 327721 (by decide +kernel) g292
theorem g294 : Good adj 4 (mems 271363) := directRow adj mems 4 271363 2048 1027 2048 [(11,1050492)] (by decide +kernel)
theorem g295 : Good adj 4 (mems 336899) := pivotRow adj mems 4 336899 516 1027 516 [(2,7145),(9,526814)] 16 271363 (by decide +kernel) g294
theorem g296 : Good adj 4 (mems 328738) := directRow adj mems 4 328738 512 1058 512 [(9,526814)] (by decide +kernel)
theorem g297 : Good adj 4 (mems 345122) := pivotRow adj mems 4 345122 80 1058 80 [(4,7145),(6,36509)] 14 328738 (by decide +kernel) g296
theorem g298 : Good adj 4 (mems 345090) := directRow adj mems 4 345090 16 66562 16 [(4,7145)] (by decide +kernel)
theorem g299 : Good adj 4 (mems 353282) := pivotRow adj mems 4 353282 12 263170 12 [(2,7145),(3,133751)] 13 345090 (by decide +kernel) g298
theorem g300 : Good adj 4 (mems 328713) := directRow adj mems 4 328713 512 1033 512 [(9,526814)] (by decide +kernel)
theorem g301 : Good adj 4 (mems 361481) := pivotRow adj mems 4 361481 320 1033 320 [(6,20390),(8,133751)] 15 328713 (by decide +kernel) g300
theorem g302 : Good adj 4 (mems 360457) := directRow adj mems 4 360457 64 262153 64 [(6,20390)] (by decide +kernel)
theorem g303 : Good adj 4 (mems 364553) := pivotRow adj mems 4 364553 6 262153 6 [(1,1050492),(2,10195)] 12 360457 (by decide +kernel) g302
theorem g304 : Good adj 4 (mems 361473) := directRow adj mems 4 361473 64 263169 64 [(6,20390)] (by decide +kernel)
theorem g305 : Good adj 4 (mems 369665) := pivotRow adj mems 4 369665 36 263169 36 [(2,7145),(5,526814)] 13 361473 (by decide +kernel) g304
theorem g306 : Good adj 4 (mems 393319) := directRow adj mems 4 393319 33024 5 33024 [(8,36509),(15,29568)] (by decide +kernel)
theorem g307 : Good adj 4 (mems 135265) := directRow adj mems 4 135265 1024 97 1024 [(10,526814)] (by decide +kernel)
theorem g308 : Good adj 4 (mems 397409) := pivotRow adj mems 4 397409 272 97 272 [(4,20390),(8,36509)] 18 135265 (by decide +kernel) g307
theorem g309 : Good adj 4 (mems 270403) := directRow adj mems 4 270403 2048 67 2048 [(11,1050492)] (by decide +kernel)
theorem g310 : Good adj 4 (mems 401475) := pivotRow adj mems 4 401475 264 67 264 [(3,20390),(8,36509)] 17 270403 (by decide +kernel) g309
theorem g311 : Good adj 4 (mems 397377) := directRow adj mems 4 397377 16 131137 16 [(4,20390)] (by decide +kernel)
theorem g312 : Good adj 4 (mems 405569) := pivotRow adj mems 4 405569 12 262209 12 [(2,68923),(3,20390)] 13 397377 (by decide +kernel) g311
theorem g313 : Good adj 4 (mems 393254) := directRow adj mems 4 393254 256 38 256 [(8,36509)] (by decide +kernel)
theorem g314 : Good adj 4 (mems 409638) := pivotRow adj mems 4 409638 24 38 24 [(3,10195),(4,7145)] 14 393254 (by decide +kernel) g313
theorem g315 : Good adj 4 (mems 425989) := directRow adj mems 4 425989 256 5 0 [] (by decide +kernel)
theorem g316 : Good adj 4 (mems 327715) := directRow adj mems 4 327715 512 35 512 [(9,526814)] (by decide +kernel)
theorem g317 : Good adj 4 (mems 458787) := pivotRow adj mems 4 458787 384 35 384 [(7,1050492),(8,36509)] 17 327715 (by decide +kernel) g316
theorem g318 : Good adj 4 (mems 458785) := directRow adj mems 4 458785 128 262177 128 [(7,1050492)] (by decide +kernel)
theorem g319 : Good adj 4 (mems 462881) := pivotRow adj mems 4 462881 20 131105 20 [(2,10195),(4,20390)] 12 458785 (by decide +kernel) g318
theorem g320 : Good adj 4 (mems 458755) := directRow adj mems 4 458755 128 262147 128 [(7,1050492)] (by decide +kernel)
theorem g321 : Good adj 4 (mems 466947) := pivotRow adj mems 4 466947 12 262147 12 [(2,7145),(3,20390)] 13 458755 (by decide +kernel) g320
theorem g322 : Good adj 4 (mems 458786) := directRow adj mems 4 458786 128 262178 128 [(7,1050492)] (by decide +kernel)
theorem g323 : Good adj 4 (mems 475170) := pivotRow adj mems 4 475170 24 65570 24 [(3,10195),(4,7145)] 14 458786 (by decide +kernel) g322
theorem g324 : Good adj 4 (mems 499713) := directRow adj mems 4 499713 260 1 4 [(2,7145)] (by decide +kernel)
theorem g325 : Good adj 4 (mems 503809) := pivotRow adj mems 4 503809 22 131073 18 [(1,1050492),(4,20390)] 12 499713 (by decide +kernel) g324
theorem g326 : Good adj 4 (mems 526746) := directRow adj mems 4 526746 393216 524290 393216 [(17,336899),(18,143937)] (by decide +kernel)
theorem g327 : Good adj 4 (mems 526810) := pivotRow adj mems 4 526810 49152 526464 49152 [(14,45697),(15,154144)] 6 526746 (by decide +kernel) g326
theorem g328 : Good adj 4 (mems 526814) := pivotRow adj mems 4 526814 77824 524544 77824 [(12,369665),(13,462881),(16,176641)] 2 526810 (by decide +kernel) g327
theorem g329 : Good adj 4 (mems 530888) := directRow adj mems 4 530888 132096 2112 132096 [(10,133751),(17,107537)] (by decide +kernel)
theorem g330 : Good adj 4 (mems 532946) := directRow adj mems 4 532946 32800 144 32800 [(5,36509),(15,154144)] (by decide +kernel)
theorem g331 : Good adj 4 (mems 528832) := directRow adj mems 4 528832 1024 448 1024 [(10,133751)] (by decide +kernel)
theorem g332 : Good adj 4 (mems 537024) := pivotRow adj mems 4 537024 36 448 36 [(2,68923),(5,36509)] 13 528832 (by decide +kernel) g331
theorem g333 : Good adj 4 (mems 543110) := directRow adj mems 4 543110 1048577 260 1048577 [(0,1050492),(20,78081)] (by decide +kernel)
theorem g334 : Good adj 4 (mems 530816) := directRow adj mems 4 530816 1024 2432 1024 [(10,133751)] (by decide +kernel)
theorem g335 : Good adj 4 (mems 547200) := pivotRow adj mems 4 547200 17 2432 17 [(0,1050492),(4,263407)] 14 530816 (by decide +kernel) g334
theorem g336 : Good adj 4 (mems 532866) := directRow adj mems 4 532866 32 386 32 [(5,36509)] (by decide +kernel)
theorem g337 : Good adj 4 (mems 549250) := pivotRow adj mems 4 549250 9 386 9 [(0,1050492),(3,133751)] 14 532866 (by decide +kernel) g336
theorem g338 : Good adj 4 (mems 553344) := directRow adj mems 4 553344 5 384 5 [(0,1050492),(2,68923)] (by decide +kernel)
theorem g339 : Good adj 4 (mems 559260) := directRow adj mems 4 559260 8224 144 8224 [(5,10195),(13,282784)] (by decide +kernel)
theorem g340 : Good adj 4 (mems 530568) := directRow adj mems 4 530568 1024 2184 1024 [(10,133751)] (by decide +kernel)
theorem g341 : Good adj 4 (mems 563336) := pivotRow adj mems 4 563336 34 2184 34 [(1,1050492),(5,10195)] 15 530568 (by decide +kernel) g340
theorem g342 : Good adj 4 (mems 565392) := directRow adj mems 4 565392 32 144 0 [] (by decide +kernel)
theorem g343 : Good adj 4 (mems 51332) := directRow adj mems 4 51332 64 2180 64 [(6,68923)] (by decide +kernel)
theorem g344 : Good adj 4 (mems 575620) := pivotRow adj mems 4 575620 33 2180 33 [(0,1050492),(5,10195)] 19 51332 (by decide +kernel) g343
theorem g345 : Good adj 4 (mems 563328) := directRow adj mems 4 563328 2 526464 2 [(1,1050492)] (by decide +kernel)
theorem g346 : Good adj 4 (mems 579712) := pivotRow adj mems 4 579712 17 34944 17 [(0,1050492),(4,263407)] 14 563328 (by decide +kernel) g345
theorem g347 : Good adj 4 (mems 592154) := directRow adj mems 4 592154 262656 10 262656 [(9,263407),(18,45697)] (by decide +kernel)
theorem g348 : Good adj 4 (mems 530696) := directRow adj mems 4 530696 1024 2312 1024 [(10,133751)] (by decide +kernel)
theorem g349 : Good adj 4 (mems 596232) := pivotRow adj mems 4 596232 516 2312 516 [(2,10195),(9,263407)] 16 530696 (by decide +kernel) g348
theorem g350 : Good adj 4 (mems 590098) := directRow adj mems 4 590098 512 274 512 [(9,263407)] (by decide +kernel)
theorem g351 : Good adj 4 (mems 598290) := pivotRow adj mems 4 598290 36 274 36 [(2,7145),(5,36509)] 13 590098 (by decide +kernel) g350
theorem g352 : Good adj 4 (mems 592130) := directRow adj mems 4 592130 512 2306 512 [(9,263407)] (by decide +kernel)
theorem g353 : Good adj 4 (mems 608514) := pivotRow adj mems 4 608514 65 2306 65 [(0,1050492),(6,36509)] 14 592130 (by decide +kernel) g352
theorem g354 : Good adj 4 (mems 612608) := directRow adj mems 4 612608 5 2304 5 [(0,1050492),(2,10195)] (by decide +kernel)
theorem g355 : Good adj 4 (mems 614658) := directRow adj mems 4 614658 5 258 5 [(0,1050492),(2,7145)] (by decide +kernel)
theorem g356 : Good adj 4 (mems 591896) := directRow adj mems 4 591896 512 2072 512 [(9,263407)] (by decide +kernel)
theorem g357 : Good adj 4 (mems 624664) := pivotRow adj mems 4 624664 96 2072 96 [(5,10195),(6,20390)] 15 591896 (by decide +kernel) g356
theorem g358 : Good adj 4 (mems 624648) := directRow adj mems 4 624648 32 67592 32 [(5,10195)] (by decide +kernel)
theorem g359 : Good adj 4 (mems 628744) := pivotRow adj mems 4 628744 6 526344 6 [(1,1050492),(2,10195)] 12 624648 (by decide +kernel) g358
theorem g360 : Good adj 4 (mems 657494) := directRow adj mems 4 657494 5120 2112 5120 [(10,7145),(12,59008)] (by decide +kernel)
theorem g361 : Good adj 4 (mems 661568) := directRow adj mems 4 661568 1024 2112 0 [] (by decide +kernel)
theorem g362 : Good adj 4 (mems 655442) := directRow adj mems 4 655442 1024 82 1024 [(10,7145)] (by decide +kernel)
theorem g363 : Good adj 4 (mems 663634) := pivotRow adj mems 4 663634 40 82 40 [(3,20390),(5,36509)] 13 655442 (by decide +kernel) g362
theorem g364 : Good adj 4 (mems 657414) := directRow adj mems 4 657414 1024 2054 1024 [(10,7145)] (by decide +kernel)
theorem g365 : Good adj 4 (mems 673798) := pivotRow adj mems 4 673798 9 2054 9 [(0,1050492),(3,10195)] 14 657414 (by decide +kernel) g364
theorem g366 : Good adj 4 (mems 657428) := directRow adj mems 4 657428 1024 2068 1024 [(10,7145)] (by decide +kernel)
theorem g367 : Good adj 4 (mems 690196) := pivotRow adj mems 4 690196 288 2068 288 [(5,10195),(8,263407)] 15 657428 (by decide +kernel) g366
theorem g368 : Good adj 4 (mems 690180) := directRow adj mems 4 690180 32 133124 32 [(5,10195)] (by decide +kernel)
theorem g369 : Good adj 4 (mems 706564) := pivotRow adj mems 4 706564 9 34820 9 [(0,1050492),(3,10195)] 14 690180 (by decide +kernel) g368
theorem g370 : Good adj 4 (mems 657426) := directRow adj mems 4 657426 1024 2066 1024 [(10,7145)] (by decide +kernel)
theorem g371 : Good adj 4 (mems 722962) := pivotRow adj mems 4 722962 640 2066 640 [(7,1050492),(9,263407)] 16 657426 (by decide +kernel) g370
theorem g372 : Good adj 4 (mems 720914) := directRow adj mems 4 720914 128 524306 128 [(7,1050492)] (by decide +kernel)
theorem g373 : Good adj 4 (mems 729106) := pivotRow adj mems 4 729106 12 524306 12 [(2,7145),(3,20390)] 13 720914 (by decide +kernel) g372
theorem g374 : Good adj 4 (mems 722946) := directRow adj mems 4 722946 128 526338 128 [(7,1050492)] (by decide +kernel)
theorem g375 : Good adj 4 (mems 739330) := pivotRow adj mems 4 739330 9 67586 9 [(0,1050492),(3,10195)] 14 722946 (by decide +kernel) g374
theorem g376 : Good adj 4 (mems 722960) := directRow adj mems 4 722960 128 526352 128 [(7,1050492)] (by decide +kernel)
theorem g377 : Good adj 4 (mems 755728) := pivotRow adj mems 4 755728 96 133136 96 [(5,10195),(6,20390)] 15 722960 (by decide +kernel) g376
theorem g378 : Good adj 4 (mems 755712) := directRow adj mems 4 755712 32 198656 32 [(5,10195)] (by decide +kernel)
theorem g379 : Good adj 4 (mems 759808) := pivotRow adj mems 4 759808 1026 67584 2 [(1,1050492)] 12 755712 (by decide +kernel) g378
theorem g380 : Good adj 4 (mems 776192) := pivotRow adj mems 4 776192 73 6144 9 [(0,1050492),(3,10195)] 14 759808 (by decide +kernel) g379
theorem g381 : Good adj 4 (mems 786638) := directRow adj mems 4 786638 66048 10 66048 [(9,68923),(16,154144)] (by decide +kernel)
theorem g382 : Good adj 4 (mems 528584) := directRow adj mems 4 528584 1024 200 1024 [(10,133751)] (by decide +kernel)
theorem g383 : Good adj 4 (mems 790728) := pivotRow adj mems 4 790728 528 200 528 [(4,20390),(9,68923)] 18 528584 (by decide +kernel) g382
theorem g384 : Good adj 4 (mems 270530) := directRow adj mems 4 270530 2048 194 2048 [(11,1050492)] (by decide +kernel)
theorem g385 : Good adj 4 (mems 794818) := pivotRow adj mems 4 794818 544 194 544 [(5,36509),(9,68923)] 19 270530 (by decide +kernel) g384
theorem g386 : Good adj 4 (mems 794816) := directRow adj mems 4 794816 32 262336 32 [(5,36509)] (by decide +kernel)
theorem g387 : Good adj 4 (mems 798912) := pivotRow adj mems 4 798912 20 524480 20 [(2,68923),(4,20390)] 12 794816 (by decide +kernel) g386
theorem g388 : Good adj 4 (mems 786566) := directRow adj mems 4 786566 512 134 512 [(9,68923)] (by decide +kernel)
theorem g389 : Good adj 4 (mems 802950) := pivotRow adj mems 4 802950 17 134 17 [(0,1050492),(4,7145)] 14 786566 (by decide +kernel) g388
theorem g390 : Good adj 4 (mems 794754) := directRow adj mems 4 794754 32 262274 32 [(5,36509)] (by decide +kernel)
theorem g391 : Good adj 4 (mems 811138) := pivotRow adj mems 4 811138 9 262274 9 [(0,1050492),(3,133751)] 14 794754 (by decide +kernel) g390
theorem g392 : Good adj 4 (mems 786572) := directRow adj mems 4 786572 512 140 512 [(9,68923)] (by decide +kernel)
theorem g393 : Good adj 4 (mems 819340) := pivotRow adj mems 4 819340 288 140 288 [(5,10195),(8,133751)] 15 786572 (by decide +kernel) g392
theorem g394 : Good adj 4 (mems 819336) := directRow adj mems 4 819336 32 262280 32 [(5,10195)] (by decide +kernel)
theorem g395 : Good adj 4 (mems 823432) := pivotRow adj mems 4 823432 18 524424 18 [(1,1050492),(4,20390)] 12 819336 (by decide +kernel) g394
theorem g396 : Good adj 4 (mems 819332) := directRow adj mems 4 819332 32 262276 32 [(5,10195)] (by decide +kernel)
theorem g397 : Good adj 4 (mems 835716) := pivotRow adj mems 4 835716 17 32900 17 [(0,1050492),(4,7145)] 14 819332 (by decide +kernel) g396
theorem g398 : Good adj 4 (mems 798848) := directRow adj mems 4 798848 4 786560 4 [(2,68923)] (by decide +kernel)
theorem g399 : Good adj 4 (mems 831616) := pivotRow adj mems 4 831616 34 262272 2 [(1,1050492)] 15 798848 (by decide +kernel) g398
theorem g400 : Good adj 4 (mems 848000) := pivotRow adj mems 4 848000 25 32896 9 [(0,1050492),(3,133751)] 14 831616 (by decide +kernel) g399
theorem g401 : Good adj 4 (mems 851978) := directRow adj mems 4 851978 512 10 0 [] (by decide +kernel)
theorem g402 : Good adj 4 (mems 655430) := directRow adj mems 4 655430 1024 70 1024 [(10,7145)] (by decide +kernel)
theorem g403 : Good adj 4 (mems 917574) := pivotRow adj mems 4 917574 768 70 768 [(8,36509),(9,68923)] 18 655430 (by decide +kernel) g402
theorem g404 : Good adj 4 (mems 917570) := directRow adj mems 4 917570 256 524354 256 [(8,36509)] (by decide +kernel)
theorem g405 : Good adj 4 (mems 925762) := pivotRow adj mems 4 925762 40 262210 40 [(3,20390),(5,36509)] 13 917570 (by decide +kernel) g404
theorem g406 : Good adj 4 (mems 917510) := directRow adj mems 4 917510 256 524294 256 [(8,36509)] (by decide +kernel)
theorem g407 : Good adj 4 (mems 933894) := pivotRow adj mems 4 933894 9 262150 9 [(0,1050492),(3,10195)] 14 917510 (by decide +kernel) g406
theorem g408 : Good adj 4 (mems 925698) := directRow adj mems 4 925698 8 786434 8 [(3,20390)] (by decide +kernel)
theorem g409 : Good adj 4 (mems 991234) := pivotRow adj mems 4 991234 516 131074 4 [(2,7145)] 16 925698 (by decide +kernel) g408
theorem g410 : Good adj 4 (mems 1007618) := pivotRow adj mems 4 1007618 25 65538 17 [(0,1050492),(4,7145)] 14 991234 (by decide +kernel) g409
theorem g411 : Good adj 4 (mems 1050424) := directRow adj mems 4 1050424 393216 1048608 393216 [(17,274625),(18,202785)] (by decide +kernel)
theorem g412 : Good adj 4 (mems 1050488) := pivotRow adj mems 4 1050488 49152 1050112 49152 [(14,45697),(15,156162)] 6 1050424 (by decide +kernel) g411
theorem g413 : Good adj 4 (mems 1050492) := pivotRow adj mems 4 1050492 77824 1048832 77824 [(12,466947),(13,235521),(16,307329)] 2 1050488 (by decide +kernel) g412
theorem g414 : Good adj 4 (mems 1053544) := directRow adj mems 4 1053544 32770 520 32770 [(1,36509),(15,156162)] (by decide +kernel)
theorem g415 : Good adj 4 (mems 1058640) := directRow adj mems 4 1058640 264192 1088 264192 [(11,263407),(18,104457)] (by decide +kernel)
theorem g416 : Good adj 4 (mems 1057600) := directRow adj mems 4 1057600 2048 832 2048 [(11,263407)] (by decide +kernel)
theorem g417 : Good adj 4 (mems 1061696) := pivotRow adj mems 4 1061696 6 832 6 [(1,36509),(2,68923)] 12 1057600 (by decide +kernel) g416
theorem g418 : Good adj 4 (mems 1066788) := directRow adj mems 4 1066788 524289 260 524289 [(0,526814),(19,78081)] (by decide +kernel)
theorem g419 : Good adj 4 (mems 21280) := directRow adj mems 4 21280 16 800 16 [(4,263407)] (by decide +kernel)
theorem g420 : Good adj 4 (mems 1069856) := pivotRow adj mems 4 1069856 3 800 3 [(0,526814),(1,36509)] 20 21280 (by decide +kernel) g419
theorem g421 : Good adj 4 (mems 1058560) := directRow adj mems 4 1058560 2048 1792 2048 [(11,263407)] (by decide +kernel)
theorem g422 : Good adj 4 (mems 1074944) := pivotRow adj mems 4 1074944 9 1792 9 [(0,526814),(3,133751)] 14 1058560 (by decide +kernel) g421
theorem g423 : Good adj 4 (mems 29440) := directRow adj mems 4 29440 4 17152 4 [(2,68923)] (by decide +kernel)
theorem g424 : Good adj 4 (mems 1078016) := pivotRow adj mems 4 1078016 3 8960 3 [(0,526814),(1,36509)] 20 29440 (by decide +kernel) g423
theorem g425 : Good adj 4 (mems 1082908) := directRow adj mems 4 1082908 4098 520 4098 [(1,7145),(12,156162)] (by decide +kernel)
theorem g426 : Good adj 4 (mems 1085960) := directRow adj mems 4 1085960 2 520 0 [] (by decide +kernel)
theorem g427 : Good adj 4 (mems 1058320) := directRow adj mems 4 1058320 2048 1552 2048 [(11,263407)] (by decide +kernel)
theorem g428 : Good adj 4 (mems 1091088) := pivotRow adj mems 4 1091088 34 1552 34 [(1,7145),(5,526814)] 15 1058320 (by decide +kernel) g427
theorem g429 : Good adj 4 (mems 50692) := directRow adj mems 4 50692 64 1540 64 [(6,68923)] (by decide +kernel)
theorem g430 : Good adj 4 (mems 1099268) := pivotRow adj mems 4 1099268 3 1540 3 [(0,526814),(1,7145)] 20 50692 (by decide +kernel) g429
theorem g431 : Good adj 4 (mems 58880) := directRow adj mems 4 58880 8 34304 8 [(3,133751)] (by decide +kernel)
theorem g432 : Good adj 4 (mems 1107456) := pivotRow adj mems 4 1107456 3 9728 3 [(0,526814),(1,7145)] 20 58880 (by decide +kernel) g431
theorem g433 : Good adj 4 (mems 1115448) := directRow adj mems 4 1115448 131200 48 131200 [(7,133751),(17,45697)] (by decide +kernel)
theorem g434 : Good adj 4 (mems 1114408) := directRow adj mems 4 1114408 128 296 128 [(7,133751)] (by decide +kernel)
theorem g435 : Good adj 4 (mems 1118504) := pivotRow adj mems 4 1118504 6 296 6 [(1,36509),(2,10195)] 12 1114408 (by decide +kernel) g434
theorem g436 : Good adj 4 (mems 1058064) := directRow adj mems 4 1058064 2048 1296 2048 [(11,263407)] (by decide +kernel)
theorem g437 : Good adj 4 (mems 1123600) := pivotRow adj mems 4 1123600 132 1296 132 [(2,7145),(7,133751)] 16 1058064 (by decide +kernel) g436
theorem g438 : Good adj 4 (mems 1115424) := directRow adj mems 4 1115424 128 1312 128 [(7,133751)] (by decide +kernel)
theorem g439 : Good adj 4 (mems 1131808) := pivotRow adj mems 4 1131808 65 1312 65 [(0,526814),(6,36509)] 14 1115424 (by decide +kernel) g438
theorem g440 : Good adj 4 (mems 86304) := directRow adj mems 4 86304 4 16672 4 [(2,10195)] (by decide +kernel)
theorem g441 : Good adj 4 (mems 1134880) := pivotRow adj mems 4 1134880 3 65824 3 [(0,526814),(1,36509)] 20 86304 (by decide +kernel) g440
theorem g442 : Good adj 4 (mems 1139968) := directRow adj mems 4 1139968 5 1280 5 [(0,526814),(2,7145)] (by decide +kernel)
theorem g443 : Good adj 4 (mems 1115160) := directRow adj mems 4 1115160 128 1048 128 [(7,133751)] (by decide +kernel)
theorem g444 : Good adj 4 (mems 1147928) := pivotRow adj mems 4 1147928 66 1048 66 [(1,7145),(6,20390)] 15 1115160 (by decide +kernel) g443
theorem g445 : Good adj 4 (mems 1123344) := directRow adj mems 4 1123344 4 1049616 4 [(2,7145)] (by decide +kernel)
theorem g446 : Good adj 4 (mems 1156112) := pivotRow adj mems 4 1156112 34 66576 34 [(1,7145),(5,526814)] 15 1123344 (by decide +kernel) g445
theorem g447 : Good adj 4 (mems 1180276) := directRow adj mems 4 1180276 65664 48 65664 [(7,68923),(16,282784)] (by decide +kernel)
theorem g448 : Good adj 4 (mems 135776) := directRow adj mems 4 135776 1024 608 1024 [(10,526814)] (by decide +kernel)
theorem g449 : Good adj 4 (mems 1184352) := pivotRow adj mems 4 1184352 130 608 130 [(1,36509),(7,68923)] 20 135776 (by decide +kernel) g448
theorem g450 : Good adj 4 (mems 1057360) := directRow adj mems 4 1057360 2048 592 2048 [(11,263407)] (by decide +kernel)
theorem g451 : Good adj 4 (mems 1188432) := pivotRow adj mems 4 1188432 136 592 136 [(3,20390),(7,68923)] 17 1057360 (by decide +kernel) g450
theorem g452 : Good adj 4 (mems 1188416) := directRow adj mems 4 1188416 8 1049152 8 [(3,20390)] (by decide +kernel)
theorem g453 : Good adj 4 (mems 1192512) := pivotRow adj mems 4 1192512 6 131648 6 [(1,36509),(2,68923)] 12 1188416 (by decide +kernel) g452
theorem g454 : Good adj 4 (mems 1180196) := directRow adj mems 4 1180196 128 548 128 [(7,68923)] (by decide +kernel)
theorem g455 : Good adj 4 (mems 1196580) := pivotRow adj mems 4 1196580 9 548 9 [(0,526814),(3,10195)] 14 1180196 (by decide +kernel) g454
theorem g456 : Good adj 4 (mems 152096) := directRow adj mems 4 152096 8 4640 8 [(3,10195)] (by decide +kernel)
theorem g457 : Good adj 4 (mems 1200672) := pivotRow adj mems 4 1200672 3 131616 3 [(0,526814),(1,36509)] 20 152096 (by decide +kernel) g456
theorem g458 : Good adj 4 (mems 164372) := directRow adj mems 4 164372 256 532 256 [(8,263407)] (by decide +kernel)
theorem g459 : Good adj 4 (mems 1212948) := pivotRow adj mems 4 1212948 130 532 130 [(1,7145),(7,68923)] 20 164372 (by decide +kernel) g458
theorem g460 : Good adj 4 (mems 1221136) := directRow adj mems 4 1221136 10 528 10 [(1,7145),(3,20390)] (by decide +kernel)
theorem g461 : Good adj 4 (mems 180740) := directRow adj mems 4 180740 8 33284 8 [(3,10195)] (by decide +kernel)
theorem g462 : Good adj 4 (mems 1229316) := pivotRow adj mems 4 1229316 3 131588 3 [(0,526814),(1,7145)] 20 180740 (by decide +kernel) g461
theorem g463 : Good adj 4 (mems 193024) := directRow adj mems 4 193024 10 512 2 [(1,1050492)] (by decide +kernel)
theorem g464 : Good adj 4 (mems 1241600) := pivotRow adj mems 4 1241600 131 8704 129 [(0,526814),(7,68923)] 20 193024 (by decide +kernel) g463
theorem g465 : Good adj 4 (mems 1245232) := directRow adj mems 4 1245232 128 48 0 [] (by decide +kernel)
theorem g466 : Good adj 4 (mems 1311852) := directRow adj mems 4 1311852 10240 1088 10240 [(11,10195),(13,55936)] (by decide +kernel)
theorem g467 : Good adj 4 (mems 1310824) := directRow adj mems 4 1310824 2048 104 2048 [(11,10195)] (by decide +kernel)
theorem g468 : Good adj 4 (mems 1314920) := pivotRow adj mems 4 1314920 18 104 18 [(1,36509),(4,20390)] 12 1310824 (by decide +kernel) g467
theorem g469 : Good adj 4 (mems 1320000) := directRow adj mems 4 1320000 2048 1088 0 [] (by decide +kernel)
theorem g470 : Good adj 4 (mems 1311780) := directRow adj mems 4 1311780 2048 1060 2048 [(11,10195)] (by decide +kernel)
theorem g471 : Good adj 4 (mems 1328164) := pivotRow adj mems 4 1328164 17 1060 17 [(0,526814),(4,7145)] 14 1311780 (by decide +kernel) g470
theorem g472 : Good adj 4 (mems 1311756) := directRow adj mems 4 1311756 2048 1036 2048 [(11,10195)] (by decide +kernel)
theorem g473 : Good adj 4 (mems 1344524) := pivotRow adj mems 4 1344524 258 1036 258 [(1,7145),(8,133751)] 15 1311756 (by decide +kernel) g472
theorem g474 : Good adj 4 (mems 312324) := directRow adj mems 4 312324 16 33796 16 [(4,7145)] (by decide +kernel)
theorem g475 : Good adj 4 (mems 1360900) := pivotRow adj mems 4 1360900 3 263172 3 [(0,526814),(1,7145)] 20 312324 (by decide +kernel) g474
theorem g476 : Good adj 4 (mems 1311784) := directRow adj mems 4 1311784 2048 1064 2048 [(11,10195)] (by decide +kernel)
theorem g477 : Good adj 4 (mems 1377320) := pivotRow adj mems 4 1377320 640 1064 640 [(7,133751),(9,526814)] 16 1311784 (by decide +kernel) g476
theorem g478 : Good adj 4 (mems 1376296) := directRow adj mems 4 1376296 128 262184 128 [(7,133751)] (by decide +kernel)
theorem g479 : Good adj 4 (mems 1380392) := pivotRow adj mems 4 1380392 6 262184 6 [(1,36509),(2,10195)] 12 1376296 (by decide +kernel) g478
theorem g480 : Good adj 4 (mems 1377312) := directRow adj mems 4 1377312 128 263200 128 [(7,133751)] (by decide +kernel)
theorem g481 : Good adj 4 (mems 1393696) := pivotRow adj mems 4 1393696 17 66592 17 [(0,526814),(4,7145)] 14 1377312 (by decide +kernel) g480
theorem g482 : Good adj 4 (mems 1377288) := directRow adj mems 4 1377288 128 263176 128 [(7,133751)] (by decide +kernel)
theorem g483 : Good adj 4 (mems 1410056) := pivotRow adj mems 4 1410056 66 263176 66 [(1,7145),(6,20390)] 15 1377288 (by decide +kernel) g482
theorem g484 : Good adj 4 (mems 369664) := directRow adj mems 4 369664 4 295936 4 [(2,7145)] (by decide +kernel)
theorem g485 : Good adj 4 (mems 1418240) := pivotRow adj mems 4 1418240 2050 66560 2 [(1,7145)] 20 369664 (by decide +kernel) g484
theorem g486 : Good adj 4 (mems 1434624) := pivotRow adj mems 4 1434624 73 263168 9 [(0,526814),(3,133751)] 14 1418240 (by decide +kernel) g485
theorem g487 : Good adj 4 (mems 1310820) := directRow adj mems 4 1310820 2048 100 2048 [(11,10195)] (by decide +kernel)
theorem g488 : Good adj 4 (mems 1441892) := pivotRow adj mems 4 1441892 384 100 384 [(7,68923),(8,36509)] 17 1310820 (by decide +kernel) g487
theorem g489 : Good adj 4 (mems 1441888) := directRow adj mems 4 1441888 128 262240 128 [(7,68923)] (by decide +kernel)
theorem g490 : Good adj 4 (mems 1445984) := pivotRow adj mems 4 1445984 18 131168 18 [(1,36509),(4,20390)] 12 1441888 (by decide +kernel) g489
theorem g491 : Good adj 4 (mems 1441828) := directRow adj mems 4 1441828 128 262180 128 [(7,68923)] (by decide +kernel)
theorem g492 : Good adj 4 (mems 1458212) := pivotRow adj mems 4 1458212 9 262180 9 [(0,526814),(3,10195)] 14 1441828 (by decide +kernel) g491
theorem g493 : Good adj 4 (mems 462880) := directRow adj mems 4 462880 4 393248 4 [(2,10195)] (by decide +kernel)
theorem g494 : Good adj 4 (mems 1511456) := pivotRow adj mems 4 1511456 130 262176 2 [(1,36509)] 20 462880 (by decide +kernel) g493
theorem g495 : Good adj 4 (mems 1527840) := pivotRow adj mems 4 1527840 25 65568 9 [(0,526814),(3,10195)] 14 1511456 (by decide +kernel) g494
theorem g496 : Good adj 4 (mems 1573212) := directRow adj mems 4 1573212 16385 260 16385 [(0,20390),(14,45697)] (by decide +kernel)
theorem g497 : Good adj 4 (mems 528712) := directRow adj mems 4 528712 1024 328 1024 [(10,133751)] (by decide +kernel)
theorem g498 : Good adj 4 (mems 1577288) := pivotRow adj mems 4 1577288 3 328 3 [(0,20390),(1,36509)] 20 528712 (by decide +kernel) g497
theorem g499 : Good adj 4 (mems 1057104) := directRow adj mems 4 1057104 2048 336 2048 [(11,263407)] (by decide +kernel)
theorem g500 : Good adj 4 (mems 1581392) := pivotRow adj mems 4 1581392 33 336 33 [(0,20390),(5,36509)] 19 1057104 (by decide +kernel) g499
theorem g501 : Good adj 4 (mems 536896) := directRow adj mems 4 536896 4 524608 4 [(2,68923)] (by decide +kernel)
theorem g502 : Good adj 4 (mems 1585472) := pivotRow adj mems 4 1585472 3 8512 3 [(0,20390),(1,36509)] 20 536896 (by decide +kernel) g501
theorem g503 : Good adj 4 (mems 1589508) := directRow adj mems 4 1589508 1 260 0 [] (by decide +kernel)
theorem g504 : Good adj 4 (mems 557084) := directRow adj mems 4 557084 32 28 32 [(5,10195)] (by decide +kernel)
theorem g505 : Good adj 4 (mems 1605660) := pivotRow adj mems 4 1605660 3 28 3 [(0,20390),(1,7145)] 20 557084 (by decide +kernel) g504
theorem g506 : Good adj 4 (mems 590104) := directRow adj mems 4 590104 512 280 512 [(9,263407)] (by decide +kernel)
theorem g507 : Good adj 4 (mems 1638680) := pivotRow adj mems 4 1638680 129 280 129 [(0,20390),(7,133751)] 20 590104 (by decide +kernel) g506
theorem g508 : Good adj 4 (mems 594184) := directRow adj mems 4 594184 4 524552 4 [(2,10195)] (by decide +kernel)
theorem g509 : Good adj 4 (mems 1642760) := pivotRow adj mems 4 1642760 3 65800 3 [(0,20390),(1,36509)] 20 594184 (by decide +kernel) g508
theorem g510 : Good adj 4 (mems 1646864) := directRow adj mems 4 1646864 5 272 5 [(0,20390),(2,7145)] (by decide +kernel)
theorem g511 : Good adj 4 (mems 618752) := directRow adj mems 4 618752 5 256 1 [(0,1050492)] (by decide +kernel)
theorem g512 : Good adj 4 (mems 1667328) := pivotRow adj mems 4 1667328 131 8448 130 [(1,36509),(7,133751)] 20 618752 (by decide +kernel) g511
theorem g513 : Good adj 4 (mems 622616) := directRow adj mems 4 622616 32 65560 32 [(5,10195)] (by decide +kernel)
theorem g514 : Good adj 4 (mems 1671192) := pivotRow adj mems 4 1671192 3 65560 3 [(0,20390),(1,7145)] 20 622616 (by decide +kernel) g513
theorem g515 : Good adj 4 (mems 655444) := directRow adj mems 4 655444 1024 84 1024 [(10,7145)] (by decide +kernel)
theorem g516 : Good adj 4 (mems 1704020) := pivotRow adj mems 4 1704020 129 84 129 [(0,20390),(7,68923)] 20 655444 (by decide +kernel) g515
theorem g517 : Good adj 4 (mems 1187920) := directRow adj mems 4 1187920 8 1048656 8 [(3,20390)] (by decide +kernel)
theorem g518 : Good adj 4 (mems 1712208) := pivotRow adj mems 4 1712208 33 131152 33 [(0,20390),(5,36509)] 19 1187920 (by decide +kernel) g517
theorem g519 : Good adj 4 (mems 688148) := directRow adj mems 4 688148 32 131092 32 [(5,10195)] (by decide +kernel)
theorem g520 : Good adj 4 (mems 1736724) := pivotRow adj mems 4 1736724 3 131092 3 [(0,20390),(1,7145)] 20 688148 (by decide +kernel) g519
theorem g521 : Good adj 4 (mems 237584) := directRow adj mems 4 237584 4 163856 4 [(2,7145)] (by decide +kernel)
theorem g522 : Good adj 4 (mems 1286160) := pivotRow adj mems 4 1286160 130 8208 2 [(1,7145)] 20 237584 (by decide +kernel) g521
theorem g523 : Good adj 4 (mems 1810448) := pivotRow adj mems 4 1810448 545 131088 513 [(0,20390),(9,263407)] 19 1286160 (by decide +kernel) g522
theorem g524 : Good adj 4 (mems 1310796) := directRow adj mems 4 1310796 2048 76 2048 [(11,10195)] (by decide +kernel)
theorem g525 : Good adj 4 (mems 1835084) := pivotRow adj mems 4 1835084 513 76 513 [(0,20390),(9,68923)] 19 1310796 (by decide +kernel) g524
theorem g526 : Good adj 4 (mems 790600) := directRow adj mems 4 790600 16 524360 16 [(4,20390)] (by decide +kernel)
theorem g527 : Good adj 4 (mems 1839176) := pivotRow adj mems 4 1839176 3 262216 3 [(0,20390),(1,36509)] 20 790600 (by decide +kernel) g526
theorem g528 : Good adj 4 (mems 819212) := directRow adj mems 4 819212 32 262156 32 [(5,10195)] (by decide +kernel)
theorem g529 : Good adj 4 (mems 1867788) := pivotRow adj mems 4 1867788 3 262156 3 [(0,20390),(1,7145)] 20 819212 (by decide +kernel) g528
theorem g530 : Good adj 4 (mems 888840) := directRow adj mems 4 888840 514 8 2 [(1,1050492)] (by decide +kernel)
theorem g531 : Good adj 4 (mems 1937416) := pivotRow adj mems 4 1937416 131 262152 129 [(0,20390),(7,133751)] 20 888840 (by decide +kernel) g530
theorem g532 : Good adj 4 (mems 917572) := directRow adj mems 4 917572 256 524356 256 [(8,36509)] (by decide +kernel)
theorem g533 : Good adj 4 (mems 1966148) := pivotRow adj mems 4 1966148 129 262212 129 [(0,20390),(7,68923)] 20 917572 (by decide +kernel) g532
theorem g534 : Good adj 4 (mems 405568) := directRow adj mems 4 405568 4 393280 4 [(2,68923)] (by decide +kernel)
theorem g535 : Good adj 4 (mems 1454144) := pivotRow adj mems 4 1454144 2050 131136 2 [(1,36509)] 20 405568 (by decide +kernel) g534
theorem g536 : Good adj 4 (mems 1978432) := pivotRow adj mems 4 1978432 1057 262208 33 [(0,20390),(5,36509)] 19 1454144 (by decide +kernel) g535
theorem g537 : Good adj 4 (mems 966660) := directRow adj mems 4 966660 257 4 1 [(0,1050492)] (by decide +kernel)
theorem g538 : Good adj 4 (mems 2015236) := pivotRow adj mems 4 2015236 131 262148 130 [(1,7145),(7,68923)] 20 966660 (by decide +kernel) g537
theorem g539 : Good adj 4 (mems 1974272) := directRow adj mems 4 1974272 2048 655360 0 [] (by decide +kernel)
theorem g540 : Good adj 4 (mems 2039808) := pivotRow adj mems 4 2039808 640 8192 0 [] 16 1974272 (by decide +kernel) g539
theorem g541 : Good adj 4 (mems 2072576) := pivotRow adj mems 4 2072576 290 65536 2 [(1,7145)] 15 2039808 (by decide +kernel) g540
theorem g542 : Good adj 4 (mems 2088960) := pivotRow adj mems 4 2088960 89 0 16 [(4,7145)] 14 2072576 (by decide +kernel) g541
theorem g543 : Good adj 4 (mems 757760) := directRow adj mems 4 757760 1024 98304 0 [] (by decide +kernel)
theorem g544 : Good adj 4 (mems 1019904) := pivotRow adj mems 4 1019904 768 4096 0 [] 18 757760 (by decide +kernel) g543
theorem g545 : Good adj 4 (mems 1036288) := pivotRow adj mems 4 1036288 81 131072 1 [(0,1050492)] 14 1019904 (by decide +kernel) g544
theorem g546 : Good adj 4 (mems 2084864) := pivotRow adj mems 4 2084864 2179 0 2048 [(11,10195)] 20 1036288 (by decide +kernel) g545
theorem g547 : Good adj 4 (mems 2076672) := pivotRow adj mems 4 2076672 1046 0 16 [(4,20390)] 12 2072576 (by decide +kernel) g541
theorem g548 : Good adj 4 (mems 1978368) := directRow adj mems 4 1978368 3072 0 0 [] (by decide +kernel)
theorem g549 : Good adj 4 (mems 2043904) := pivotRow adj mems 4 2043904 644 0 0 [] 16 1978368 (by decide +kernel) g548
theorem g550 : Good adj 4 (mems 2060288) := pivotRow adj mems 4 2060288 89 0 64 [(6,36509)] 14 2043904 (by decide +kernel) g549
theorem g551 : Good adj 4 (mems 929792) := directRow adj mems 4 929792 1024 270336 0 [] (by decide +kernel)
theorem g552 : Good adj 4 (mems 962560) := pivotRow adj mems 4 962560 288 4096 0 [] 15 929792 (by decide +kernel) g551
theorem g553 : Good adj 4 (mems 978944) := pivotRow adj mems 4 978944 25 32768 1 [(0,1050492)] 14 962560 (by decide +kernel) g552
theorem g554 : Good adj 4 (mems 2027520) := pivotRow adj mems 4 2027520 2179 0 128 [(7,68923)] 20 978944 (by decide +kernel) g553
theorem g555 : Good adj 4 (mems 876544) := directRow adj mems 4 876544 512 24576 0 [] (by decide +kernel)
theorem g556 : Good adj 4 (mems 909312) := pivotRow adj mems 4 909312 96 262144 0 [] 15 876544 (by decide +kernel) g555
theorem g557 : Good adj 4 (mems 913408) := pivotRow adj mems 4 913408 22 524288 2 [(1,1050492)] 12 909312 (by decide +kernel) g556
theorem g558 : Good adj 4 (mems 1961984) := pivotRow adj mems 4 1961984 2179 0 128 [(7,133751)] 20 913408 (by decide +kernel) g557
theorem g559 : Good adj 4 (mems 774144) := directRow adj mems 4 774144 1088 0 0 [] (by decide +kernel)
theorem g560 : Good adj 4 (mems 782336) := pivotRow adj mems 4 782336 44 0 0 [] 13 774144 (by decide +kernel) g559
theorem g561 : Good adj 4 (mems 1830912) := pivotRow adj mems 4 1830912 2179 0 2048 [(11,263407)] 20 782336 (by decide +kernel) g560
theorem g562 : Good adj 4 (mems 1417216) := directRow adj mems 4 1417216 2048 98304 0 [] (by decide +kernel)
theorem g563 : Good adj 4 (mems 1548288) := pivotRow adj mems 4 1548288 384 8192 0 [] 17 1417216 (by decide +kernel) g562
theorem g564 : Good adj 4 (mems 1564672) := pivotRow adj mems 4 1564672 73 262144 1 [(0,526814)] 14 1548288 (by decide +kernel) g563
theorem g565 : Good adj 4 (mems 1568768) := pivotRow adj mems 4 1568768 1046 0 1024 [(10,526814)] 12 1564672 (by decide +kernel) g564
theorem g566 : Good adj 4 (mems 1044480) := pivotRow adj mems 4 1044480 2092 0 2048 [(11,1050492)] 13 1036288 (by decide +kernel) g545
theorem s567 : Safe 4 (mems 2093056) := by
  apply fromExact
  · intro D live correct eq b
    have datum : Data adj (mems 2093056) (mems 437) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
    have c := charge graph live correct (show ineligSet 21 D ⊆ mems 2093056 from (by rw [eq])) datum
    have stable : ∀ a∈mems 4095,∀ b∈mems 4095,¬adj a b := by decide +kernel
    have p := maskZero graph live correct (by omega) (mems 4095) (mems 437) (mems 2093056) stable (by decide +kernel) (by rw [eq])
    have num : 37+(mems 0).card+2*(mems 437).card+0 ≤ 41+(mems 0).card+(masks adj (mems 437) (mems 2093056)).card := by decide +kernel
    omega
  · intro v
    fin_cases v
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro h; exact False.elim ((by decide +kernel : ¬ _) h)
    · intro _; have eq : (mems 2093056).erase 12=mems 2088960 := by decide +kernel
      change Safe 4 ((mems 2093056).erase (12 : V))
      rw [eq]; exact (fromGood g542)
    · intro _; have eq : (mems 2093056).erase 13=mems 2084864 := by decide +kernel
      change Safe 4 ((mems 2093056).erase (13 : V))
      rw [eq]; exact (fromGood g546)
    · intro _; have eq : (mems 2093056).erase 14=mems 2076672 := by decide +kernel
      change Safe 4 ((mems 2093056).erase (14 : V))
      rw [eq]; exact (fromGood g547)
    · intro _; have eq : (mems 2093056).erase 15=mems 2060288 := by decide +kernel
      change Safe 4 ((mems 2093056).erase (15 : V))
      rw [eq]; exact (fromGood g550)
    · intro _; have eq : (mems 2093056).erase 16=mems 2027520 := by decide +kernel
      change Safe 4 ((mems 2093056).erase (16 : V))
      rw [eq]; exact (fromGood g554)
    · intro _; have eq : (mems 2093056).erase 17=mems 1961984 := by decide +kernel
      change Safe 4 ((mems 2093056).erase (17 : V))
      rw [eq]; exact (fromGood g558)
    · intro _; have eq : (mems 2093056).erase 18=mems 1830912 := by decide +kernel
      change Safe 4 ((mems 2093056).erase (18 : V))
      rw [eq]; exact (fromGood g561)
    · intro _; have eq : (mems 2093056).erase 19=mems 1568768 := by decide +kernel
      change Safe 4 ((mems 2093056).erase (19 : V))
      rw [eq]; exact (fromGood g565)
    · intro _; have eq : (mems 2093056).erase 20=mems 1044480 := by decide +kernel
      change Safe 4 ((mems 2093056).erase (20 : V))
      rw [eq]; exact (fromGood g566)
theorem rootsSafe (i : Fin 197) : Safe 4 (zone i) := by
  fin_cases i
  · exact s185
  · exact (fromGood g188)
  · exact (fromGood g191)
  · exact (fromGood g192)
  · exact (fromGood g196)
  · exact (fromGood g197)
  · exact (fromGood g198)
  · exact (fromGood g200)
  · exact (fromGood g203)
  · exact (fromGood g204)
  · exact (fromGood g205)
  · exact (fromGood g207)
  · exact (fromGood g208)
  · exact (fromGood g210)
  · exact (fromGood g212)
  · exact (fromGood g214)
  · exact (fromGood g218)
  · exact (fromGood g219)
  · exact (fromGood g220)
  · exact (fromGood g221)
  · exact (fromGood g222)
  · exact (fromGood g224)
  · exact (fromGood g226)
  · exact (fromGood g227)
  · exact (fromGood g229)
  · exact (fromGood g231)
  · exact (fromGood g232)
  · exact (fromGood g235)
  · exact (fromGood g236)
  · exact (fromGood g237)
  · exact (fromGood g239)
  · exact (fromGood g240)
  · exact (fromGood g242)
  · exact (fromGood g243)
  · exact (fromGood g244)
  · exact (fromGood g246)
  · exact (fromGood g248)
  · exact (fromGood g250)
  · exact (fromGood g252)
  · exact (fromGood g253)
  · exact (fromGood g254)
  · exact (fromGood g256)
  · exact (fromGood g258)
  · exact (fromGood g260)
  · exact (fromGood g262)
  · exact (fromGood g264)
  · exact (fromGood g266)
  · exact (fromGood g268)
  · exact (fromGood g271)
  · exact (fromGood g272)
  · exact (fromGood g273)
  · exact (fromGood g275)
  · exact (fromGood g276)
  · exact (fromGood g277)
  · exact (fromGood g279)
  · exact (fromGood g280)
  · exact (fromGood g282)
  · exact (fromGood g284)
  · exact (fromGood g286)
  · exact (fromGood g288)
  · exact (fromGood g290)
  · exact (fromGood g291)
  · exact (fromGood g293)
  · exact (fromGood g295)
  · exact (fromGood g297)
  · exact (fromGood g299)
  · exact (fromGood g301)
  · exact (fromGood g303)
  · exact (fromGood g305)
  · exact (fromGood g306)
  · exact (fromGood g308)
  · exact (fromGood g310)
  · exact (fromGood g312)
  · exact (fromGood g314)
  · exact (fromGood g315)
  · exact (fromGood g317)
  · exact (fromGood g319)
  · exact (fromGood g321)
  · exact (fromGood g323)
  · exact (fromGood g325)
  · exact (fromGood g328)
  · exact (fromGood g329)
  · exact (fromGood g330)
  · exact (fromGood g332)
  · exact (fromGood g333)
  · exact (fromGood g335)
  · exact (fromGood g337)
  · exact (fromGood g338)
  · exact (fromGood g339)
  · exact (fromGood g341)
  · exact (fromGood g342)
  · exact (fromGood g344)
  · exact (fromGood g346)
  · exact (fromGood g347)
  · exact (fromGood g349)
  · exact (fromGood g351)
  · exact (fromGood g353)
  · exact (fromGood g354)
  · exact (fromGood g355)
  · exact (fromGood g357)
  · exact (fromGood g359)
  · exact (fromGood g360)
  · exact (fromGood g361)
  · exact (fromGood g363)
  · exact (fromGood g365)
  · exact (fromGood g367)
  · exact (fromGood g369)
  · exact (fromGood g371)
  · exact (fromGood g373)
  · exact (fromGood g375)
  · exact (fromGood g377)
  · exact (fromGood g380)
  · exact (fromGood g381)
  · exact (fromGood g383)
  · exact (fromGood g385)
  · exact (fromGood g387)
  · exact (fromGood g389)
  · exact (fromGood g391)
  · exact (fromGood g393)
  · exact (fromGood g395)
  · exact (fromGood g397)
  · exact (fromGood g400)
  · exact (fromGood g401)
  · exact (fromGood g403)
  · exact (fromGood g405)
  · exact (fromGood g407)
  · exact (fromGood g410)
  · exact (fromGood g413)
  · exact (fromGood g414)
  · exact (fromGood g415)
  · exact (fromGood g417)
  · exact (fromGood g418)
  · exact (fromGood g420)
  · exact (fromGood g422)
  · exact (fromGood g424)
  · exact (fromGood g425)
  · exact (fromGood g426)
  · exact (fromGood g428)
  · exact (fromGood g430)
  · exact (fromGood g432)
  · exact (fromGood g433)
  · exact (fromGood g435)
  · exact (fromGood g437)
  · exact (fromGood g439)
  · exact (fromGood g441)
  · exact (fromGood g442)
  · exact (fromGood g444)
  · exact (fromGood g446)
  · exact (fromGood g447)
  · exact (fromGood g449)
  · exact (fromGood g451)
  · exact (fromGood g453)
  · exact (fromGood g455)
  · exact (fromGood g457)
  · exact (fromGood g459)
  · exact (fromGood g460)
  · exact (fromGood g462)
  · exact (fromGood g464)
  · exact (fromGood g465)
  · exact (fromGood g466)
  · exact (fromGood g468)
  · exact (fromGood g469)
  · exact (fromGood g471)
  · exact (fromGood g473)
  · exact (fromGood g475)
  · exact (fromGood g477)
  · exact (fromGood g479)
  · exact (fromGood g481)
  · exact (fromGood g483)
  · exact (fromGood g486)
  · exact (fromGood g488)
  · exact (fromGood g490)
  · exact (fromGood g492)
  · exact (fromGood g495)
  · exact (fromGood g496)
  · exact (fromGood g498)
  · exact (fromGood g500)
  · exact (fromGood g502)
  · exact (fromGood g503)
  · exact (fromGood g505)
  · exact (fromGood g507)
  · exact (fromGood g509)
  · exact (fromGood g510)
  · exact (fromGood g512)
  · exact (fromGood g514)
  · exact (fromGood g516)
  · exact (fromGood g518)
  · exact (fromGood g520)
  · exact (fromGood g523)
  · exact (fromGood g525)
  · exact (fromGood g527)
  · exact (fromGood g529)
  · exact (fromGood g531)
  · exact (fromGood g533)
  · exact (fromGood g536)
  · exact (fromGood g538)
  · exact s567
end Level4
theorem residual35 {D : Dag} (live : StrictLive 21 D) (sem : sem_Comp 21 adj D) :
    35+Bzero 21 D ≤ D.length := by
  obtain ⟨i,sub⟩ := covered live sem
  -- The cap-six table contains only positive Good certificates.
  have good (j : Fin 197) : Good adj 6 (zone j) := by
    fin_cases j
    · exact Level6.g3
    · exact Level6.g4
    · exact Level6.g5
    · exact Level6.g6
    · exact Level6.g7
    · exact Level6.g8
    · exact Level6.g9
    · exact Level6.g10
    · exact Level6.g11
    · exact Level6.g12
    · exact Level6.g13
    · exact Level6.g14
    · exact Level6.g15
    · exact Level6.g16
    · exact Level6.g17
    · exact Level6.g18
    · exact Level6.g19
    · exact Level6.g20
    · exact Level6.g21
    · exact Level6.g22
    · exact Level6.g23
    · exact Level6.g24
    · exact Level6.g25
    · exact Level6.g26
    · exact Level6.g27
    · exact Level6.g28
    · exact Level6.g29
    · exact Level6.g30
    · exact Level6.g31
    · exact Level6.g32
    · exact Level6.g33
    · exact Level6.g34
    · exact Level6.g35
    · exact Level6.g36
    · exact Level6.g37
    · exact Level6.g38
    · exact Level6.g39
    · exact Level6.g40
    · exact Level6.g41
    · exact Level6.g42
    · exact Level6.g43
    · exact Level6.g44
    · exact Level6.g45
    · exact Level6.g46
    · exact Level6.g47
    · exact Level6.g48
    · exact Level6.g49
    · exact Level6.g50
    · exact Level6.g51
    · exact Level6.g52
    · exact Level6.g53
    · exact Level6.g54
    · exact Level6.g55
    · exact Level6.g56
    · exact Level6.g57
    · exact Level6.g58
    · exact Level6.g59
    · exact Level6.g60
    · exact Level6.g61
    · exact Level6.g62
    · exact Level6.g63
    · exact Level6.g64
    · exact Level6.g65
    · exact Level6.g66
    · exact Level6.g67
    · exact Level6.g68
    · exact Level6.g69
    · exact Level6.g70
    · exact Level6.g71
    · exact Level6.g72
    · exact Level6.g73
    · exact Level6.g74
    · exact Level6.g75
    · exact Level6.g76
    · exact Level6.g77
    · exact Level6.g78
    · exact Level6.g79
    · exact Level6.g80
    · exact Level6.g81
    · exact Level6.g82
    · exact Level6.g83
    · exact Level6.g84
    · exact Level6.g85
    · exact Level6.g86
    · exact Level6.g87
    · exact Level6.g88
    · exact Level6.g89
    · exact Level6.g90
    · exact Level6.g91
    · exact Level6.g92
    · exact Level6.g93
    · exact Level6.g94
    · exact Level6.g95
    · exact Level6.g96
    · exact Level6.g97
    · exact Level6.g98
    · exact Level6.g99
    · exact Level6.g100
    · exact Level6.g101
    · exact Level6.g102
    · exact Level6.g103
    · exact Level6.g104
    · exact Level6.g105
    · exact Level6.g106
    · exact Level6.g107
    · exact Level6.g108
    · exact Level6.g109
    · exact Level6.g110
    · exact Level6.g111
    · exact Level6.g112
    · exact Level6.g113
    · exact Level6.g114
    · exact Level6.g115
    · exact Level6.g116
    · exact Level6.g117
    · exact Level6.g118
    · exact Level6.g119
    · exact Level6.g120
    · exact Level6.g121
    · exact Level6.g122
    · exact Level6.g123
    · exact Level6.g124
    · exact Level6.g125
    · exact Level6.g126
    · exact Level6.g127
    · exact Level6.g128
    · exact Level6.g129
    · exact Level6.g130
    · exact Level6.g131
    · exact Level6.g132
    · exact Level6.g133
    · exact Level6.g134
    · exact Level6.g135
    · exact Level6.g136
    · exact Level6.g137
    · exact Level6.g138
    · exact Level6.g139
    · exact Level6.g140
    · exact Level6.g141
    · exact Level6.g142
    · exact Level6.g143
    · exact Level6.g144
    · exact Level6.g145
    · exact Level6.g146
    · exact Level6.g147
    · exact Level6.g148
    · exact Level6.g149
    · exact Level6.g150
    · exact Level6.g151
    · exact Level6.g152
    · exact Level6.g153
    · exact Level6.g154
    · exact Level6.g155
    · exact Level6.g156
    · exact Level6.g157
    · exact Level6.g158
    · exact Level6.g159
    · exact Level6.g160
    · exact Level6.g161
    · exact Level6.g162
    · exact Level6.g163
    · exact Level6.g164
    · exact Level6.g165
    · exact Level6.g166
    · exact Level6.g167
    · exact Level6.g168
    · exact Level6.g169
    · exact Level6.g170
    · exact Level6.g171
    · exact Level6.g172
    · exact Level6.g173
    · exact Level6.g174
    · exact Level6.g175
    · exact Level6.g176
    · exact Level6.g177
    · exact Level6.g178
    · exact Level6.g179
    · exact Level6.g180
    · exact Level6.g181
    · exact Level6.g182
    · exact Level6.g183
    · exact Level6.g184
    · exact Level6.g185
    · exact Level6.g186
    · exact Level6.g187
    · exact Level6.g188
    · exact Level6.g189
    · exact Level6.g190
    · exact Level6.g191
    · exact Level6.g192
    · exact Level6.g193
    · exact Level6.g194
    · exact Level6.g195
    · exact Level6.g196
    · exact Level6.g197
    · exact Level6.g198
    · exact Level6.g201
  have h := panelBound graph live sem sub (good i)
  omega
theorem residual37 {D : Dag} (live : StrictLive 21 D) (sem : sem_Comp 21 adj D) :
    37 ≤ D.length := by
  by_contra! small
  have base := residual35 live sem
  obtain ⟨i,sub⟩ := covered live sem
  have one : Bzero 21 D ≤ 1 := by omega
  rcases Level5.rootsSafe i D live sem sub one with five|done
  · have zero : Bzero 21 D ≤ 0 := by omega
    rcases Level4.rootsSafe i D live sem sub zero with four|done <;> omega
  · omega
end Minor21
end PEqualNP.Outside.L_meta_9792.GeneralPanel

namespace PEqualNP.Outside.L_meta_9792.Rebate
open PEqualNP.Outside.L_meta_971_aux
abbrev FunB (n : Nat) := (Fin n → Bool) → Bool
def Avail {n : Nat} (D : Dag) (f : FunB n) : Prop :=
  ∃ r : Ref, na_ok (n+D.length) r ∧ ∀ x, refVal (wl D (List.ofFn x)) r = f x

theorem raw {n : Nat} (D : Dag) (i : Fin n) : Avail D (fun x => x i) := by
  refine ⟨.inr i.val,?_,fun x => val_input D x _ i.isLt⟩
  change i.val < n+D.length
  omega
theorem literal {n : Nat} (D : Dag) (b : Bool) : Avail (n:=n) D (fun _ => b) :=
  ⟨.inl b,trivial,fun _=>rfl⟩

theorem carry {n : Nat} {D : Dag} {f : FunB n} (g : Bool × Nat × Nat) (h : Avail D f) :
    Avail (D++[g]) f := by
  obtain ⟨r,ok,ev⟩ := h
  refine ⟨r,na_ok_mono (by simp) r ok,?_⟩
  intro x
  change refVal (wl (D++[g]) (List.ofFn x)) r = _
  rw [wl_append]
  change refVal (wstep (wl D (List.ofFn x)) g) r = _
  have hlen : (wl D (List.ofFn x)).length = n+D.length := by simp only [wl_length,List.length_ofFn]
  rw [na_refVal_wstep _ _ _ (hlen.symm ▸ ok),ev]

theorem binary {n : Nat} {D : Dag} (hs : Strict n D) (t : Bool) {a b : FunB n}
    (ha : Avail D a) (hb : Avail D b) :
    ∃ D' : Dag, Strict n D' ∧ D'.length ≤ D.length+1 ∧
      (∀ f : FunB n, Avail D f → Avail D' f) ∧ Avail D' (fun x => gop t (a x) (b x)) := by
  obtain ⟨u,ou,eu⟩ := ha
  obtain ⟨v,ov,ev⟩ := hb
  cases h : na_comb t u v with
  | inl r =>
    refine ⟨D,hs,by omega,fun _ w=>w,r,na_comb_ok _ _ _ _ _ ou ov h,?_⟩
    intro x
    rw [na_comb_inl t _ u v r h,eu,ev]
  | inr ij =>
    obtain ⟨hu,hv,diff⟩ := na_comb_inr _ _ _ _ h
    subst u; subst v
    let g : Bool × Nat × Nat := (t,ij.1,ij.2)
    refine ⟨D++[g],na_strict_snoc hs _ _ _ ou ov diff,by simp,fun _ w => carry g w,
      .inr (n+D.length),?_,?_⟩
    · change n+D.length < n+(D++[g]).length
      simp
    · intro x
      change (wl (D++[g]) (List.ofFn x)).getD (n+D.length) false = _
      rw [wl_append]
      have hlen : (wl D (List.ofFn x)).length=n+D.length := by simp only [wl_length,List.length_ofFn]
      change (wstep (wl D (List.ofFn x)) g).getD (n+D.length) false = _
      rw [←hlen, wstep_getD_last]
      exact congrArg₂ (gop t) (eu x) (ev x)

def Cheap {n : Nat} (F : Nat → FunB n) (w : Nat) : Prop :=
  (∃ b : Bool, ∀ x,F w x=b) ∨ ∃ v < w, ∀ x,F w x=F v x

theorem vacant {n : Nat} {F : Nat → FunB n} {D : Dag} {w : Nat}
    (cost : Cheap F w) (past : ∀ v<w,Avail D (F v)) : Avail D (F w) := by
  rcases cost with ⟨b,eq⟩|⟨v,lt,eq⟩
  · rw [show F w = (fun _=>b) from funext eq]
    exact literal D b
  · rw [show F w = F v from funext eq]
    exact past v lt

theorem compile {n m : Nat} (F : Nat → FunB n) (D : Dag) (hs : Strict m D)
    (initial : ∀ w<m, Avail ([] : Dag) (F w)) (free : Finset Nat)
    (cheap : ∀ j∈free, Cheap F (m+j))
    (step : ∀ j<D.length,∀ x, F (m+j) x = gop (tag D j) (F (opA D j) x) (F (opB D j) x)) :
    ∀ k≤D.length, ∃ D' : Dag, Strict n D' ∧ D'.length + ((Finset.range k) ∩ free).card ≤ k ∧
      ∀ w<m+k, Avail D' (F w) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[],by intro j hj; simp at hj,by simp,by simpa using initial⟩
  | succ k ih =>
    intro len
    have small : k < D.length := by omega
    obtain ⟨P,ps,paid,past⟩ := ih (by omega)
    by_cases special : k∈free
    · have now := vacant (cheap k special) past
      refine ⟨P,ps,?_,?_⟩
      · have stepSet : Finset.range (k+1) ∩ free = insert k (Finset.range k ∩ free) := by
          ext i
          simp only [Finset.mem_inter,Finset.mem_range,Finset.mem_insert]
          constructor
          · rintro ⟨hi,mem⟩
            by_cases eq : i=k
            · exact Or.inl eq
            · exact Or.inr ⟨by omega,mem⟩
          · rintro (rfl|⟨hi,mem⟩)
            · exact ⟨by omega,special⟩
            · exact ⟨by omega,mem⟩
        rw [stepSet,Finset.card_insert_of_notMem (by simp)]
        omega
      · intro w ww
        by_cases h : w=m+k
        · subst w; exact now
        · exact past w (by omega)
    · obtain ⟨a,b,-⟩ := hs k small
      obtain ⟨Q,qs,fee,keep,on⟩ := binary ps (tag D k) (past _ a) (past _ b)
      refine ⟨Q,qs,?_,?_⟩
      · have stepSet : Finset.range (k+1) ∩ free = Finset.range k ∩ free := by
          ext i
          simp only [Finset.mem_inter,Finset.mem_range]
          constructor
          · rintro ⟨hi,mem⟩
            have ne : i≠k := fun eq => special (eq ▸ mem)
            exact ⟨by omega,mem⟩
          · rintro ⟨hi,mem⟩
            exact ⟨by omega,mem⟩
        rw [stepSet]
        omega
      · intro w ww
        by_cases h : w=m+k
        · subst w
          rw [show F (m+k) = _ from funext (step k small)]
          exact on
        · exact keep _ (past w (by omega))
variable {n : Nat} {G : Fin n → Fin n → Prop} {D : Dag}
theorem factorFull (hS : Strict n D) (i : Fin n) (w : ℕ) (hch : sem_Chain n D i.val w)
    (Bs N : Finset (Fin n)) (hN : N ⊆ Bs)
    (h0 : val D (sem_ins i (sem_ind (Bs \ N))) w = false)
    (h1 : ∀ a ∈ N, val D (sem_ins i (sem_ind {a})) w = true)
    (hz : ∀ a ∈ N, val D (sem_ind {a}) w = false) :
    ∃ j s, j < D.length ∧ tag D j = true ∧ n + j ≤ w ∧
      sem_Chain n D i.val (src D (j, !s)) ∧ val D (sem_ind (Bs \ N)) (src D (j,s)) = false ∧ supp n D (src D (j, s)) ∩ Bs = N := by
  have hJ : ∀ c, sem_Chain n D i.val c → (val D (sem_ins i (sem_ind (Bs \ N))) c = true ∨
      ∃ j s, j < D.length ∧ tag D j = true ∧ n + j ≤ c ∧ sem_Chain n D i.val (src D (j, !s)) ∧
        fanout D (src D (j, !s)) = 1 ∧ val D (sem_ind (Bs \ N)) (src D (j, s)) = false) := by
    intro c hc
    induction hc with
    | refl => left; rw [val_input D _ _ i.isLt]; exact sem_ins_self i _
    | tail hab hbc ih =>
      obtain ⟨j, s, hj, rfl, rfl⟩ := sem_step_iff.mp hbc.1
      have hlt := sem_src_lt hS hj s
      rcases ih with hy | ⟨j', s', hj', ht', hle, hc', hf', hv'⟩
      · cases ht : tag D j
        · left
          rw [sem_val_gate_src hS _ hj s, ht, gop_false, hy]
          rfl
        · by_cases hq : val D (sem_ins i (sem_ind (Bs \ N))) (src D (j, !s)) = true
          · left
            rw [sem_val_gate_src hS _ hj s, ht, gop_true, hy, hq]
            rfl
          · right
            refine ⟨j, !s, hj, ht, le_refl _, by rw [Bool.not_not]; exact hab,
              by rw [Bool.not_not]; exact hbc.2, ?_⟩
            by_contra hc2
            rw [Bool.not_eq_false] at hc2
            exact hq (val_mono hS _ _ (sem_ins_ge i _) _ hc2)
      · right
        exact ⟨j', s', hj', ht', by omega, hc', hf', hv'⟩
  rcases hJ w hch with hy | ⟨j, s, hj, ht, hle, hc, hf, hv⟩
  · rw [h0] at hy
    exact absurd hy Bool.false_ne_true
  · refine ⟨j, s, hj, ht, hle, hc, hv, ?_⟩
    have hchg : sem_Chain n D i.val (n + j) :=
      Relation.ReflTransGen.tail hc ⟨sem_step_src hj (!s), hf⟩
    ext a
    rw [Finset.mem_inter]
    constructor
    · rintro ⟨ha1, ha2⟩
      by_contra haN
      have := sem_val_of_supp hS ha1 (x := sem_ind (Bs \ N))
        (by simp [sem_ind, ha2, haN])
      rw [hv] at this
      exact Bool.false_ne_true this
    · intro haN
      refine ⟨?_, hN haN⟩
      have hgne : val D (sem_ind {a}) (n + j) ≠ val D (sem_ins i (sem_ind {a})) (n + j) := by
        intro heq
        have h2 := sem_dom_eq_at hS _ _ i (sem_ins_agree i (sem_ind {a})) (n + j) w
          (sem_chain_dom_at hS hchg hle) heq
        rw [hz a haN, h1 a haN] at h2
        exact Bool.false_ne_true h2
      have hgy : val D (sem_ins i (sem_ind {a})) (n + j) = true := by
        by_contra hc2
        rw [Bool.not_eq_true] at hc2
        apply hgne
        rw [hc2]
        by_contra hc3
        rw [Bool.not_eq_false] at hc3
        rw [val_mono hS _ _ (sem_ins_ge i _) _ hc3] at hc2
        exact Bool.noConfusion hc2
      rw [sem_val_gate_src hS _ hj s, ht, gop_true, Bool.and_eq_true] at hgy
      have hind := sem_sibling_indep hS i hj s hc hf _ _ (sem_ins_agree i (sem_ind {a}))
      rw [hgy.1, sem_ind_single] at hind
      exact mem_supp.mpr hind

variable [DecidableRel G]

theorem exactFullAt (hS : Strict n D) (i : Fin n) (w : ℕ) (hch : sem_Chain n D i.val w)
    (Bs : Finset (Fin n))
    (h0 : ∀ S : Finset (Fin n), S ⊆ Bs → (∀ a ∈ S, ¬ G i a) →
      val D (sem_ins i (sem_ind S)) w = false)
    (h1 : ∀ a ∈ Bs, G i a →
      val D (sem_ins i (sem_ind {a})) w = true ∧ val D (sem_ind {a}) w = false) :
    ∃ j s, j < D.length ∧ tag D j = true ∧ n + j ≤ w ∧
      sem_Chain n D i.val (src D (j, !s)) ∧
      val D (sem_ind (Bs \ Bs.filter (fun a => G i a))) (src D (j,s)) = false ∧
      ∀ a ∈ Bs, (a ∈ supp n D (src D (j, s)) ↔ G i a) := by
  classical
  obtain ⟨j, s, hj, ht, hle, hc, hdark, hsupp⟩ := factorFull hS i w hch Bs (Bs.filter (fun a => G i a))
    (Finset.filter_subset _ _)
    (h0 _ Finset.sdiff_subset (fun a ha hia => by
      rw [Finset.mem_sdiff, Finset.mem_filter] at ha
      exact ha.2 ⟨ha.1, hia⟩))
    (fun a ha => (h1 a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2).1)
    (fun a ha => (h1 a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2).2)
  refine ⟨j, s, hj, ht, hle, hc, hdark, fun a ha => ?_⟩
  constructor
  · intro has
    have : a ∈ supp n D (src D (j, s)) ∩ Bs := Finset.mem_inter.mpr ⟨has, ha⟩
    rw [hsupp, Finset.mem_filter] at this
    exact this.2
  · intro hia
    have : a ∈ Bs.filter (fun a => G i a) := Finset.mem_filter.mpr ⟨ha, hia⟩
    rw [← hsupp] at this
    exact (Finset.mem_inter.mp this).1

theorem pathFull (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D)
    (Bs : Finset (Fin n)) (hBs : ∀ a ∈ Bs, ∀ b ∈ Bs, ¬ G a b) {i : Fin n}
    (hch : sem_Chain n D i.val (outW n D)) :
    ∃ j s, j < D.length ∧ tag D j = true ∧ sem_Chain n D i.val (src D (j, !s)) ∧
      val D (sem_ind (Bs \ Bs.filter (fun a => G i a))) (src D (j,s)) = false ∧
      ∀ a ∈ Bs, (a ∈ supp n D (src D (j, s)) ↔ G i a) := by
  obtain ⟨j, s, hj, ht, -, hc, hdark, hsupp⟩ := exactFullAt (G := G) hS i (outW n D) hch Bs
    (fun S hS1 hS2 => by
      by_contra hc
      rw [Bool.not_eq_false] at hc
      rcases sem_ins_ind_edge hG ((hC _).mp hc) with ⟨a, ha, hia⟩ | ⟨a, ha, b, hb, hab⟩
      · exact hS2 a ha hia
      · exact hBs a (hS1 ha) b (hS1 hb) hab)
    (fun a _ hia => by
      constructor
      · exact (hC _).mpr ⟨i, a, hia, sem_ins_self i _, by simp [sem_ins, sem_ind]⟩
      · by_contra hc
        rw [Bool.not_eq_false, sem_ind_single] at hc
        exact sem_single_no_edge hG a ((hC _).mp hc))
  exact ⟨j, s, hj, ht, hc, hdark, hsupp⟩


theorem pathDisjunction (hG : sem_Gr G) (hs : Strict n D) (hc : sem_Comp n G D)
    (B : Finset (Fin n)) (empty : ∀ a ∈ B, ∀ b ∈ B, ¬ G a b)
    {i : Fin n} (path : sem_Chain n D i.val (outW n D)) :
    ∃ j s, j < D.length ∧ tag D j = true ∧ sem_Chain n D i.val (src D (j,!s)) ∧
      ∀ S ⊆ B, (val D (sem_ind S) (src D (j,s)) = true ↔ ∃ a ∈ S, G i a) := by
  classical
  obtain ⟨j,s,hj,ht,chain,dark,support⟩ := pathFull hG hs hc B empty path
  refine ⟨j,s,hj,ht,chain,?_⟩
  intro S sub
  constructor
  · intro on
    by_contra h
    have le : ∀ q, sem_ind S q = true → sem_ind (B \ B.filter (fun a => G i a)) q = true := by
      intro q v
      have hq : q ∈ S := by simpa [sem_ind] using v
      have hn : ¬G i q := fun e => h ⟨q,hq,e⟩
      simp [sem_ind, sub hq, hn]
    have z := val_mono hs _ _ le _ on
    rw [dark] at z
    contradiction
  · rintro ⟨a,ha,edge⟩
    apply sem_val_of_supp hs ((support a (sub ha)).mpr edge)
    simp [sem_ind,ha]


/-- Distinct internal constants and distinct bypass products obtained when a common
neighbour of a family of unique-path selectors is set true. -/
theorem clampFamily {J : Type} (hG : sem_Gr G) (hs : Strict n D) (hc : sem_Comp n G D)
    (B : Finset (Fin n)) (stable : ∀ a ∈ B, ∀ b ∈ B, ¬ G a b)
    (label : J → Fin n) (one : Function.Injective label) (p : Fin n)
    (near : ∀ i, G (label i) p) (inside : ∀ i a, G (label i) a → a ∈ B)
    (roads : ∀ i, sem_Chain n D (label i).val (outW n D)) :
    ∃ (j : J → Nat) (s : J → Bool),
      Function.Injective j ∧ Function.Injective (fun i => src D (j i,s i)) ∧
      (∀ i, j i < D.length ∧ tag D (j i) = true ∧ n ≤ src D (j i,s i)) ∧
      (∀ i k, n+j i ≠ src D (j k,s k)) ∧
      ∀ i (x : Fin n → Bool), x p = true →
        val D x (src D (j i,s i)) = true ∧
        val D x (n+j i) = val D x (src D (j i,!s i)) := by
  classical
  choose j s hj ht chain row using fun i => pathDisjunction hG hs hc B stable (roads i)
  have get (i : J) (a : Fin n) (ha : a ∈ B) :
      val D (single a) (src D (j i,s i)) = true ↔ G (label i) a := by
    have h := row i {a} (Finset.singleton_subset_iff.mpr ha)
    simpa [sem_ind_single] using h
  have light (i : J) := (get i p (inside i p (near i))).mpr (near i)
  have dark (i : J) : val D (single p) (src D (j i,!s i)) = false := by
    apply (sem_dom_split hs hc (single p) (label i) _ (sem_chain_dom hs (chain i))
      (sem_single_no_edge hG p) ?_).1
    exact ⟨label i,p,near i,sem_ins_self _ _,by simp [sem_ins,single]⟩
  have wi : Function.Injective (fun i => src D (j i,s i)) := by
    intro i k e
    by_contra d
    obtain ⟨a,edge,off⟩ := hG.2.2.1 _ _ (fun u => d (one u))
    have y := (get i a (inside i a edge)).mpr edge
    change src D (j i,s i) = src D (j k,s k) at e
    rw [e] at y
    exact off ((get k a (inside i a edge)).mp y)
  have ji : Function.Injective j := by
    intro i k e
    by_cases b : s i = s k
    · apply wi
      simp only [e,b]
    · have b' : s i = !s k := by cases l : s i <;> cases r : s k <;> simp_all
      have y := light i
      rw [e,b',dark] at y
      contradiction
  refine ⟨j,s,ji,wi,?_,?_,?_⟩
  · intro i
    refine ⟨hj i,ht i,?_⟩
    by_contra! w
    let v : Fin n := ⟨src D (j i,s i),w⟩
    obtain ⟨a,ha,d⟩ := hG.2.2.2 (label i) v
    have z := (get i a (inside i a ha)).mpr ha
    rw [val_input D _ _ w] at z
    exact d ((of_decide_eq_true z).symm)
  · intro i k eq
    have y := light k
    rw [← eq,sem_val_gate_src hs _ (hj i) (s i),ht i,gop_true,dark] at y
    simp at y
  · intro i x on
    have bright := val_mono hs (single p) x (fun q v => by
      have eq : q = p := of_decide_eq_true v
      simpa only [eq] using on) _ (light i)
    refine ⟨bright,?_⟩
    rw [sem_val_gate_src hs _ (hj i) (s i),ht i,gop_true,bright]
    simp

theorem twoFamilies {m n d : Nat} {D : Dag} (hs : Strict m D) (F : Nat → FunB n)
    (inputs : ∀ w<m, Avail ([] : Dag) (F w))
    (step : ∀ j<D.length, ∀ x,F (m+j) x=gop (tag D j) (F (opA D j) x) (F (opB D j) x))
    (j w : Fin d → Nat) (ij : Function.Injective j) (iw : Function.Injective w)
    (jr : ∀ i, j i < D.length) (wr : ∀ i, m≤w i ∧ w i<m+D.length)
    (apart : ∀ i k, m+j i≠w k) (cw : ∀ i,Cheap F (w i)) (cj : ∀ i,Cheap F (m+j i)) :
    ∃ R : Dag, Strict n R ∧ R.length + 2*d ≤ D.length ∧ ∀ v<m+D.length, Avail R (F v) := by
  classical
  let A := Finset.univ.image j
  let B := Finset.univ.image (fun i => w i-m)
  have addback (i : Fin d) : m + (w i-m) = w i := by have := (wr i).1; omega
  have mon : Function.Injective (fun i=>w i-m) := by
    intro a b eq
    change w a-m = w b-m at eq
    apply iw
    rw [←addback a,←addback b,eq]
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v va vb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp va
    obtain ⟨k,_,e⟩ := Finset.mem_image.mp vb
    exact apart i k (by rw [←e,addback])
  have good : ∀ a∈A∪B, Cheap F (m+a) := by
    intro a mem
    rcases Finset.mem_union.mp mem with ax|bx
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ax
      exact cj i
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp bx
      rw [addback]
      exact cw i
  have rng : A∪B ⊆ Finset.range D.length := by
    intro a mem
    rcases Finset.mem_union.mp mem with ax|bx
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ax
      exact Finset.mem_range.mpr (jr i)
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp bx
      show w i-m ∈ Finset.range D.length
      apply Finset.mem_range.mpr
      have := (wr i).2
      have := (wr i).1
      omega
  have ca : A.card=d := by simp [A,Finset.card_image_of_injective _ ij]
  have cb : B.card=d := by simp [B,Finset.card_image_of_injective _ mon]
  obtain ⟨R,sr,price,ev⟩ := compile F D hs inputs (A∪B) good step D.length (le_refl _)
  rw [Finset.inter_eq_right.mpr rng,Finset.card_union_of_disjoint dis,ca,cb] at price
  exact ⟨R,sr,by omega,ev⟩

theorem clampPaid {m n d : Nat} {D : Dag} {G : Fin m → Fin m → Prop} [DecidableRel G]
    (gr : sem_Gr G) (live : StrictLive m D) (sem : sem_Comp m G D)
    (B : Finset (Fin m)) (stable : ∀ a∈B,∀ b∈B,¬G a b)
    (v : Fin d → Fin m) (inj : Function.Injective v) (p : Fin m)
    (near : ∀ i,G (v i) p) (inB : ∀ i a,G (v i) a → a∈B)
    (path : ∀ i,sem_Chain m D (v i).val (outW m D))
    (chart : (Fin n→Bool) → Fin m→Bool) (pin : ∀ x,chart x p=true)
    (inputs : ∀ i : Fin m,Avail ([] : Dag) (fun x=>chart x i)) :
    ∃ R : Dag, Strict n R ∧ R.length + 2*d ≤ D.length ∧
      Avail R (fun x => val D (chart x) (outW m D)) := by
  obtain ⟨j,s,ij,iw,loc,apart,yes⟩ := clampFamily gr live.1 sem B stable v inj p near inB path
  let F : Nat → FunB n := fun w x => val D (chart x) w
  have rawOK (w : Nat) (hw : w<m) : Avail ([] : Dag) (F w) := by
    have eq : F w = (fun x => chart x ⟨w,hw⟩) := funext (fun x => val_input D _ w hw)
    rw [eq]
    exact inputs _
  have st (k : Nat) (hk : k<D.length) (x) :
      F (m+k) x = gop (tag D k) (F (opA D k) x) (F (opB D k) x) := val_gate live.1 _ k hk
  obtain ⟨R,hs,price,ev⟩ := twoFamilies live.1 F rawOK st j (fun i=>src D (j i,s i)) ij iw
    (fun i=>(loc i).1) (fun i=>⟨(loc i).2.2,lt_of_lt_of_le (sem_src_lt live.1 (loc i).1 (s i)) (Nat.add_le_add_left (loc i).1.le _)⟩)
    apart (fun i=>Or.inl ⟨true,fun x=>(yes i (chart x) (pin x)).1⟩)
    (fun i=>Or.inr ⟨src D (j i,!(s i)),sem_src_lt live.1 (loc i).1 _,fun x=>(yes i (chart x) (pin x)).2⟩)
  have pos := List.length_pos_iff.mpr live.2.2
  exact ⟨R,hs,price,ev _ (by unfold outW; omega)⟩

def Essential {n : Nat} (f : FunB n) :=
  ∀ i : Fin n,∃ x y : Fin n → Bool,(∀ k,k≠i → x k=y k) ∧ f x≠f y

theorem realize {n : Nat} (mn : 2 ≤ n) {D : Dag} (hs : Strict n D)
    (f : FunB n) (ess : Essential f) (here : Avail D f) :
    ∃ Q : Dag, StrictLive n Q ∧ Q.length ≤ D.length ∧ ∀ x, val Q x (outW n Q)=f x := by
  obtain ⟨r,ok,ev⟩ := here
  cases r with
  | inl b =>
    obtain ⟨x,y,-,ne⟩ := ess ⟨0,by omega⟩
    exact False.elim (ne ((ev x).symm.trans (ev y)))
  | inr w =>
    have small : w < n+D.length := ok
    change ∀ x,val D x w=f x at ev
    by_cases h : w<n
    · let j : Fin n := if w=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
      have different : (⟨w,h⟩ : Fin n) ≠ j := by
        intro eq
        have eqv := congrArg Fin.val eq
        by_cases z : w=0 <;> simp [j,z] at eqv <;> omega
      obtain ⟨x,y,fix,ne⟩ := ess j
      apply False.elim
      apply ne
      rw [←ev x,←ev y,val_input D x w h,val_input D y w h]
      exact fix _ different
    · let k := w-n+1
      have le : k ≤ D.length := by dsimp [k]; omega
      have len : (D.take k).length=k := by rw [List.length_take]; omega
      have last : outW n (D.take k)=w := by unfold outW; rw [len]; dsimp [k]; omega
      have ne : D.take k≠[] := by
        intro eq
        rw [eq] at len
        simp [k] at len
      obtain ⟨Q,sq,price,correct⟩ := na_live_aux f ess _ (D.take k) len
        (na_strict_take hs k) ne (fun x => by
          rw [last,val_take D x k w (by dsimp [k]; omega) le,ev])
      exact ⟨Q,sq,price.trans le,correct⟩

theorem falsePin {m n : Nat} {D : Dag} (live : StrictLive m D) (p : Fin m)
    (chart : (Fin n → Bool) → Fin m → Bool) (off : ∀ x,chart x p=false)
    (ins : ∀ i : Fin m,Avail ([] : Dag) (fun x=>chart x i)) :
    ∃ R : Dag,Strict n R ∧ R.length+1 ≤ D.length ∧
      Avail R (fun x => val D (chart x) (outW m D)) := by
  classical
  have pos := List.length_pos_iff.mpr live.2.2
  have use := live.2.1 p.val (by have := p.isLt; omega)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (readers D p.val).card from use)
  obtain ⟨bound,side⟩ := Finset.mem_filter.mp hj
  have lj := Finset.mem_range.mp bound
  let F : Nat → FunB n := fun w x=>val D (chart x) w
  have e (x) : F p.val x=false := (val_input D (chart x) _ p.isLt).trans (off x)
  have st (k : Nat) (hk : k < D.length) (x) :
      F (m+k) x = gop (tag D k) (F (opA D k) x) (F (opB D k) x) := val_gate live.1 _ k hk
  have cj : Cheap F (m+j) := by
    obtain ⟨a,b,-⟩ := live.1 j lj
    rcases side with left|right
    · cases t : tag D j with
      | false => exact Or.inr ⟨_,b,fun x => by rw [st j lj,t,left,e]; simp⟩
      | true => exact Or.inl ⟨false,fun x => by rw [st j lj,t,left,e]; simp⟩
    · cases t : tag D j with
      | false => exact Or.inr ⟨_,a,fun x => by rw [st j lj,t,right,e]; simp⟩
      | true => exact Or.inl ⟨false,fun x => by rw [st j lj,t,right,e]; simp⟩
  have rs (w : Nat) (hw : w<m) : Avail ([] : Dag) (F w) := by
    rw [show F w = (fun x => chart x ⟨w,hw⟩) from funext (fun x => val_input D _ w hw)]
    exact ins _
  obtain ⟨Q,sq,price,all⟩ := compile F D live.1 rs {j} (by
    intro k mem; have eq := Finset.mem_singleton.mp mem; subst k; exact cj) st D.length le_rfl
  have inter : Finset.range D.length ∩ {j} = {j} := Finset.inter_eq_right.mpr (by simpa using lj)
  rw [inter,Finset.card_singleton] at price
  exact ⟨Q,sq,price,all _ (by unfold outW; omega)⟩

structure Board where
  n : Nat
  eval : FunB n
def Admissible (b : Board) := 2 ≤ b.n ∧ Essential b.eval
inductive Erasures : Board → Nat → Board → Prop where
  | stop (a : Board) : Erasures a 0 a
  | pin {a b c : Board} {r : Nat} (p : Fin a.n)
    (chart : (Fin b.n → Bool) → Fin a.n → Bool) (off : ∀ x,chart x p=false)
    (inputs : ∀ i : Fin a.n,Avail ([] : Dag) (fun x=>chart x i))
    (eqv : ∀ x,a.eval (chart x)=b.eval x) (hb : Admissible b)
    (rest : Erasures b r c) : Erasures a (r+1) c

theorem eraseMany {a c : Board} {r : Nat} (path : Erasures a r c) :
    ∀ {D : Dag}, StrictLive a.n D → (∀ x,val D x (outW a.n D)=a.eval x) →
      ∃ Q : Dag,StrictLive c.n Q ∧ Q.length+r ≤ D.length ∧
        ∀ x,val Q x (outW c.n Q)=c.eval x := by
  induction path with
  | stop a =>
    intro D live correct
    exact ⟨D,live,by omega,correct⟩
  | @pin a b c r p chart off inputs eqv hb rest ih =>
    intro D live correct
    obtain ⟨S,ss,save,sa⟩ := falsePin live p chart off inputs
    have eq : (fun x=>val D (chart x) (outW a.n D))=b.eval := funext (fun x=>(correct _).trans (eqv x))
    rw [eq] at sa
    obtain ⟨P,pl,lp,pc⟩ := realize hb.1 ss b.eval hb.2 sa
    obtain ⟨Q,ql,lq,qc⟩ := ih pl pc
    exact ⟨Q,ql,by omega,qc⟩
theorem clampThenErase {m d : Nat} {D : Dag} {G : Fin m → Fin m → Prop} [DecidableRel G]
    (gr : sem_Gr G) (live : StrictLive m D) (sem : sem_Comp m G D)
    (B : Finset (Fin m)) (stable : ∀ a∈B,∀ b∈B,¬G a b)
    (v : Fin d → Fin m) (inj : Function.Injective v) (p : Fin m)
    (near : ∀ i,G (v i) p) (inB : ∀ i a,G (v i) a → a∈B)
    (path : ∀ i,sem_Chain m D (v i).val (outW m D))
    {a c : Board} (chart : (Fin a.n→Bool) → Fin m→Bool) (pin : ∀ x,chart x p=true)
    (inputs : ∀ i : Fin m,Avail ([] : Dag) (fun x=>chart x i))
    (eqv : ∀ x,val D (chart x) (outW m D)=a.eval x) (ad : Admissible a)
    (tail : Erasures a d c) :
    ∃ Q : Dag,StrictLive c.n Q ∧ Q.length+3*d ≤ D.length ∧
      ∀ x,val Q x (outW c.n Q)=c.eval x := by
  obtain ⟨R,sr,lR,evR⟩ := clampPaid gr live sem B stable v inj p near inB path chart pin inputs
  rw [show (fun x=>val D (chart x) (outW m D))=a.eval from funext eqv] at evR
  obtain ⟨P,pl,lP,evP⟩ := realize ad.1 sr a.eval ad.2 evR
  obtain ⟨Q,ql,lQ,evQ⟩ := eraseMany tail pl evP
  exact ⟨Q,ql,by omega,evQ⟩

open PEqualNP.Outside.L_meta_971_aux
abbrev Atom (n : Nat) := Bool ⊕ Fin n
abbrev Term (n : Nat) := Atom n × Atom n
def evalAtom (x : Fin n→Bool) : Atom n → Bool
  | .inl b => b
  | .inr i => x i
def holds (x : Fin n→Bool) (t : Term n) := evalAtom x t.1=true ∧ evalAtom x t.2=true
def active (K : List (Term n)) (x : Fin n→Bool) : Prop := ∃ t∈K,holds x t
def ev (K : List (Term n)) (x : Fin n→Bool) :=
  K.any fun t=>evalAtom x t.1 && evalAtom x t.2
theorem ev_true (K : List (Term n)) (x : Fin n→Bool) : ev K x=true ↔ active K x := by
  simp only [ev,List.any_eq_true,Bool.and_eq_true_iff,active,holds]
def subsTerm (p q : Term n) : Bool :=
  (p.1 == Sum.inl false) || (p.2 == Sum.inl false) ||
    [q.1,q.2].all (fun a=> (a == Sum.inl true) || (a == p.1) || (a == p.2))
theorem subHolds {p q : Term n} (h : subsTerm p q=true) {x : Fin n→Bool} (on : holds x p) :
    holds x q := by
  unfold subsTerm at h
  simp only [Bool.or_eq_true,beq_iff_eq,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff] at h
  rcases h with ((e|e)|⟨a,b⟩)
  · have z := on.1; rw [e] at z; contradiction
  · have z := on.2; rw [e] at z; contradiction
  · have f (i : Atom n) (hi : (i=Sum.inl true ∨ i=p.1) ∨ i=p.2) : evalAtom x i=true := by
      rcases hi with ((a|b)|c)
      · subst i; rfl
      · rw [b]; exact on.1
      · rw [c]; exact on.2
    exact ⟨f _ a,f _ b⟩

def contains (K J : List (Term n)) := K.all (fun t=> J.any (fun q=>subsTerm t q))
theorem implies {K J : List (Term n)} (c : contains K J=true) (x : Fin n→Bool)
    (h : active K x) : active J x := by
  obtain ⟨t,mem,on⟩ := h
  obtain ⟨q,inq,sub⟩ := List.any_eq_true.mp (List.all_eq_true.mp c _ mem)
  exact ⟨q,inq,subHolds sub on⟩
def onChart (P : Fin m → Atom n) : Atom m → Atom n
  | .inl b => .inl b
  | .inr i => P i
def chartList (K : List (Term m)) (P : Fin m → Atom n) :=
  K.map fun t=>(onChart P t.1,onChart P t.2)
def plug (P : Fin m → Atom n) (x : Fin n→Bool) (i : Fin m) := evalAtom x (P i)
theorem evalPlug (P : Fin m → Atom n) (x : Fin n→Bool) (a : Atom m) :
    evalAtom (plug P x) a=evalAtom x (onChart P a) := by cases a <;> rfl
theorem plugList (K : List (Term m)) (P : Fin m → Atom n) (x : Fin n→Bool) :
    ev K (plug P x)=ev (chartList K P) x := by
  induction K with
  | nil => rfl
  | cons a tail ih =>
    change (evalAtom (plug P x) a.1 && evalAtom (plug P x) a.2 || ev tail (plug P x)) = _
    rw [evalPlug,evalPlug,ih]
    rfl
theorem semanticChart {K : List (Term m)} {J : List (Term n)} (P : Fin m → Atom n)
    (a : contains (chartList K P) J=true) (b : contains J (chartList K P)=true) (x) :
    ev K (plug P x)=ev J x := by
  rw [plugList,Bool.eq_iff_iff]
  exact (ev_true _ _).trans (Iff.trans ⟨implies a x,implies b x⟩ (ev_true _ _).symm)
theorem plugRaw (P : Fin m → Atom n) (i : Fin m) : Avail ([] : Dag) (fun x=>plug P x i) := by
  cases e : P i with
  | inl b => simpa only [plug,e,evalAtom] using (literal (n:=n) [] b)
  | inr v => simpa only [plug,e,evalAtom] using (raw [] v)

def termBoard (K : List (Term n)) : Board := ⟨n,ev K⟩
/-- A private positive pair containing each input certifies essentiality for the whole DNF. -/
theorem termGood (K : List (Term n)) (hn : 2≤n) (w : Fin n→Fin n)
    (contrast : ∀ i : Fin n, ev K (fun j=>decide (j=i ∨ j=w i)) ≠
      ev K (fun j=>decide (j=w i ∧ j≠i))) : Admissible (termBoard K) := by
  refine ⟨hn,?_⟩
  intro i
  refine ⟨_,_,?_,contrast i⟩
  intro k ne
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro (eq|eq)
    · exact False.elim (ne eq)
    · exact ⟨eq,ne⟩
  · intro h
    exact Or.inr h.1
theorem termPin (K : List (Term m)) (J : List (Term n)) (P : Fin m→Atom n)
    (p : Fin m) (no : P p=Sum.inl false) (ad : Admissible (termBoard J))
    (a : contains (chartList K P) J=true) (b : contains J (chartList K P)=true)
    {r : Nat} {c : Board} (future : Erasures (termBoard J) r c) :
    Erasures (termBoard K) (r+1) c :=
  Erasures.pin (a:=termBoard K) (b:=termBoard J) (c:=c) p (plug P) (fun x=>by simp [plug,no,evalAtom]) (plugRaw P)
    (semanticChart P a b) ad future

namespace ActualCharts
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
def neighbors : Array Nat := #[10518528,4259840,8527872,286720,573440,1155072,2310144,4620288,9240576,1703936,3407872,6823936,13647872,2092,4184,177,354,708,1416,2832,5664,3137,6274,4357]
def board (i j : Fin 24) := neighbors[i.val]!.testBit j.val=true
instance (i j : Fin 24) : Decidable (board i j) := by unfold board; infer_instance
theorem geo : sem_Gr board := by unfold sem_Gr; decide +kernel
def mainList : List (Term 24) := [((.inr 0),(.inr 15)),((.inr 0),(.inr 21)),((.inr 0),(.inr 23)),((.inr 1),(.inr 16)),((.inr 1),(.inr 22)),((.inr 2),(.inr 13)),((.inr 2),(.inr 17)),((.inr 2),(.inr 23)),((.inr 3),(.inr 13)),((.inr 3),(.inr 14)),((.inr 3),(.inr 18)),((.inr 4),(.inr 14)),((.inr 4),(.inr 15)),((.inr 4),(.inr 19)),((.inr 5),(.inr 13)),((.inr 5),(.inr 15)),((.inr 5),(.inr 16)),((.inr 5),(.inr 20)),((.inr 6),(.inr 14)),((.inr 6),(.inr 16)),((.inr 6),(.inr 17)),((.inr 6),(.inr 21)),((.inr 7),(.inr 15)),((.inr 7),(.inr 17)),((.inr 7),(.inr 18)),((.inr 7),(.inr 22)),((.inr 8),(.inr 16)),((.inr 8),(.inr 18)),((.inr 8),(.inr 19)),((.inr 8),(.inr 23)),((.inr 9),(.inr 17)),((.inr 9),(.inr 19)),((.inr 9),(.inr 20)),((.inr 10),(.inr 18)),((.inr 10),(.inr 20)),((.inr 10),(.inr 21)),((.inr 11),(.inr 13)),((.inr 11),(.inr 19)),((.inr 11),(.inr 21)),((.inr 11),(.inr 22)),((.inr 12),(.inr 14)),((.inr 12),(.inr 20)),((.inr 12),(.inr 22)),((.inr 12),(.inr 23))]

def actualVar {n : Nat} : Atom n → Bool
  | .inl _ => false
  | .inr _ => true
theorem vars_ok {n : Nat} {K : List (Term n)}
    (h : K.all (fun t=>actualVar t.1 && actualVar t.2)=true) :
    ∀ t∈K,∃ i j : Fin n,t=(Sum.inr i,Sum.inr j) := by
  rintro ⟨a,b⟩ m
  have ok := List.all_eq_true.mp h _ m
  cases a <;> cases b <;> simp_all [actualVar]
theorem pairSem (K : List (Term n)) (G : Fin n→Fin n→Prop)
    (pairs : ∀ i j,G i j ↔ (Sum.inr i,Sum.inr j)∈K ∨ (Sum.inr j,Sum.inr i)∈K)
    (vars : ∀ t∈K,∃ i j : Fin n,t=(Sum.inr i,Sum.inr j)) (x) :
    ev K x=true ↔ sem_Edge G x := by
  rw [ev_true]
  constructor
  · rintro ⟨t,mt,on⟩
    obtain ⟨i,j,rfl⟩ := vars t mt
    exact ⟨i,j,(pairs _ _).mpr (Or.inl mt),on.1,on.2⟩
  · rintro ⟨i,j,ed,hi,hj⟩
    rcases (pairs _ _).mp ed with m|m
    · exact ⟨_,m,hi,hj⟩
    · exact ⟨_,m,hj,hi⟩

theorem mainListPairs : ∀ i j : Fin 24, board i j ↔
    (Sum.inr i,Sum.inr j)∈mainList ∨ (Sum.inr j,Sum.inr i)∈mainList := by
  have check : ∀ i j : Fin 24, (neighbors[i.val]!.testBit j.val ==
    (mainList.contains ((Sum.inr i,Sum.inr j) : Term 24) ||
     mainList.contains ((Sum.inr j,Sum.inr i) : Term 24)))=true := by decide +kernel
  intro i j
  change neighbors[i.val]!.testBit j.val = true ↔ _
  rw [beq_iff_eq.mp (check i j)]
  simp only [Bool.or_eq_true,List.contains_iff_mem]
theorem mainListVars : ∀ t ∈ mainList, ∃ i j : Fin 24,t=(Sum.inr i,Sum.inr j) := by
  exact vars_ok (K:=mainList) (by decide +kernel)
theorem mainListAgree (x : Fin 24 → Bool) : ev mainList x=true ↔ sem_Edge board x :=
  pairSem mainList board mainListPairs mainListVars x
namespace Pin1
def residualN : Array Nat := #[1589248,1085440,77824,155648,282624,565248,114688,1245184,425984,851968,659456,1318912,1046,2092,89,354,708,1416,2832,1569,2179]
def residual (i j : Fin 21) := residualN[i.val]!.testBit j.val=true
instance (i j : Fin 21) : Decidable (residual i j) := by unfold residual; infer_instance
def terms0 : List (Term 21) := [((.inr 0),(.inr 14)),((.inr 0),(.inr 19)),((.inr 0),(.inr 20)),((.inr 1),(.inr 12)),((.inr 1),(.inr 15)),((.inr 1),(.inr 20)),((.inr 2),(.inr 12)),((.inr 2),(.inr 13)),((.inr 2),(.inr 16)),((.inr 3),(.inr 13)),((.inr 3),(.inr 14)),((.inr 3),(.inr 17)),((.inr 4),(.inr 12)),((.inr 4),(.inr 14)),((.inr 4),(.inr 18)),((.inr 5),(.inr 13)),((.inr 5),(.inr 15)),((.inr 5),(.inr 19)),((.inr 6),(.inr 14)),((.inr 6),(.inr 15)),((.inr 6),(.inr 16)),((.inr 7),(.inr 16)),((.inr 7),(.inr 17)),((.inr 7),(.inr 20)),((.inr 8),(.inr 15)),((.inr 8),(.inr 17)),((.inr 8),(.inr 18)),((.inr 9),(.inr 16)),((.inr 9),(.inr 18)),((.inr 9),(.inr 19)),((.inr 10),(.inr 12)),((.inr 10),(.inr 17)),((.inr 10),(.inr 19)),((.inr 11),(.inr 13)),((.inr 11),(.inr 18)),((.inr 11),(.inr 20))]
def witness0 (i : Fin 21) : Fin 21 := Fin.ofNat 21 ((#[14,12,12,13,12,13,14,16,15,16,12,13,1,2,0,1,2,3,4,0,0] : Array Nat)[i.val]!)
theorem good0 : Admissible (termBoard terms0) := termGood terms0 (by decide) witness0 (by decide +kernel)
def terms1 : List (Term 22) := [((.inr 0),(.inr 14)),((.inr 0),(.inr 19)),((.inr 0),(.inr 20)),((.inr 1),(.inr 12)),((.inr 1),(.inr 15)),((.inr 1),(.inr 20)),((.inr 2),(.inr 12)),((.inr 2),(.inr 13)),((.inr 2),(.inr 16)),((.inr 3),(.inr 13)),((.inr 3),(.inr 14)),((.inr 3),(.inr 17)),((.inr 4),(.inr 12)),((.inr 4),(.inr 14)),((.inr 4),(.inr 18)),((.inr 5),(.inr 13)),((.inr 5),(.inr 15)),((.inr 5),(.inr 19)),((.inr 6),(.inr 14)),((.inr 6),(.inr 15)),((.inr 6),(.inr 16)),((.inr 7),(.inr 16)),((.inr 7),(.inr 17)),((.inr 7),(.inr 20)),((.inr 8),(.inr 15)),((.inr 8),(.inr 17)),((.inr 8),(.inr 18)),((.inr 9),(.inr 16)),((.inr 9),(.inr 18)),((.inr 9),(.inr 19)),((.inr 10),(.inr 12)),((.inr 10),(.inr 17)),((.inr 10),(.inr 19)),((.inr 11),(.inr 13)),((.inr 11),(.inr 18)),((.inr 11),(.inr 20)),((.inr 21),(.inr 21))]
def witness1 (i : Fin 22) : Fin 22 := Fin.ofNat 22 ((#[14,12,12,13,12,13,14,16,15,16,12,13,1,2,0,1,2,3,4,0,0,21] : Array Nat)[i.val]!)
theorem good1 : Admissible (termBoard terms1) := termGood terms1 (by decide) witness1 (by decide +kernel)
def off1 (i : Fin 22) : Atom 21 := if h : i.val<21 then .inr ⟨i.val,h⟩ else .inl false
theorem tail1 : Erasures (termBoard terms1) 1 (termBoard terms0) :=
  termPin terms1 terms0 off1 21 (by decide +kernel) good0 (by decide +kernel) (by decide +kernel) (.stop _)
def terms2 : List (Term 23) := [((.inr 0),(.inr 14)),((.inr 0),(.inr 19)),((.inr 0),(.inr 20)),((.inr 1),(.inr 12)),((.inr 1),(.inr 15)),((.inr 1),(.inr 20)),((.inr 2),(.inr 12)),((.inr 2),(.inr 13)),((.inr 2),(.inr 16)),((.inr 3),(.inr 13)),((.inr 3),(.inr 14)),((.inr 3),(.inr 17)),((.inr 4),(.inr 12)),((.inr 4),(.inr 14)),((.inr 4),(.inr 18)),((.inr 5),(.inr 13)),((.inr 5),(.inr 15)),((.inr 5),(.inr 19)),((.inr 6),(.inr 14)),((.inr 6),(.inr 15)),((.inr 6),(.inr 16)),((.inr 7),(.inr 16)),((.inr 7),(.inr 17)),((.inr 7),(.inr 20)),((.inr 8),(.inr 15)),((.inr 8),(.inr 17)),((.inr 8),(.inr 18)),((.inr 9),(.inr 16)),((.inr 9),(.inr 18)),((.inr 9),(.inr 19)),((.inr 10),(.inr 12)),((.inr 10),(.inr 17)),((.inr 10),(.inr 19)),((.inr 11),(.inr 13)),((.inr 11),(.inr 18)),((.inr 11),(.inr 20)),((.inr 21),(.inr 21)),((.inr 22),(.inr 22))]
def witness2 (i : Fin 23) : Fin 23 := Fin.ofNat 23 ((#[14,12,12,13,12,13,14,16,15,16,12,13,1,2,0,1,2,3,4,0,0,21,22] : Array Nat)[i.val]!)
theorem good2 : Admissible (termBoard terms2) := termGood terms2 (by decide) witness2 (by decide +kernel)
def off2 (i : Fin 23) : Atom 22 := if h : i.val<22 then .inr ⟨i.val,h⟩ else .inl false
theorem tail2 : Erasures (termBoard terms2) 2 (termBoard terms0) :=
  termPin terms2 terms1 off2 22 (by decide +kernel) good1 (by decide +kernel) (by decide +kernel) tail1

theorem terms0Pairs : ∀ i j : Fin 21, residual i j ↔
    (Sum.inr i,Sum.inr j)∈terms0 ∨ (Sum.inr j,Sum.inr i)∈terms0 := by
  have check : ∀ i j : Fin 21, (residualN[i.val]!.testBit j.val ==
    (terms0.contains ((Sum.inr i,Sum.inr j) : Term 21) ||
     terms0.contains ((Sum.inr j,Sum.inr i) : Term 21)))=true := by decide +kernel
  intro i j
  change residualN[i.val]!.testBit j.val = true ↔ _
  rw [beq_iff_eq.mp (check i j)]
  simp only [Bool.or_eq_true,List.contains_iff_mem]
theorem terms0Vars : ∀ t ∈ terms0, ∃ i j : Fin 21,t=(Sum.inr i,Sum.inr j) := by
  exact vars_ok (K:=terms0) (by decide +kernel)
theorem terms0Agree (x : Fin 21 → Bool) : ev terms0 x=true ↔ sem_Edge residual x :=
  pairSem terms0 residual terms0Pairs terms0Vars x
def initial (i : Fin 24) : Atom 23 := if i.val=1 then .inl true else .inr (Fin.ofNat 23 ((#[0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,15,16,17,18,19,22,20] : Array Nat)[i.val]!))
def line (i : Fin 2) : Fin 24 := Fin.ofNat 24 ((#[16,22] : Array Nat)[i.val]!)
def shore : Finset (Fin 24) := Finset.univ.filter (fun i=>i.val<13)

theorem physical {D : Dag} (live : StrictLive 24 D) (correct : sem_Comp 24 board D)
    (zero : Bzero 24 D=0) (hard : ∀ i,line i ∈ ineligSet 24 D) :
    ∃ Q : Dag, StrictLive 21 Q ∧ Q.length+6≤D.length ∧ sem_Comp 21 residual Q := by
  have inject : Function.Injective line := by decide +kernel
  have goodChart (x : Fin 23→Bool) : val D (plug initial x) (outW 24 D)=ev terms2 x := by
    have eq : val D (plug initial x) (outW 24 D)=ev mainList (plug initial x) := by
      rw [Bool.eq_iff_iff]
      exact (correct _).trans (mainListAgree _).symm
    exact eq.trans (semanticChart initial (by decide +kernel : contains (chartList mainList initial) terms2=true)
      (by decide +kernel : contains terms2 (chartList mainList initial)=true) x)
  obtain ⟨Q,hs,fee,evQ⟩ := clampThenErase geo live correct shore (by decide +kernel)
    line inject 1 (by decide +kernel) (by decide +kernel)
    (fun i=>sem_noempty_chain_out geo live correct zero (hard i)) (a:=termBoard terms2) (c:=termBoard terms0)
    (plug initial) (fun x=>rfl) (plugRaw initial) goodChart good2 tail2
  change ∀ x : Fin 21→Bool,val Q x (outW 21 Q)=ev terms0 x at evQ
  exact ⟨Q,hs,fee,fun x=>by rw [evQ x]; exact terms0Agree x⟩
end Pin1
namespace Pin3
def residualN : Array Nat := #[659456,270336,540672,36864,77824,155648,282624,565248,114688,196608,425984,851968,89,178,356,1416,2832,1569,3138,2181]
def residual (i j : Fin 20) := residualN[i.val]!.testBit j.val=true
instance (i j : Fin 20) : Decidable (residual i j) := by unfold residual; infer_instance
def terms0 : List (Term 20) := [((.inr 0),(.inr 12)),((.inr 0),(.inr 17)),((.inr 0),(.inr 19)),((.inr 1),(.inr 13)),((.inr 1),(.inr 18)),((.inr 2),(.inr 14)),((.inr 2),(.inr 19)),((.inr 3),(.inr 12)),((.inr 3),(.inr 15)),((.inr 4),(.inr 12)),((.inr 4),(.inr 13)),((.inr 4),(.inr 16)),((.inr 5),(.inr 13)),((.inr 5),(.inr 14)),((.inr 5),(.inr 17)),((.inr 6),(.inr 12)),((.inr 6),(.inr 14)),((.inr 6),(.inr 18)),((.inr 7),(.inr 13)),((.inr 7),(.inr 15)),((.inr 7),(.inr 19)),((.inr 8),(.inr 14)),((.inr 8),(.inr 15)),((.inr 8),(.inr 16)),((.inr 9),(.inr 16)),((.inr 9),(.inr 17)),((.inr 10),(.inr 15)),((.inr 10),(.inr 17)),((.inr 10),(.inr 18)),((.inr 11),(.inr 16)),((.inr 11),(.inr 18)),((.inr 11),(.inr 19))]
def witness0 (i : Fin 20) : Fin 20 := Fin.ofNat 20 ((#[12,13,14,12,12,13,12,13,14,16,15,16,0,1,2,3,4,0,1,0] : Array Nat)[i.val]!)
theorem good0 : Admissible (termBoard terms0) := termGood terms0 (by decide) witness0 (by decide +kernel)
def terms1 : List (Term 21) := [((.inr 0),(.inr 12)),((.inr 0),(.inr 17)),((.inr 0),(.inr 19)),((.inr 1),(.inr 13)),((.inr 1),(.inr 18)),((.inr 2),(.inr 14)),((.inr 2),(.inr 19)),((.inr 3),(.inr 12)),((.inr 3),(.inr 15)),((.inr 4),(.inr 12)),((.inr 4),(.inr 13)),((.inr 4),(.inr 16)),((.inr 5),(.inr 13)),((.inr 5),(.inr 14)),((.inr 5),(.inr 17)),((.inr 6),(.inr 12)),((.inr 6),(.inr 14)),((.inr 6),(.inr 18)),((.inr 7),(.inr 13)),((.inr 7),(.inr 15)),((.inr 7),(.inr 19)),((.inr 8),(.inr 14)),((.inr 8),(.inr 15)),((.inr 8),(.inr 16)),((.inr 9),(.inr 16)),((.inr 9),(.inr 17)),((.inr 10),(.inr 15)),((.inr 10),(.inr 17)),((.inr 10),(.inr 18)),((.inr 11),(.inr 16)),((.inr 11),(.inr 18)),((.inr 11),(.inr 19)),((.inr 20),(.inr 20))]
def witness1 (i : Fin 21) : Fin 21 := Fin.ofNat 21 ((#[12,13,14,12,12,13,12,13,14,16,15,16,0,1,2,3,4,0,1,0,20] : Array Nat)[i.val]!)
theorem good1 : Admissible (termBoard terms1) := termGood terms1 (by decide) witness1 (by decide +kernel)
def off1 (i : Fin 21) : Atom 20 := if h : i.val<20 then .inr ⟨i.val,h⟩ else .inl false
theorem tail1 : Erasures (termBoard terms1) 1 (termBoard terms0) :=
  termPin terms1 terms0 off1 20 (by decide +kernel) good0 (by decide +kernel) (by decide +kernel) (.stop _)
def terms2 : List (Term 22) := [((.inr 0),(.inr 12)),((.inr 0),(.inr 17)),((.inr 0),(.inr 19)),((.inr 1),(.inr 13)),((.inr 1),(.inr 18)),((.inr 2),(.inr 14)),((.inr 2),(.inr 19)),((.inr 3),(.inr 12)),((.inr 3),(.inr 15)),((.inr 4),(.inr 12)),((.inr 4),(.inr 13)),((.inr 4),(.inr 16)),((.inr 5),(.inr 13)),((.inr 5),(.inr 14)),((.inr 5),(.inr 17)),((.inr 6),(.inr 12)),((.inr 6),(.inr 14)),((.inr 6),(.inr 18)),((.inr 7),(.inr 13)),((.inr 7),(.inr 15)),((.inr 7),(.inr 19)),((.inr 8),(.inr 14)),((.inr 8),(.inr 15)),((.inr 8),(.inr 16)),((.inr 9),(.inr 16)),((.inr 9),(.inr 17)),((.inr 10),(.inr 15)),((.inr 10),(.inr 17)),((.inr 10),(.inr 18)),((.inr 11),(.inr 16)),((.inr 11),(.inr 18)),((.inr 11),(.inr 19)),((.inr 20),(.inr 20)),((.inr 21),(.inr 21))]
def witness2 (i : Fin 22) : Fin 22 := Fin.ofNat 22 ((#[12,13,14,12,12,13,12,13,14,16,15,16,0,1,2,3,4,0,1,0,20,21] : Array Nat)[i.val]!)
theorem good2 : Admissible (termBoard terms2) := termGood terms2 (by decide) witness2 (by decide +kernel)
def off2 (i : Fin 22) : Atom 21 := if h : i.val<21 then .inr ⟨i.val,h⟩ else .inl false
theorem tail2 : Erasures (termBoard terms2) 2 (termBoard terms0) :=
  termPin terms2 terms1 off2 21 (by decide +kernel) good1 (by decide +kernel) (by decide +kernel) tail1
def terms3 : List (Term 23) := [((.inr 0),(.inr 12)),((.inr 0),(.inr 17)),((.inr 0),(.inr 19)),((.inr 1),(.inr 13)),((.inr 1),(.inr 18)),((.inr 2),(.inr 14)),((.inr 2),(.inr 19)),((.inr 3),(.inr 12)),((.inr 3),(.inr 15)),((.inr 4),(.inr 12)),((.inr 4),(.inr 13)),((.inr 4),(.inr 16)),((.inr 5),(.inr 13)),((.inr 5),(.inr 14)),((.inr 5),(.inr 17)),((.inr 6),(.inr 12)),((.inr 6),(.inr 14)),((.inr 6),(.inr 18)),((.inr 7),(.inr 13)),((.inr 7),(.inr 15)),((.inr 7),(.inr 19)),((.inr 8),(.inr 14)),((.inr 8),(.inr 15)),((.inr 8),(.inr 16)),((.inr 9),(.inr 16)),((.inr 9),(.inr 17)),((.inr 10),(.inr 15)),((.inr 10),(.inr 17)),((.inr 10),(.inr 18)),((.inr 11),(.inr 16)),((.inr 11),(.inr 18)),((.inr 11),(.inr 19)),((.inr 20),(.inr 20)),((.inr 21),(.inr 21)),((.inr 22),(.inr 22))]
def witness3 (i : Fin 23) : Fin 23 := Fin.ofNat 23 ((#[12,13,14,12,12,13,12,13,14,16,15,16,0,1,2,3,4,0,1,0,20,21,22] : Array Nat)[i.val]!)
theorem good3 : Admissible (termBoard terms3) := termGood terms3 (by decide) witness3 (by decide +kernel)
def off3 (i : Fin 23) : Atom 22 := if h : i.val<22 then .inr ⟨i.val,h⟩ else .inl false
theorem tail3 : Erasures (termBoard terms3) 3 (termBoard terms0) :=
  termPin terms3 terms2 off3 22 (by decide +kernel) good2 (by decide +kernel) (by decide +kernel) tail2

theorem terms0Pairs : ∀ i j : Fin 20, residual i j ↔
    (Sum.inr i,Sum.inr j)∈terms0 ∨ (Sum.inr j,Sum.inr i)∈terms0 := by
  have check : ∀ i j : Fin 20, (residualN[i.val]!.testBit j.val ==
    (terms0.contains ((Sum.inr i,Sum.inr j) : Term 20) ||
     terms0.contains ((Sum.inr j,Sum.inr i) : Term 20)))=true := by decide +kernel
  intro i j
  change residualN[i.val]!.testBit j.val = true ↔ _
  rw [beq_iff_eq.mp (check i j)]
  simp only [Bool.or_eq_true,List.contains_iff_mem]
theorem terms0Vars : ∀ t ∈ terms0, ∃ i j : Fin 20,t=(Sum.inr i,Sum.inr j) := by
  exact vars_ok (K:=terms0) (by decide +kernel)
theorem terms0Agree (x : Fin 20 → Bool) : ev terms0 x=true ↔ sem_Edge residual x :=
  pairSem terms0 residual terms0Pairs terms0Vars x
def initial (i : Fin 24) : Atom 23 := if i.val=3 then .inl true else .inr (Fin.ofNat 23 ((#[0,1,2,0,3,4,5,6,7,8,9,10,11,20,21,12,13,14,22,15,16,17,18,19] : Array Nat)[i.val]!))
def line (i : Fin 3) : Fin 24 := Fin.ofNat 24 ((#[13,14,18] : Array Nat)[i.val]!)
def shore : Finset (Fin 24) := Finset.univ.filter (fun i=>i.val<13)

theorem physical {D : Dag} (live : StrictLive 24 D) (correct : sem_Comp 24 board D)
    (zero : Bzero 24 D=0) (hard : ∀ i,line i ∈ ineligSet 24 D) :
    ∃ Q : Dag, StrictLive 20 Q ∧ Q.length+9≤D.length ∧ sem_Comp 20 residual Q := by
  have inject : Function.Injective line := by decide +kernel
  have goodChart (x : Fin 23→Bool) : val D (plug initial x) (outW 24 D)=ev terms3 x := by
    have eq : val D (plug initial x) (outW 24 D)=ev mainList (plug initial x) := by
      rw [Bool.eq_iff_iff]
      exact (correct _).trans (mainListAgree _).symm
    exact eq.trans (semanticChart initial (by decide +kernel : contains (chartList mainList initial) terms3=true)
      (by decide +kernel : contains terms3 (chartList mainList initial)=true) x)
  obtain ⟨Q,hs,fee,evQ⟩ := clampThenErase geo live correct shore (by decide +kernel)
    line inject 3 (by decide +kernel) (by decide +kernel)
    (fun i=>sem_noempty_chain_out geo live correct zero (hard i)) (a:=termBoard terms3) (c:=termBoard terms0)
    (plug initial) (fun x=>rfl) (plugRaw initial) goodChart good3 tail3
  change ∀ x : Fin 20→Bool,val Q x (outW 20 Q)=ev terms0 x at evQ
  exact ⟨Q,hs,fee,fun x=>by rw [evQ x]; exact terms0Agree x⟩
end Pin3
end ActualCharts

end PEqualNP.Outside.L_meta_9792.Rebate


namespace ActualFloor9792
open PEqualNP.Outside.L_meta_971_aux
open PEqualNP.Outside.L_meta_9792.GeneralPanel
open PEqualNP.Outside.L_meta_9792.Rebate.ActualCharts
theorem same : Geometry9792.G=board := by
  funext i j
  apply propext
  exact (by decide +kernel : ∀ i j,Geometry9792.G i j ↔ board i j) i j
theorem resA : Pin1.residual=Minor21.adj := by
  funext i j
  apply propext
  exact (by decide +kernel : ∀ i j,Pin1.residual i j ↔ Minor21.adj i j) i j
theorem resB : Pin3.residual=Minor20.adj := by
  funext i j
  apply propext
  exact (by decide +kernel : ∀ i j,Pin3.residual i j ↔ Minor20.adj i j) i j

theorem dagFloor {D : Dag} (live : StrictLive 24 D) (correct : sem_Comp 24 Geometry9792.G D) :
    43 ≤ D.length := by
  by_contra! small
  obtain ⟨Q,lq,sem,len,zero,hard⟩ := Root9792.reduce live correct (by omega)
  rw [same] at sem
  have a {z : Nat} (e : ineligSet 24 Q=Geometry9792.members z)
      (inc : ∀ i, Pin1.line i ∈Geometry9792.members z) : False := by
    obtain ⟨S,ls,price,comp⟩ := Pin1.physical lq sem zero (fun i=>e.symm ▸ inc i)
    rw [resA] at comp
    have := Minor21.residual37 ls comp
    omega
  rcases hard with e|e|e
  · have inc : ∀ i,Pin3.line i∈Geometry9792.members 287235 := by decide +kernel
    obtain ⟨S,ls,price,comp⟩ := Pin3.physical lq sem zero (fun i=>e.symm ▸ inc i)
    rw [resB] at comp
    have := Minor20.physical34 ls comp
    omega
  · exact a e (by decide +kernel)
  · exact a e (by decide +kernel)
end ActualFloor9792

namespace Final9792
open Geometry9792 PEqualNP.Outside.L_meta_971_aux PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem lower43 (hG : sem_Gr G)
    (C : Circuit) (hm : Monotone2 C) (correct : ∀ x : V → Bool,
      C.eval (List.ofFn x)=true ↔ sem_Edge G x) : 43≤C.size := by
  classical
  have single (i : V) : ¬ sem_Edge G (fun k => decide (k=i)) := by
    rintro ⟨u,v,edge,hu,hv⟩
    have eu : u=i := of_decide_eq_true hu
    have ev : v=i := of_decide_eq_true hv
    subst u
    subst v
    exact hG.2.1 i edge
  have extra (i : V) : ∃ j, G i j ∧ j≠i := hG.2.2.2 i i
  have hit {i j : V} (edge : G i j) :
      sem_Edge G (fun v => decide (v=i ∨ v=j)) := ⟨i,j,edge,by simp,by simp⟩
  obtain ⟨D,ld,lim,simulation⟩ := normalize_strictLive (n:=24) C hm
    (by
      intro b
      cases b
      · obtain ⟨v,edge,-⟩ := extra 0
        exact ⟨_,by rw [Ne,Bool.not_eq_false]; exact (correct _).mpr (hit edge)⟩
      · exact ⟨fun _ => false,fun e => by
          obtain ⟨u,v,_,h,_⟩ := (correct _).mp e
          contradiction⟩)
    (by
      intro i
      refine ⟨fun k => decide (k=i),fun h => single i ((correct _).mp ?_)⟩
      rw [h]
      simp)
    (by
      intro i
      obtain ⟨j,edge,diff⟩ := extra i
      refine ⟨fun k => decide (k=j),fun k => decide (k=i ∨ k=j),?_,?_⟩
      · intro k hk
        simp [hk]
      · intro same
        apply single j
        exact (correct _).mp (same.trans ((correct _).mpr (hit edge))))
  have sem : sem_Comp 24 G D := fun x => by rw [simulation x]; exact correct x
  have ind : ∀i∈ineligSet 24 D,∀j∈ineligSet 24 D,¬G i j := by
    intro i hi j hj ed
    exact (sem_elig_cover hG ld sem ed).elim (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).2
  have enriched := ActualFloor9792.dagFloor ld sem
  omega

theorem postedBoard43 (C : Circuit) (hm : Monotone2 C) (correct : ∀ x : V → Bool,
    C.eval (List.ofFn x)=true ↔ ∃u v : V,(u.val,v.val)∈Budget9792.listed ∧ x u=true ∧ x v=true) : 43≤C.size := by
  apply lower43 Budget9792.regular C hm
  intro x
  rw [correct]
  constructor
  · rintro ⟨u,v,h,hu,hv⟩
    exact ⟨u,v,(Budget9792.shown u v).mpr (Or.inl h),hu,hv⟩
  · rintro ⟨u,v,h,hu,hv⟩
    rcases (Budget9792.shown u v).mp h with h|h
    · exact ⟨u,v,h,hu,hv⟩
    · exact ⟨v,u,h,hv,hu⟩

end Final9792

namespace PEqualNP.Outside.L_meta_9737_aux.FirstReader
open PEqualNP.Outside.L_meta_971_aux
def reads (D : Dag) (j w : Nat) : Prop := opA D j=w ∨ opB D j=w

theorem escape {n : Nat} {D : Dag} (hs : Strict n D) (x y : Fin n → Bool)
    (T : Nat → Prop) (raw : ∀ i : Fin n, ¬T i.val → x i=y i)
    (j : Nat) (same : val D x (n+j) = val D y (n+j))
    (w : Nat) (inner : n ≤ w) (bound : w<n+D.length) (diff : val D x w ≠ val D y w) :
    ∃ k < D.length, k ≠ j ∧ ∃ v, T v ∧ reads D k v := by
  classical
  by_contra none
  have agree (q : Nat) : q < n+D.length → (n ≤ q ∨ ¬T q) → val D x q = val D y q := by
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro lim side
      by_cases small : q<n
      · have away : ¬T q := side.resolve_left (by omega)
        simpa only [val_input D x q small,val_input D y q small] using raw ⟨q,small⟩ away
      · let k := q-n
        have qk : q=n+k := by dsimp [k]; omega
        have kl : k<D.length := by omega
        by_cases eq : k=j
        · simpa only [qk,eq] using same
        · have before := hs k kl
          have left : ¬T (opA D k) := fun bad => none ⟨k,kl,eq,_,bad,Or.inl rfl⟩
          have right : ¬T (opB D k) := fun bad => none ⟨k,kl,eq,_,bad,Or.inr rfl⟩
          have a := ih (opA D k) (by omega) (by omega) (Or.inr left)
          have b := ih (opB D k) (by omega) (by omega) (Or.inr right)
          rw [qk,val_gate hs _ k kl,val_gate hs _ k kl,a,b]
  exact diff (agree w bound (Or.inl inner))

def line (w : Nat) : Prop := 13≤w ∧ w<25
def points (i : Fin 25) : Bool := decide (i.val<13)
def added (v : Nat) (i : Fin 25) := points i || decide (i.val=v)
def touch (D : Dag) (j : Nat) : Prop := line (opA D j) ∨ line (opB D j)
theorem earlyTrue {D : Dag} (hs : Strict 25 D) (j : Nat)
    (early : ∀ k<j,¬touch D k) (small : j<D.length) :
    ∀ w<25+j,¬line w → val D points w=true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw off
    by_cases inp : w<25
    · rw [val_input D points _ inp]
      have hh : w<13 := by unfold line at off; omega
      simp [points,hh]
    · let k := w-25
      have wk : w=25+k := by dsimp [k]; omega
      have kj : k<j := by omega
      have kl := kj.trans small
      have before := hs k kl
      have no := early k kj
      have a := ih (opA D k) (by omega) (by omega) (fun bad => no (Or.inl bad))
      have b := ih (opB D k) (by omega) (by omega) (fun bad => no (Or.inr bad))
      rw [wk,val_gate hs _ k kl,a,b]
      cases tag D k <;> rfl
end PEqualNP.Outside.L_meta_9737_aux.FirstReader
namespace PEqualNP.Outside.L_meta_9737_aux.FirstReader
open PEqualNP.Outside.L_meta_971_aux
def Split (D : Dag) : Prop := ∃ v : Nat, line v ∧ ∃ j < D.length, reads D j v ∧
   (tag D j = true ∨ ∃ k < D.length,k ≠ j ∧ reads D k v)

theorem earliest {D : Dag} (live : StrictLive 25 D)
    (flip : ∀ v,line v → val D points (outW 25 D) ≠ val D (added v) (outW 25 D))
    (swap : ∀ u v,line u → line v → u ≠ v → ∃ x y : Fin 25 → Bool,
      (∀ i,i.val ≠ u → i.val ≠ v → x i=y i) ∧
      (∀ i,i.val=u → x i=true) ∧ (∀ i,i.val=v → y i=true) ∧
      val D x (outW 25 D) ≠ val D y (outW 25 D)) : Split D := by
  classical
  have hs := live.1
  have pos := List.length_pos_iff.mpr live.2.2
  have inner : 25 ≤ outW 25 D := by unfold outW; omega
  have bound : outW 25 D < 25+D.length := by unfold outW; omega
  have start : ∃ k, k<D.length ∧ touch D k := by
    have use := live.2.1 13 (by omega)
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < (readers D 13).card from use)
    obtain ⟨small,side⟩ := Finset.mem_filter.mp hk
    refine ⟨k,Finset.mem_range.mp small,?_⟩
    rcases side with a|b
    · exact Or.inl (a.symm ▸ (by unfold line; omega : line 13))
    · exact Or.inr (b.symm ▸ (by unfold line; omega : line 13))
  let j := Nat.find start
  obtain ⟨hj,hit⟩ := Nat.find_spec start
  change j<D.length at hj
  change touch D j at hit
  obtain ⟨ha,hb,diff⟩ := hs j hj
  have before (k : Nat) (hk : k<j) : ¬touch D k := fun hh =>
    Nat.find_min start hk ⟨hk.trans hj,hh⟩
  cases t : tag D j with
  | true =>
    rcases hit with a|b
    · exact ⟨_,a,j,hj,Or.inl rfl,Or.inl t⟩
    · exact ⟨_,b,j,hj,Or.inr rfl,Or.inl t⟩
  | false =>
    have one {v w : Nat} (hv : line v) (off : ¬line w) (hw : w<25+j)
        (read : reads D j v) (other : reads D j w) : Split D := by
      have on := earlyTrue hs j before hj w hw off
      have on' := val_mono hs points (added v) (fun i h => by simp [added,h]) w on
      have same : val D points (25+j)=val D (added v) (25+j) := by
        rw [val_gate hs _ j hj,val_gate hs _ j hj,t]
        rcases other with a|b
        · simp [a,on,on',gop]
        · simp [b,on,on',gop]
      have raw (i : Fin 25) (ne : i.val ≠ v) : points i = added v i := by simp [added,ne]
      obtain ⟨k,hk,ne,z,eq,r⟩ := escape hs points (added v) (fun i=>i=v) raw j same _ inner bound (flip v hv)
      subst z
      exact ⟨v,hv,j,hj,read,Or.inr ⟨k,hk,ne,r⟩⟩
    by_cases a : line (opA D j)
    · by_cases b : line (opB D j)
      · obtain ⟨x,y,raw,left,right,ne⟩ := swap _ _ a b diff
        have ex := (val_input D x _ a.2).trans (left ⟨_,a.2⟩ rfl)
        have ey := (val_input D y _ b.2).trans (right ⟨_,b.2⟩ rfl)
        have same : val D x (25+j)=val D y (25+j) := by
          rw [val_gate hs _ j hj,val_gate hs _ j hj,t,ex,ey]; simp [gop]
        obtain ⟨k,hk,d,z,(u|v),r⟩ := escape hs x y (fun i=>i=opA D j ∨ i=opB D j)
          (fun i h=>raw i (fun e=>h (Or.inl e)) (fun e=>h (Or.inr e))) j same _ inner bound ne
        · subst z; exact ⟨_,a,j,hj,Or.inl rfl,Or.inr ⟨k,hk,d,r⟩⟩
        · subst z; exact ⟨_,b,j,hj,Or.inr rfl,Or.inr ⟨k,hk,d,r⟩⟩
      · exact one a b hb (Or.inl rfl) (Or.inr rfl)
    · exact one (hit.resolve_left a) a ha (Or.inr rfl) (Or.inl rfl)
end PEqualNP.Outside.L_meta_9737_aux.FirstReader
namespace PEqualNP.Outside.L_meta_9737_aux.TwoDelete
open PEqualNP.Outside.L_meta_971_aux PEqualNP.Outside.L_meta_9792.Rebate
def reads (D : Dag) (j w : Nat) : Prop := opA D j = w ∨ opB D j = w
theorem twoFree {m n : Nat} {D : Dag} (live : StrictLive m D)
    (chart : (Fin n → Bool) → Fin m → Bool) (p : Fin m) (off : ∀x,chart x p=false)
    (ins : ∀ i : Fin m, Avail ([] : Dag) (fun x=>chart x i))
    (nonzero : ∃x,val D (chart x) (outW m D)=true)
    (j : Nat) (hj : j<D.length) (use : reads D j p.val)
    (split : tag D j = true ∨ ∃ k < D.length,k≠j ∧ reads D k p.val) :
    ∃ Q : Dag, Strict n Q ∧ Q.length+2≤D.length ∧
      Avail Q (fun x=>val D (chart x) (outW m D)) := by
  classical
  have pos := List.length_pos_iff.mpr live.2.2
  let F : Nat → FunB n := fun w x=>val D (chart x) w
  have e (x) : F p.val x=false := (val_input D (chart x) _ p.isLt).trans (off x)
  have st (k : Nat) (hk : k < D.length) (x) :
      F (m+k) x = gop (tag D k) (F (opA D k) x) (F (opB D k) x) := val_gate live.1 _ k hk
  have cut {k w : Nat} (hk : k<D.length) (s : reads D k w) (zero : ∀x,F w x=false) :
      Cheap F (m+k) := by
    obtain ⟨a,b,-⟩ := live.1 k hk
    rcases s with left|right
    · cases t : tag D k with
      | false => exact Or.inr ⟨_,b,fun x => by rw [st k hk,t,left,zero]; simp⟩
      | true => exact Or.inl ⟨false,fun x => by rw [st k hk,t,left,zero]; simp⟩
    · cases t : tag D k with
      | false => exact Or.inr ⟨_,a,fun x => by rw [st k hk,t,right,zero]; simp⟩
      | true => exact Or.inl ⟨false,fun x => by rw [st k hk,t,right,zero]; simp⟩
  have cj := cut hj use e
  have second : ∃ k < D.length,k≠j ∧ Cheap F (m+k) := by
    rcases split with t|⟨k,hk,ne,r⟩
    · have zero (x) : F (m+j) x=false := by
        rw [st j hj,t]; rcases use with a|b
        · simp [a,e,gop]
        · simp [b,e,gop]
      have inside : m+j < outW m D := by
        have le : m+j ≤ outW m D := by unfold outW; omega
        by_contra! no
        have eq : m+j=outW m D := by omega
        obtain ⟨x,on⟩ := nonzero
        have z := zero x
        change val D (chart x) (m+j)=false at z
        rw [eq,on] at z
        contradiction
      have more := live.2.1 (m+j) (by unfold outW at inside; omega)
      obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < (readers D (m+j)).card from more)
      obtain ⟨lim,r⟩ := Finset.mem_filter.mp hk
      have kl := Finset.mem_range.mp lim
      have ne : k≠j := by
        intro eq; subst k
        obtain ⟨a,b,-⟩ := live.1 j hj
        rcases r with e|e <;> omega
      exact ⟨k,kl,ne,cut kl r zero⟩
    · exact ⟨k,hk,ne,cut hk r e⟩
  obtain ⟨k,hk,ne,ck⟩ := second
  have rs (w : Nat) (hw : w<m) : Avail ([] : Dag) (F w) := by
    rw [show F w = (fun x => chart x ⟨w,hw⟩) from funext (fun x => val_input D _ w hw)]
    exact ins _
  obtain ⟨Q,sq,price,all⟩ := compile F D live.1 rs {j,k} (by
    intro l mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with h|h
    · simpa only [h] using cj
    · simpa only [h] using ck) st D.length le_rfl
  have incl : ({j,k} : Finset Nat) ⊆ Finset.range D.length := by
    intro z h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact Finset.mem_range.mpr hj
    · exact Finset.mem_range.mpr hk
  rw [Finset.inter_eq_right.mpr incl,Finset.card_pair (Ne.symm ne)] at price
  exact ⟨Q,sq,price,all _ (by unfold outW; omega)⟩
end PEqualNP.Outside.L_meta_9737_aux.TwoDelete
namespace PEqualNP.Outside.L_meta_9737_aux.Charts45
open PEqualNP.Outside.L_meta_9792.Rebate PEqualNP.Outside.L_meta_9792.Rebate.ActualCharts
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
def K : List (Term 25) := [(.inr 0,.inr 16),(.inr 0,.inr 22),(.inr 0,.inr 24),(.inr 1,.inr 13),(.inr 1,.inr 17),(.inr 1,.inr 23),(.inr 2,.inr 13),(.inr 2,.inr 14),(.inr 2,.inr 18),(.inr 2,.inr 24),(.inr 3,.inr 14),(.inr 3,.inr 15),(.inr 3,.inr 19),(.inr 4,.inr 13),(.inr 4,.inr 15),(.inr 4,.inr 16),(.inr 4,.inr 20),(.inr 5,.inr 14),(.inr 5,.inr 16),(.inr 5,.inr 17),(.inr 5,.inr 21),(.inr 6,.inr 15),(.inr 6,.inr 17),(.inr 6,.inr 18),(.inr 6,.inr 22),(.inr 7,.inr 16),(.inr 7,.inr 18),(.inr 7,.inr 19),(.inr 7,.inr 23),(.inr 8,.inr 17),(.inr 8,.inr 19),(.inr 8,.inr 20),(.inr 8,.inr 24),(.inr 9,.inr 18),(.inr 9,.inr 20),(.inr 9,.inr 21),(.inr 10,.inr 13),(.inr 10,.inr 19),(.inr 10,.inr 21),(.inr 10,.inr 22),(.inr 11,.inr 14),(.inr 11,.inr 20),(.inr 11,.inr 22),(.inr 11,.inr 23),(.inr 12,.inr 15),(.inr 12,.inr 21),(.inr 12,.inr 23),(.inr 12,.inr 24)]
def maps : Array (Array Nat) := #[#[0,1,2,3,4,5,6,7,8,9,10,11,12,25,13,14,15,16,17,18,19,20,21,22,23],#[9,0,4,1,5,10,6,12,11,3,7,2,8,15,25,16,20,21,14,22,13,18,17,23,19],#[9,0,7,1,4,11,10,8,6,3,5,12,2,15,22,25,19,21,18,16,14,13,20,23,17],#[1,0,7,3,4,10,6,2,11,9,5,8,12,15,18,14,25,21,17,13,19,20,16,23,22],#[0,1,12,3,7,4,10,5,2,9,11,6,8,22,14,18,15,25,20,13,17,19,21,16,23],#[3,0,4,9,5,11,10,2,6,1,7,8,12,15,19,20,13,21,25,17,16,22,18,23,14],#[9,0,5,1,7,6,11,2,10,3,4,8,12,15,16,22,17,21,13,25,18,14,19,23,20],#[3,0,7,9,4,6,11,12,10,1,5,2,8,15,17,19,14,21,22,20,25,16,13,23,18],#[3,0,5,9,7,10,6,8,11,1,4,12,2,15,20,17,18,21,16,19,22,25,14,23,13],#[1,0,5,3,7,11,10,12,6,9,4,2,8,15,13,18,22,21,20,14,17,19,25,23,16],#[0,1,8,3,5,7,11,4,12,9,6,10,2,16,18,13,15,22,19,14,20,17,21,25,23],#[1,0,4,3,5,6,11,8,10,9,7,12,2,15,14,13,16,21,19,18,20,17,22,23,25]]
def deck (r : Fin 12) (v : Fin 25) : Atom 24 :=
  let a := (maps[r.val]!)[v.val]!
  if h : a<24 then .inr ⟨a,h⟩ else .inl false
def idLine (r : Fin 12) : Fin 25 := ⟨13+r.val,by have := r.isLt;omega⟩
theorem pin : ∀ r : Fin 12, deck r (idLine r) = .inl false := by decide +kernel
theorem forward0 : contains (chartList K (deck 0)) mainList = true := by decide +kernel
theorem backward0 : contains mainList (chartList K (deck 0)) = true := by decide +kernel
theorem forward1 : contains (chartList K (deck 1)) mainList = true := by decide +kernel
theorem backward1 : contains mainList (chartList K (deck 1)) = true := by decide +kernel
theorem forward2 : contains (chartList K (deck 2)) mainList = true := by decide +kernel
theorem backward2 : contains mainList (chartList K (deck 2)) = true := by decide +kernel
theorem forward3 : contains (chartList K (deck 3)) mainList = true := by decide +kernel
theorem backward3 : contains mainList (chartList K (deck 3)) = true := by decide +kernel
theorem forward4 : contains (chartList K (deck 4)) mainList = true := by decide +kernel
theorem backward4 : contains mainList (chartList K (deck 4)) = true := by decide +kernel
theorem forward5 : contains (chartList K (deck 5)) mainList = true := by decide +kernel
theorem backward5 : contains mainList (chartList K (deck 5)) = true := by decide +kernel
theorem forward6 : contains (chartList K (deck 6)) mainList = true := by decide +kernel
theorem backward6 : contains mainList (chartList K (deck 6)) = true := by decide +kernel
theorem forward7 : contains (chartList K (deck 7)) mainList = true := by decide +kernel
theorem backward7 : contains mainList (chartList K (deck 7)) = true := by decide +kernel
theorem forward8 : contains (chartList K (deck 8)) mainList = true := by decide +kernel
theorem backward8 : contains mainList (chartList K (deck 8)) = true := by decide +kernel
theorem forward9 : contains (chartList K (deck 9)) mainList = true := by decide +kernel
theorem backward9 : contains mainList (chartList K (deck 9)) = true := by decide +kernel
theorem forward10 : contains (chartList K (deck 10)) mainList = true := by decide +kernel
theorem backward10 : contains mainList (chartList K (deck 10)) = true := by decide +kernel
theorem forward11 : contains (chartList K (deck 11)) mainList = true := by decide +kernel
theorem backward11 : contains mainList (chartList K (deck 11)) = true := by decide +kernel
theorem forward (i : Fin 12) : contains (chartList K (deck i)) mainList = true := by
  fin_cases i <;> first
    | exact forward0
    | exact forward1
    | exact forward2
    | exact forward3
    | exact forward4
    | exact forward5
    | exact forward6
    | exact forward7
    | exact forward8
    | exact forward9
    | exact forward10
    | exact forward11
theorem backward (i : Fin 12) : contains mainList (chartList K (deck i)) = true := by
  fin_cases i <;> first
    | exact backward0
    | exact backward1
    | exact backward2
    | exact backward3
    | exact backward4
    | exact backward5
    | exact backward6
    | exact backward7
    | exact backward8
    | exact backward9
    | exact backward10
    | exact backward11
theorem equalOn (r : Fin 12) (x : Fin 24→Bool) : ev K (plug (deck r) x)=ev mainList x :=
  semanticChart (deck r) (forward r) (backward r) x
def points (i : Fin 25) := decide (i.val<13)
def added (v : Nat) (i : Fin 25) := points i || decide (i.val=v)
theorem flip : ∀ r : Fin 12, ev K points ≠ ev K (added (idLine r).val) := by decide +kernel
def dyad (v p : Nat) (i : Fin 25) := decide (i.val=v ∨ i.val=p)
def witness : Array (Array Nat) := #[#[0,1,1,1,2,1,1,1,1,1,2,1],#[3,0,2,2,2,3,2,2,2,2,2,3],#[3,4,0,3,3,3,4,3,3,3,3,3],#[0,0,0,0,0,0,0,0,0,4,0,4],#[5,1,1,1,0,1,1,1,1,1,5,1],#[6,6,2,2,2,0,2,2,2,2,2,6],#[3,7,7,3,3,3,0,3,3,3,3,3],#[8,4,8,8,4,4,4,0,4,4,4,4],#[5,9,5,9,9,5,5,5,0,5,5,5],#[0,0,0,6,0,0,0,0,0,0,0,6],#[7,1,1,1,7,1,1,1,1,1,0,1],#[0,0,0,2,0,0,0,0,0,2,0,0]]
def pick (u v : Fin 12) := (witness[u.val]!)[v.val]!
theorem swap : ∀ u v : Fin 12,u≠v → ev K (dyad (idLine u).val (pick u v)) ≠
    ev K (dyad (idLine v).val (pick u v)) := by decide +kernel
theorem minorOn : ev mainList (fun _=>true)=true := by decide +kernel
def minorMate (i : Fin 24) : Fin 24 := (#[15,16,13,13,14,13,14,15,16,17,18,13,14,2,3,0,1,2,3,4,5,0,1,0] : Array (Fin 24))[i.val]!
theorem minorSensitive : ∀ i : Fin 24, ev mainList (fun j=>decide (j=i ∨ j=minorMate i)) ≠ ev mainList (fun j=>decide (j=minorMate i ∧ j≠i)) := by decide +kernel
def mainMate (i : Fin 25) : Fin 25 := (#[16,13,13,14,13,14,15,16,17,18,13,14,15,1,2,3,0,1,2,3,4,5,0,1,0] : Array (Fin 25))[i.val]!
theorem mainSensitive : ∀ i : Fin 25, ev K (fun j=>decide (j=i ∨ j=mainMate i)) ≠ ev K (fun j=>decide (j=mainMate i ∧ j≠i)) := by decide +kernel
end PEqualNP.Outside.L_meta_9737_aux.Charts45
namespace PEqualNP.Outside.L_meta_9737_aux.Board45
open PEqualNP.Outside.L_meta_971_aux PEqualNP.Outside.L_meta_9792.Rebate
open PEqualNP.Outside.L_meta_9792.Rebate.ActualCharts
open Charts45
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def slot (v : Nat) (l : FirstReader.line v) : Fin 12 :=
  ⟨v-13,by obtain ⟨a,b⟩ := l; omega⟩
theorem slot_id (v : Nat) (l : FirstReader.line v) : (idLine (slot v l)).val=v := by
  obtain ⟨a,b⟩ := l
  change 13+(v-13)=v
  omega

def MinorHard : Prop := ∀ (Q : Dag), StrictLive 24 Q → (∀x,val Q x (outW 24 Q)=ev mainList x) → 43 ≤ Q.length

theorem dag45 (donor : MinorHard) {D : Dag} (live : StrictLive 25 D) (correct : ∀x,val D x (outW 25 D)=ev K x) :
    45 ≤ D.length := by
  have flipv (v : Nat) (l : FirstReader.line v) :
      val D FirstReader.points (outW 25 D) ≠ val D (FirstReader.added v) (outW 25 D) := by
    rw [correct,correct]
    change ev K Charts45.points ≠ ev K (Charts45.added v)
    simpa only [slot_id] using Charts45.flip (slot v l)
  have swaps (u v : Nat) (a : FirstReader.line u) (b : FirstReader.line v) (ne : u≠v) :
      ∃ x y : Fin 25→Bool,(∀i,i.val≠u → i.val≠v → x i=y i) ∧
      (∀i,i.val=u → x i=true) ∧ (∀i,i.val=v → y i=true) ∧
      val D x (outW 25 D) ≠ val D y (outW 25 D) := by
    let i := slot u a
    let j := slot v b
    have si : (idLine i).val=u := slot_id _ _
    have sj : (idLine j).val=v := slot_id _ _
    have diff : i≠j := by intro eq; apply ne; rw [←si,←sj,eq]
    let p := pick i j
    refine ⟨dyad u p,dyad v p,?_,?_,?_,?_⟩
    · intro z du dv; simp [dyad,du,dv]
    · intro z eq; simp [dyad,eq]
    · intro z eq; simp [dyad,eq]
    · rw [correct,correct]; simpa only [si,sj] using Charts45.swap i j diff
  obtain ⟨v,l,j,hj,use,split⟩ := FirstReader.earliest live flipv swaps
  let r := slot v l
  have vr : (idLine r).val=v := slot_id _ _
  have chart (x) : val D (plug (deck r) x) (outW 25 D)=ev mainList x :=
    (correct _).trans (equalOn r x)
  have on : ∃x,val D (plug (deck r) x) (outW 25 D)=true :=
    ⟨fun _=>true,(chart _).trans minorOn⟩
  have ruse : TwoDelete.reads D j (idLine r).val := by simpa only [vr,FirstReader.reads,TwoDelete.reads] using use
  have rs : tag D j=true ∨ ∃ k<D.length,k≠j ∧ TwoDelete.reads D k (idLine r).val := by simpa only [vr,FirstReader.reads,TwoDelete.reads] using split
  obtain ⟨Q,sq,price,avail⟩ := TwoDelete.twoFree live (plug (deck r)) (idLine r)
    (fun x=>by simp [plug,pin,evalAtom]) (plugRaw (deck r)) on j hj ruse rs
  have fixed : (fun x=>val D (plug (deck r) x) (outW 25 D))=ev mainList := funext chart
  rw [fixed] at avail
  have ad := termGood mainList (by decide) minorMate minorSensitive
  obtain ⟨R,lr,len,sem⟩ := realize (n:=24) (by decide) sq (ev mainList) ad.2 avail
  have := donor R lr sem
  omega

theorem physical45 (donor : MinorHard) (C : Circuit) (hm : Monotone2 C)
    (correct : ∀ x : Fin 25→Bool,C.eval (List.ofFn x)=ev K x) : 45 ≤ C.size := by
  have ad : Essential (ev K) := (termGood K (by decide) mainMate mainSensitive).2
  have ht : ev K (fun _=>true)=true := by decide +kernel
  have hf : ev K (fun _=>false)=false := by decide +kernel
  have solo : ∀ i : Fin 25, ev K (fun k=>decide (k=i))=false := by decide +kernel
  obtain ⟨D,ld,n,eq⟩ := normalize_strictLive (n:=25) C hm
    (by intro b; cases b with
        | false => exact ⟨fun _=>true,by rw [correct,ht]; decide⟩
        | true => exact ⟨fun _=>false,by rw [correct,hf]; decide⟩)
    (by intro i; exact ⟨fun k=>decide (k=i),by rw [correct,solo]; simp⟩)
    (by intro i; obtain ⟨x,y,agree,ne⟩ := ad i
        exact ⟨x,y,agree,by rw [correct x,correct y]; exact ne⟩)
  exact (dag45 donor ld (fun x=>(eq x).trans (correct x))).trans n
end PEqualNP.Outside.L_meta_9737_aux.Board45
namespace PEqualNP.Outside.L_meta_9737_aux.Board45
open PEqualNP.Outside.L_meta_9792.Rebate Charts45
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def listed : List (Nat × Nat) := [(0, 16), (0, 22), (0, 24), (1, 13), (1, 17), (1, 23), (2, 13), (2, 14), (2, 18), (2, 24), (3, 14), (3, 15), (3, 19), (4, 13), (4, 15), (4, 16), (4, 20), (5, 14), (5, 16), (5, 17), (5, 21), (6, 15), (6, 17), (6, 18), (6, 22), (7, 16), (7, 18), (7, 19), (7, 23), (8, 17), (8, 19), (8, 20), (8, 24), (9, 18), (9, 20), (9, 21), (10, 13), (10, 19), (10, 21), (10, 22), (11, 14), (11, 20), (11, 22), (11, 23), (12, 15), (12, 21), (12, 23), (12, 24)]
def pairs25 : List (Fin 25 × Fin 25) := [(0, 16), (0, 22), (0, 24), (1, 13), (1, 17), (1, 23), (2, 13), (2, 14), (2, 18), (2, 24), (3, 14), (3, 15), (3, 19), (4, 13), (4, 15), (4, 16), (4, 20), (5, 14), (5, 16), (5, 17), (5, 21), (6, 15), (6, 17), (6, 18), (6, 22), (7, 16), (7, 18), (7, 19), (7, 23), (8, 17), (8, 19), (8, 20), (8, 24), (9, 18), (9, 20), (9, 21), (10, 13), (10, 19), (10, 21), (10, 22), (11, 14), (11, 20), (11, 22), (11, 23), (12, 15), (12, 21), (12, 23), (12, 24)]
theorem pairsNat : pairs25.map (fun t=>(t.1.val,t.2.val))=listed := rfl
theorem terms25 : pairs25.map (fun t=>((.inr t.1,.inr t.2) : Term 25)) = K := rfl
theorem postedEdges (x : Fin 25→Bool) : ev K x=true ↔
    ∃u v : Fin 25,(u.val,v.val)∈listed ∧ x u=true ∧ x v=true := by
  rw [←terms25,ev,List.any_eq_true]
  constructor
  · rintro ⟨t,m,on⟩
    obtain ⟨⟨u,v⟩,mem,rfl⟩ := List.mem_map.mp m
    rw [←pairsNat]
    refine ⟨u,v,List.mem_map.mpr ⟨_,mem,rfl⟩,?_⟩
    exact Bool.and_eq_true_iff.mp on
  · rintro ⟨u,v,m,hu,hv⟩
    rw [←pairsNat] at m
    obtain ⟨⟨a,b⟩,mem,eq⟩ := List.mem_map.mp m
    have ea : a=u := Fin.ext (congrArg Prod.fst eq)
    have eb : b=v := Fin.ext (congrArg Prod.snd eq)
    subst u; subst v
    refine ⟨(.inr a,.inr b),List.mem_map.mpr ⟨_,mem,rfl⟩,?_⟩
    change (x a && x b) = true
    simp [hu,hv]
theorem official45 (C : Circuit) (hm : Monotone2 C) (correct : ∀ x : Fin 25 → Bool,
    C.eval (List.ofFn x)=true ↔ ∃u v : Fin 25,(u.val,v.val)∈listed ∧ x u=true ∧ x v=true) :
    45≤C.size :=
  physical45 (fun Q lq eq => ActualFloor9792.dagFloor lq (by
    rw [ActualFloor9792.same]
    intro x; rw [eq x]; exact PEqualNP.Outside.L_meta_9792.Rebate.ActualCharts.mainListAgree x)) C hm (fun x=>Bool.eq_iff_iff.mpr ((correct x).trans (postedEdges x).symm))
end PEqualNP.Outside.L_meta_9737_aux.Board45
