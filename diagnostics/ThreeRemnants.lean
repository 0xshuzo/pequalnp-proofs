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

namespace PEqualNP.Outside.L_meta_9743_aux.PairSurplus
open Finset
variable {V : Type} [DecidableEq V]
abbrev Bank (V : Type) := Finset (Finset V)
def Recipe (D : Bank V) (q : Finset V) := ∃ a b : Finset V,
  a ≠ q ∧ b ≠ q ∧ (2 ≤ a.card → a∈D) ∧ (2 ≤ b.card → b∈D) ∧
  (q=a∪b ∨ q=a∩b)

theorem privateUnder {D Q : Bank V} {q : Finset V} (mem : q∈Q) (big : 3≤q.card)
    (thin : ∀ x∈Q,∀ y∈Q,x≠y → (x∩y).card≤1)
    (one : (D \ Q).card≤1) (gener : Recipe D q) :
    ∃ a∈D \ Q,2≤a.card ∧ a⊆q := by
  classical
  obtain ⟨a,b,na,nb,pa,pb,h|h⟩ := gener
  · have work {r : Finset V} (ne : r≠q) (small : r⊆q) (br : 2≤r.card) (here : r∈D) :
        ∃ v∈D \ Q,2≤v.card ∧ v⊆q := by
      have off : r∉Q := by
        intro inQ
        have z := thin r inQ q mem ne
        rw [Finset.inter_eq_left.mpr small] at z
        omega
      exact ⟨r,Finset.mem_sdiff.mpr ⟨here,off⟩,br,small⟩
    have sa : a⊆q := h ▸ Finset.subset_union_left
    have sb : b⊆q := h ▸ Finset.subset_union_right
    have bound := Finset.card_union_le a b
    rw [←h] at bound
    by_cases ba : 2≤a.card
    · exact work na sa ba (pa ba)
    · have bb : 2≤b.card := by omega
      exact work nb sb bb (pb bb)
  · have work {r : Finset V} (ne : r≠q) (small : q⊆r) (p : 2≤r.card → r∈D) : r∈D \ Q := by
      have size := Finset.card_le_card small
      refine Finset.mem_sdiff.mpr ⟨p (by omega),?_⟩
      intro inQ
      have z := thin q mem r inQ (Ne.symm ne)
      rw [Finset.inter_eq_left.mpr small] at z
      omega
    have sa : q⊆a := h ▸ Finset.inter_subset_left
    have sb : q⊆b := h ▸ Finset.inter_subset_right
    have eq := Finset.card_le_one.mp one a (work na sa pa) b (work nb sb pb)
    subst b
    exact False.elim (na (by simpa using h.symm))

theorem twoExtra {D Q : Bank V} (incl : Q⊆D) (thin : ∀ x∈Q,∀ y∈Q,x≠y → (x∩y).card≤1)
    (construct : ∀q∈Q,Recipe D q) {x y : Finset V} (hx : x∈Q) (hy : y∈Q)
    (ne : x≠y) (bx : 3≤x.card) (byy : 3≤y.card) : Q.card+2 ≤ D.card := by
  classical
  by_contra! bad
  have one : (D \ Q).card≤1 := by
    have z := Finset.card_sdiff_of_subset incl
    have z2 := Finset.card_le_card incl
    omega
  obtain ⟨a,ha,ab,ax⟩ := privateUnder hx bx thin one (construct _ hx)
  obtain ⟨b,hb,_,by'⟩ := privateUnder hy byy thin one (construct _ hy)
  have eq := Finset.card_le_one.mp one a ha b hb
  subst b
  have sub : a⊆x∩y := Finset.subset_inter ax by'
  have small := Finset.card_le_card sub
  have limit := thin x hx y hy ne
  omega
end PEqualNP.Outside.L_meta_9743_aux.PairSurplus
namespace PEqualNP.Outside.L_meta_9743_aux.PhysicalMasks
open PEqualNP.Outside.L_meta_971_aux PEqualNP.Outside.L_meta_9743_aux.PairSurplus
variable {n : Nat} {D : Dag}
def signals (D : Dag) (T : Finset (Fin n)) :=
  (merges n D (carrierT n D T)).image (fun j=>supp n D (n+j) ∩ T)
theorem present (hs : Strict n D) (T : Finset (Fin n)) (w : Nat) (large : 2 ≤ (supp n D w ∩ T).card) :
    supp n D w ∩ T ∈ signals D T := by
  obtain ⟨j,m,e⟩ := k4_mask_gate hs T w large
  exact Finset.mem_image.mpr ⟨j,m,e⟩
theorem recipe (hs : Strict n D) (T : Finset (Fin n)) {q : Finset (Fin n)} (big : 2≤q.card)
    (w : Nat) (atW : supp n D w ∩ T=q) : Recipe (signals D T) q := by
  classical
  obtain ⟨j,hj,-,here,-,first,cases⟩ := sem_first_mask hs T q big w atW
  have ab := hs j hj
  refine ⟨_,_,first _ ab.1,first _ ab.2.1,present hs T _,present hs T _,?_⟩
  rcases cases with ⟨andOp,-,-⟩|⟨orOp,-,-,e,-,-⟩
  · apply Or.inr
    rw [←here,sem_supp_and hs hj andOp]
    ext x
    simp only [Finset.mem_inter]
    tauto
  · exact Or.inl e.symm

theorem price (hs : Strict n D) (T : Finset (Fin n)) (Q : Finset (Finset (Fin n)))
    (seen : ∀ q∈Q,∃w,supp n D w∩T=q) (large : ∀q∈Q,2≤q.card)
    (thin : ∀ x∈Q,∀ y∈Q,x≠y → (x∩y).card≤1)
    {a b : Finset (Fin n)} (ha : a∈Q) (hb : b∈Q) (ne : a≠b)
    (ba : 3≤a.card) (bb : 3≤b.card) : Q.card+2 ≤ (merges n D (carrierT n D T)).card := by
  classical
  have inc : Q⊆signals D T := by
    intro q mem
    obtain ⟨w,eq⟩ := seen q mem
    rw [←eq]
    exact present hs T w (eq.symm ▸ large q mem)
  have cons (q) (mem : q∈Q) : Recipe (signals D T) q := by
    obtain ⟨w,eq⟩ := seen q mem
    exact recipe hs T (large _ mem) w eq
  exact (twoExtra inc thin cons ha hb ne ba bb).trans Finset.card_image_le
end PEqualNP.Outside.L_meta_9743_aux.PhysicalMasks

namespace PEqualNP.Outside.L_meta_9743_aux.Exception78
open PEqualNP.Outside.L_meta_971_aux PEqualNP.Outside.L_meta_9792.GeneralPanel
abbrev V := Fin 42
def nbrs : Array Nat := #[2474236706816,550433193984,1100866387968,2201732775936,5421137920,10842275840,21684551680,43369103360,86738206720,173476413440,346952826880,693905653760,1387811307520,2775622615040,1153200816128,2306401632256,214758850560,429517701120,859035402240,1718070804480,3436141608960,81938,163878,327756,655512,1311024,524897,1049794,2437,4874,9748,19496,38992,77984,155968,311936,623872,1247744,398337,796674,1593348,1089545]
def adj (i j : V) : Prop := nbrs[i.val]!.testBit j.val=true
instance (i j : V) : Decidable (adj i j) := by unfold adj;infer_instance
theorem regular : sem_Gr adj := by unfold sem_Gr;decide +kernel
theorem witnessed {D : Dag} (live : StrictLive 42 D) (sem : sem_Comp 42 adj D)
    (zero : Bzero 42 D=0) {Z T : Finset V} (stable : ∀a∈T,∀b∈T,¬adj a b)
    (inc : Z⊆ineligSet 42 D) :
    ∀q∈masks adj T Z,∃w,supp 42 D w∩T=q := by
  classical
  intro q mem
  obtain ⟨p,_⟩ := Finset.mem_filter.mp mem
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp p
  obtain ⟨j,s,_,_,_,eq⟩ := sem_exact_nbhd regular live.1 sem T stable
    (sem_noempty_chain_out regular live sem zero (inc hi))
  refine ⟨src D (j,s),?_⟩
  ext a
  simp only [Finset.mem_inter,mask,Finset.mem_filter]
  constructor
  · rintro ⟨h,k⟩;exact ⟨k,(eq _ k).mp h⟩
  · rintro ⟨k,h⟩;exact ⟨(eq _ k).mpr h,k⟩
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace E75
def z : Finset V := ({9,12,13,15,17,19,21,23,25,27,28,31} : Finset V)
def t : Finset V := ({1,2,3,4,5,7,8} : Finset V)
def h : Finset V := ({1,2,3,4,5,7,8} : Finset V)
def u : Finset V := ({9,12,13,15,17,19} : Finset V)
def A (i : V) := if i.val=1 then ({0,2,3,4,5,6,7,8,9,10,12,14,15,16,17,20,39} : Finset V) else if i.val=2 then ({0,1,3,4,5,6,7,8,9,10,11,13,15,16,17,18,40} : Finset V) else if i.val=3 then ({1,2,4,5,6,7,8,9,10,11,12,14,16,17,18,19,41} : Finset V) else if i.val=4 then ({0,1,2,3,5,7,8,9,10,13,14,16,17,18,19,20,32} : Finset V) else if i.val=5 then ({1,2,3,4,7,8,10,11,12,13,14,15,16,17,18,20,26} : Finset V) else if i.val=7 then ({0,1,2,3,4,5,6,8,10,11,12,13,16,17,19,20,35} : Finset V) else if i.val=8 then ({0,1,2,3,4,5,7,9,10,11,12,15,16,18,19,20,34} : Finset V) else ∅
def Q : Finset (Finset V) := {({2,3} : Finset V),({1,4} : Finset V),({3,5} : Finset V),({1,7} : Finset V),({4,5,8} : Finset V),({2,7,8} : Finset V)}
theorem MQ : masks adj t z = Q := by decide +kernel
theorem okData : Data adj z t u h A := dataBit_ok (by decide +kernel)
theorem price {D : Dag} (live : StrictLive 42 D) (sem : sem_Comp 42 adj D) (zero : Bzero 42 D=0)
    (exactI : ineligSet 42 D=z) : 78≤D.length := by
  have cut := charge regular live sem (show ineligSet 42 D⊆z from exactI.le) okData
  have obs := witnessed live sem zero (T:=t) (Z:=z) (by decide +kernel) exactI.ge
  rw [MQ] at obs
  have c := PhysicalMasks.price live.1 t Q obs (by decide +kernel) (by decide +kernel)
    (a:=({2,7,8} : Finset V)) (b:=({4,5,8} : Finset V)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have nums : 78+u.card+2*t.card ≤ 83+h.card+(Q.card+2) := by decide +kernel
  omega
end E75
namespace E79
def z : Finset V := ({10,13,14,16,18,20,22,24,26,28,29,32} : Finset V)
def t : Finset V := ({0,1,2,3,4,6,7} : Finset V)
def h : Finset V := ({0,1,2,3,4,6,7} : Finset V)
def u : Finset V := ({10,13,14,16,18,20} : Finset V)
def A (i : V) := if i.val=0 then ({1,2,3,4,5,6,7,8,9,11,13,14,15,16,19,20,38} : Finset V) else if i.val=1 then ({0,2,3,4,5,6,7,8,9,10,12,14,15,16,17,20,39} : Finset V) else if i.val=2 then ({0,1,3,4,5,6,7,8,9,10,11,13,15,16,17,18,40} : Finset V) else if i.val=3 then ({0,1,2,4,6,7,8,9,12,13,15,16,17,18,19,20,31} : Finset V) else if i.val=4 then ({0,1,2,3,6,7,9,10,11,12,13,14,15,16,17,19,25} : Finset V) else if i.val=6 then ({0,1,2,3,4,5,7,9,10,11,12,15,16,18,19,20,34} : Finset V) else if i.val=7 then ({0,1,2,3,4,6,8,9,10,11,14,15,17,18,19,20,33} : Finset V) else ∅
def Q : Finset (Finset V) := {({1,2} : Finset V),({1,3} : Finset V),({0,6} : Finset V),({4,6} : Finset V),({0,2,7} : Finset V),({3,4,7} : Finset V)}
theorem MQ : masks adj t z = Q := by decide +kernel
theorem okData : Data adj z t u h A := dataBit_ok (by decide +kernel)
theorem price {D : Dag} (live : StrictLive 42 D) (sem : sem_Comp 42 adj D) (zero : Bzero 42 D=0)
    (exactI : ineligSet 42 D=z) : 78≤D.length := by
  have cut := charge regular live sem (show ineligSet 42 D⊆z from exactI.le) okData
  have obs := witnessed live sem zero (T:=t) (Z:=z) (by decide +kernel) exactI.ge
  rw [MQ] at obs
  have c := PhysicalMasks.price live.1 t Q obs (by decide +kernel) (by decide +kernel)
    (a:=({0,2,7} : Finset V)) (b:=({3,4,7} : Finset V)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have nums : 78+u.card+2*t.card ≤ 83+h.card+(Q.card+2) := by decide +kernel
  omega
end E79
namespace E88
def z : Finset V := ({0,11,14,15,17,19,23,25,27,29,30,33} : Finset V)
def t : Finset V := ({1,2,3,4,5,7,8} : Finset V)
def h : Finset V := ({1,2,3,4,5,7,8} : Finset V)
def u : Finset V := ({0,11,14,15,17,19} : Finset V)
def A (i : V) := if i.val=1 then ({0,2,3,4,5,6,7,8,9,10,12,14,15,16,17,20,39} : Finset V) else if i.val=2 then ({0,1,3,4,5,6,7,8,9,10,11,13,15,16,17,18,40} : Finset V) else if i.val=3 then ({1,2,4,5,6,7,8,9,10,11,12,14,16,17,18,19,41} : Finset V) else if i.val=4 then ({0,1,2,3,5,7,8,9,10,13,14,16,17,18,19,20,32} : Finset V) else if i.val=5 then ({1,2,3,4,7,8,10,11,12,13,14,15,16,17,18,20,26} : Finset V) else if i.val=7 then ({0,1,2,3,4,5,6,8,10,11,12,13,16,17,19,20,35} : Finset V) else if i.val=8 then ({0,1,2,3,4,5,7,9,10,11,12,15,16,18,19,20,34} : Finset V) else ∅
def Q : Finset (Finset V) := {({2,3} : Finset V),({2,4} : Finset V),({1,7} : Finset V),({5,7} : Finset V),({1,3,8} : Finset V),({4,5,8} : Finset V)}
theorem MQ : masks adj t z = Q := by decide +kernel
theorem okData : Data adj z t u h A := dataBit_ok (by decide +kernel)
theorem price {D : Dag} (live : StrictLive 42 D) (sem : sem_Comp 42 adj D) (zero : Bzero 42 D=0)
    (exactI : ineligSet 42 D=z) : 78≤D.length := by
  have cut := charge regular live sem (show ineligSet 42 D⊆z from exactI.le) okData
  have obs := witnessed live sem zero (T:=t) (Z:=z) (by decide +kernel) exactI.ge
  rw [MQ] at obs
  have c := PhysicalMasks.price live.1 t Q obs (by decide +kernel) (by decide +kernel)
    (a:=({1,3,8} : Finset V)) (b:=({4,5,8} : Finset V)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have nums : 78+u.card+2*t.card ≤ 83+h.card+(Q.card+2) := by decide +kernel
  omega
end E88
end PEqualNP.Outside.L_meta_9743_aux.Exception78
