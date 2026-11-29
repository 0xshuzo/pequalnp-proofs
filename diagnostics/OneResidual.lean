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

namespace Level5
theorem g0 : Good adj 5 (mems 3818) := by
  have datum : Data adj (mems 3818) (mems 40960) (mems 1664) (mems 40960) (fun i : V => if i.val=13 then mems 312452 else if i.val=15 then mems 29568 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g1 : Good adj 5 (mems 3834) := by
  have datum : Data adj (mems 3834) (mems 20480) (mems 2720) (mems 20480) (fun i : V => if i.val=12 then mems 182788 else if i.val=14 then mems 45697 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3834).erase 4=mems 3818 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g0)
theorem g2 : Good adj 5 (mems 4090) := by
  have datum : Data adj (mems 4090) (mems 425984) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4090).erase 8=mems 3834 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (eq.symm ▸ g1)
theorem g3 : Good adj 5 (mems 4094) := by
  have datum : Data adj (mems 4094) (mems 77824) (mems 256) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4094).erase 2=mems 4090 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g2)
theorem g4 : Good adj 5 (mems 3569) := by
  have datum : Data adj (mems 3569) (mems 49152) (mems 3200) (mems 49152) (fun i : V => if i.val=14 then mems 563336 else if i.val=15 then mems 156162 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g5 : Good adj 5 (mems 3573) := by
  have datum : Data adj (mems 3573) (mems 12288) (mems 449) (mems 12288) (fun i : V => if i.val=12 then mems 156162 else if i.val=13 then mems 299145 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3573).erase 2=mems 3569 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g4)
theorem g6 : Good adj 5 (mems 4085) := by
  have datum : Data adj (mems 4085) (mems 851968) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4085).erase 9=mems 3573 := by decide +kernel
  exact .pivot _ _ _ _ _ 9 datum (by decide +kernel) (eq.symm ▸ g5)
theorem g7 : Good adj 5 (mems 4093) := by
  have datum : Data adj (mems 4093) (mems 155648) (mems 512) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4093).erase 3=mems 4085 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g6)
theorem g8 : Good adj 5 (mems 3770) := by
  have datum : Data adj (mems 3770) (mems 135168) (mems 2592) (mems 135168) (fun i : V => if i.val=12 then mems 182788 else if i.val=17 then mems 78081 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g9 : Good adj 5 (mems 3771) := by
  have datum : Data adj (mems 3771) (mems 1572864) (mems 24) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3771).erase 0=mems 3770 := by decide +kernel
  exact .pivot _ _ _ _ _ 0 datum (by decide +kernel) (eq.symm ▸ g8)
theorem g10 : Good adj 5 (mems 4027) := by
  have datum : Data adj (mems 4027) (mems 425984) (mems 1) (mems 32768) (fun i : V => if i.val=15 then mems 405569 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4027).erase 8=mems 3771 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (eq.symm ▸ g9)
theorem g11 : Good adj 5 (mems 4091) := by
  have datum : Data adj (mems 4091) (mems 114688) (mems 3072) (mems 65536) (fun i : V => if i.val=16 then mems 706564 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4091).erase 6=mems 4027 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g10)
theorem g12 : Good adj 5 (mems 4087) := by
  have datum : Data adj (mems 4087) (mems 1085440) (mems 512) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4087).erase 1=mems 4085 := by decide +kernel
  exact .pivot _ _ _ _ _ 1 datum (by decide +kernel) (eq.symm ▸ g6)
theorem g13 : Good adj 5 (mems 3915) := by
  have datum : Data adj (mems 3915) (mems 49152) (mems 3584) (mems 49152) (fun i : V => if i.val=14 then mems 565392 else if i.val=15 then mems 154144 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g14 : Good adj 5 (mems 3919) := by
  have datum : Data adj (mems 3919) (mems 12288) (mems 833) (mems 12288) (fun i : V => if i.val=12 then mems 172561 else if i.val=13 then mems 282784 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3919).erase 2=mems 3915 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g13)
theorem g15 : Good adj 5 (mems 4047) := by
  have datum : Data adj (mems 4047) (mems 1245184) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4047).erase 7=mems 3919 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 datum (by decide +kernel) (eq.symm ▸ g14)
theorem g16 : Good adj 5 (mems 4079) := by
  have datum : Data adj (mems 4079) (mems 565248) (mems 128) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4079).erase 5=mems 4047 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (eq.symm ▸ g15)
theorem g17 : Good adj 5 (mems 4063) := by
  have datum : Data adj (mems 4063) (mems 282624) (mems 128) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4063).erase 4=mems 4047 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g15)
theorem g18 : Good adj 5 (mems 4031) := by
  have datum : Data adj (mems 4031) (mems 77824) (mems 257) (mems 65536) (fun i : V => if i.val=16 then mems 405569 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 4031).erase 2=mems 4027 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g10)
theorem g19 : Good adj 5 (mems 3387) := by
  have datum : Data adj (mems 3387) (mems 20480) (mems 2336) (mems 20480) (fun i : V => if i.val=12 then mems 182788 else if i.val=14 then mems 537024 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g20 : Good adj 5 (mems 3899) := by
  have datum : Data adj (mems 3899) (mems 786432) (mems 10) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3899).erase 9=mems 3387 := by decide +kernel
  exact .pivot _ _ _ _ _ 9 datum (by decide +kernel) (eq.symm ▸ g19)
theorem g21 : Good adj 5 (mems 3963) := by
  have datum : Data adj (mems 3963) (mems 114688) (mems 3072) (mems 65536) (fun i : V => if i.val=16 then mems 312452 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3963).erase 6=mems 3899 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g20)
theorem g22 : Good adj 5 (mems 3967) := by
  have datum : Data adj (mems 3967) (mems 77824) (mems 257) (mems 65536) (fun i : V => if i.val=16 then mems 307329 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3967).erase 2=mems 3963 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g21)
theorem g23 : Good adj 5 (mems 3835) := by
  have datum : Data adj (mems 3835) (mems 1589248) (mems 0) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3835).erase 0=mems 3834 := by decide +kernel
  exact .pivot _ _ _ _ _ 0 datum (by decide +kernel) (eq.symm ▸ g1)
theorem g24 : Good adj 5 (mems 3839) := by
  have datum : Data adj (mems 3839) (mems 77824) (mems 1) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3839).erase 2=mems 3835 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g23)
theorem g25 : Good adj 5 (mems 3515) := by
  have datum : Data adj (mems 3515) (mems 1179648) (mems 48) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3515).erase 7=mems 3387 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 datum (by decide +kernel) (eq.symm ▸ g19)
theorem g26 : Good adj 5 (mems 3579) := by
  have datum : Data adj (mems 3579) (mems 114688) (mems 3072) (mems 65536) (fun i : V => if i.val=16 then mems 182788 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3579).erase 6=mems 3515 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g25)
theorem g27 : Good adj 5 (mems 3583) := by
  have datum : Data adj (mems 3583) (mems 77824) (mems 257) (mems 65536) (fun i : V => if i.val=16 then mems 176641 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3583).erase 2=mems 3579 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 datum (by decide +kernel) (eq.symm ▸ g26)
theorem g28 : Good adj 5 (mems 951) := by
  have datum : Data adj (mems 951) (mems 36864) (mems 641) (mems 36864) (fun i : V => if i.val=12 then mems 59008 else if i.val=15 then mems 143937 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g29 : Good adj 5 (mems 2999) := by
  have datum : Data adj (mems 2999) (mems 1310720) (mems 36) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2999).erase 11=mems 951 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 datum (by decide +kernel) (eq.symm ▸ g28)
theorem g30 : Good adj 5 (mems 3063) := by
  have datum : Data adj (mems 3063) (mems 114688) (mems 2048) (mems 16384) (fun i : V => if i.val=14 then mems 628744 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3063).erase 6=mems 2999 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g29)
theorem g31 : Good adj 5 (mems 3071) := by
  have datum : Data adj (mems 3071) (mems 155648) (mems 514) (mems 131072) (fun i : V => if i.val=17 then mems 353282 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 3071).erase 3=mems 3063 := by decide +kernel
  exact .pivot _ _ _ _ _ 3 datum (by decide +kernel) (eq.symm ▸ g30)
theorem g32 : Good adj 5 (mems 943) := by
  have datum : Data adj (mems 943) (mems 40960) (mems 641) (mems 40960) (fun i : V => if i.val=13 then mems 55936 else if i.val=15 then mems 143937 else ∅) := dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem g33 : Good adj 5 (mems 1967) := by
  have datum : Data adj (mems 1967) (mems 655360) (mems 6) (mems 0) (fun i : V => ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 1967).erase 10=mems 943 := by decide +kernel
  exact .pivot _ _ _ _ _ 10 datum (by decide +kernel) (eq.symm ▸ g32)
theorem g34 : Good adj 5 (mems 2031) := by
  have datum : Data adj (mems 2031) (mems 114688) (mems 1024) (mems 16384) (fun i : V => if i.val=14 then mems 755728 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2031).erase 6=mems 1967 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (eq.symm ▸ g33)
theorem g35 : Good adj 5 (mems 2047) := by
  have datum : Data adj (mems 2047) (mems 282624) (mems 160) (mems 262144) (fun i : V => if i.val=18 then mems 219168 else ∅) := dataBit_ok (by decide +kernel)
  have eq : (mems 2047).erase 4=mems 2031 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (eq.symm ▸ g34)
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
end Level5
end Minor21
end PEqualNP.Outside.L_meta_9792.GeneralPanel
