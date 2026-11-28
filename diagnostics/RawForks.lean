import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9753.RawForks
abbrev I := Fin 14
abbrev Input := I → Bool
def edges : List (I × I) := [(0, 7), (0, 8), (0, 10), (1, 7), (1, 9), (1, 13), (2, 8), (2, 12), (2, 13), (3, 7), (3, 11), (3, 12), (4, 10), (4, 11), (4, 13), (5, 9), (5, 10), (5, 12), (6, 8), (6, 9), (6, 11)]
def graph (x : Input) : Bool := edges.any fun e => x e.1 && x e.2
def Edge (w z : I) : Prop := (w,z)∈edges ∨ (z,w)∈edges
instance (w z : I) : Decidable (Edge w z) := inferInstanceAs (Decidable ((w,z)∈edges ∨ (z,w)∈edges))
def put (v : I) (b : Bool) (x : Input) : Input := fun i => if i=v then b else x i
def port (x : Input) (v w : I) : Bool := x v || x w
def saturate (v w z : I) (x : Input) : Input := put v (port x v w && port x v z) x
def samples (w z t : I) : Input := fun i => decide (i=w ∨ i=z ∨ i=t)
def labels : I → Nat := ![47481385324630979237288208372683259904033397162854829299928149136300917874889527030794293009666933743179813231347205021923729565140388410058043975438362161800928936301203054394292714879735321022301528812220295146664071692075185846878208, 47481385324636775525938456989093416081476149266512009601414817347904701646467142193848408518289076445612294225764090778779175642752767760144852845939052356267527173231430813119396674511121582034661437271301181290335597942174368723998985, 54264440465758424896267472770641637592319463047535240293437893366283414087889065672087164258613197675774968203000972329647338032514007888873095387618938654686036866466699231237574484604540339892347416954611717254374902707772637480538316, 47481385324584726124665505832410635061322663798226093459064627637792722563448293371587981379407579349789652703236503506243661166178896426594757526932235840445975166099546289266926717949731830224244581542970912141671344362561442072497083, 67830550465230891672032521022036481054011754673370428623704636989866879497600945462260067919856945251949855540659702766101017981636827209238793954048066483982296590643867147815744731463668624951964921959071739576345705555940349188299707, 61047495427739440679360592845198436557774388271757799726734041949494547778537446831520369575182266785302412744829599962492154777198076415327722455593932108349293700947001843218408702093779510577796949421443099308595056853965172749474249, 54264440181483867626669455235446166901714594243982638945625040502207698016079638340734734729343937771163705531127498339824092450631087156655937179366674378870397991103703514011713105960000363507266678678247186725005851227168327639603641, 4675747848296275759910394395934839779537118197417855878779163007715821035073432382049882513606088612425132422238447622886534549395391316601162256431743408759158640356920762043628729178932921230857520289748592714133977098594551857152, 9317382750228522356802759800559685978670971215634914009082606011420532147996327584175852949904824913625715437353931347162833968171570981309053202070538316504125012142833940292294631042481602266855691536821634495815848588488059387904, 34313787219692585104327883887458855327807837323682041914575430153809313766746770913862971803688277009508307351208699819767928531832020203225096748387847062242259908630583045257464126618220676229633174488054721860455871892223342154944785, 32217782677138735584169528541449736044190172962707882338620451094425307218864514916615645654272528254337346861245289025691810481328753549959931186885083717028287695377351122220189932974803373734236226220583592298708359708202237952, 21466979302679810925807114656248919355118807185266179314377672898486228103336673448403924548300107737221924734269662494239000115131579390326510792453541021381629708208016628678572007856791027097048026322570678636154087054252829794579251, 19206512581257240786427188351999368469296366668392662347378471367905813956881784826554861408638068616813777597281926102041460498794272795708419518828453776269100419819295062454008379946173247446077395988354800965147642695115846669443618, 5887417958122860063820731038097678229655805745541762367692241473646268368029766273082886626039750006307796203779763660097837692337788641318541965756003242338868096903614364752303267332919788135072468560055135166861585]
def pick (v w z : I) : I := ⟨((labels v >>> (4*(14*w.val+z.val))) % 16) % 14, Nat.mod_lt _ (by decide)⟩
def obstruction (v w z : I) : Prop :=
  v ≠ w → v ≠ z → ¬Edge w z →
  let x := samples w z (pick v w z)
  x v=false ∧ graph x=false ∧ graph (saturate v w z x)=true
instance (v w z : I) : Decidable (obstruction v w z) := by unfold obstruction; infer_instance
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem row0 : ∀ w z, obstruction 0 w z := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem row1 : ∀ w z, obstruction 1 w z := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem row2 : ∀ w z, obstruction 2 w z := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem row3 : ∀ w z, obstruction 3 w z := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem row4 : ∀ w z, obstruction 4 w z := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem row5 : ∀ w z, obstruction 5 w z := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem row6 : ∀ w z, obstruction 6 w z := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem row7 : ∀ w z, obstruction 7 w z := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem row8 : ∀ w z, obstruction 8 w z := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem row9 : ∀ w z, obstruction 9 w z := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem row10 : ∀ w z, obstruction 10 w z := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem row11 : ∀ w z, obstruction 11 w z := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem row12 : ∀ w z, obstruction 12 w z := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem row13 : ∀ w z, obstruction 13 w z := by decide +kernel
theorem board : ∀ v w z, obstruction v w z := by
  intro v
  fin_cases v
  · exact row0
  · exact row1
  · exact row2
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

theorem edge_on {w z : I} {x : Input} (h : Edge w z) (hw : x w=true) (hz : x z=true) :
    graph x=true := by
  apply List.any_eq_true.mpr
  rcases h with h|h
  · exact ⟨(w,z),h,by simp [hw,hz]⟩
  · exact ⟨(z,w),h,by simp [hw,hz]⟩

theorem restore {v w z : I} (vw : v ≠ w) (vz : v ≠ z) (e : Edge w z) (x : Input) :
    graph (saturate v w z x) = graph x := by
  by_cases same : (port x v w && port x v z) = x v
  · have eq : saturate v w z x=x := by
      funext i
      by_cases hi : i=v
      · subst i
        simpa [saturate,put] using same
      · simp [saturate,put,hi]
    rw [eq]
  · have flags : x w=true ∧ x z=true := by
      unfold port at same
      cases a : x v <;> cases b : x w <;> cases c : x z <;> simp_all
    have left : graph (saturate v w z x)=true := edge_on e
      (by simpa [saturate,put,Ne.symm vw] using flags.1)
      (by simpa [saturate,put,Ne.symm vz] using flags.2)
    exact left.trans (edge_on e flags.1 flags.2).symm

theorem exactCriterion {v w z : I} (vw : v ≠ w) (vz : v ≠ z) :
    (∀ x, graph (saturate v w z x)=graph x) ↔ Edge w z := by
  constructor
  · intro eq
    by_contra miss
    obtain ⟨_,lo,hi⟩ := board v w z vw vz miss
    have same := eq (samples w z (pick v w z))
    rw [lo,hi] at same
    contradiction
  · exact restore vw vz

theorem samePorts {v w z : I} (vw : v ≠ w) (vz : v ≠ z) (x : Input) :
    port (saturate v w z x) v w = port x v w ∧
    port (saturate v w z x) v z = port x v z := by
  simp only [port,saturate,put,if_pos rfl,if_neg (Ne.symm vw),if_neg (Ne.symm vz)]
  cases x v <;> cases x w <;> cases x z <;> decide

theorem twoReaders {v w z : I} (vw : v ≠ w) (vz : v ≠ z)
    (determined : ∀ x y : Input, (∀ j, j ≠ v → x j=y j) →
      port x v w=port y v w → port x v z=port y v z → graph x=graph y) : Edge w z := by
  apply (exactCriterion vw vz).mp
  intro x
  obtain ⟨aw,az⟩ := samePorts vw vz x
  exact determined _ _ (fun j hj => by simp [saturate,put,hj]) aw az

end PEqualNP.Outside.L_meta_9753.RawForks
