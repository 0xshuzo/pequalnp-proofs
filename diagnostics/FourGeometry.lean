import PEqualNP.Defs
import Std.Tactic.BVDecide
namespace PEqualNP.Outside.L_meta_8526_aux.LocalFour
abbrev I := Fin 6
def hi (z : Fin 3) : I := ⟨z.val+3,by omega⟩
def lo (z : Fin 3) : I := ⟨z.val,by omega⟩
def picks (E : I → I → Bool) : Prop :=
  ∃a b c d : Fin 3, E (lo a) (lo c)=false ∧ E (lo a) (hi d)=false ∧
    E (hi b) (lo c)=false ∧ E (hi b) (hi d)=false
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
set_option linter.unusedVariables false in
theorem matrix (E X Y : I → I → Bool)
    (dx : ∀ i j : I, i≠j → i.val/3=j.val/3 → X i j=false)
    (dy : ∀ i j : I, i≠j → i.val/3=j.val/3 → Y i j=false)
    (cx : ∀ i j k : I, X i j=true → E i k=E j k)
    (cy : ∀ i j k : I, Y i j=true → E k i=E k j)
    (ux : ∀ i j k : I, X i j=true → X i k=true → X j k=true)
    (vx : ∀ i j k : I, X j i=true → X k i=true → X j k=true)
    (uy : ∀ i j k : I, Y i j=true → Y i k=true → Y j k=true)
    (vy : ∀ i j k : I, Y j i=true → Y k i=true → Y j k=true)
    (sq : ∀i k j l : I, X i k=true ∨ Y j l=true ∨ E i j=false ∨ E k j=false ∨ E i l=false ∨ E k l=false) :
    picks E := by
  by_contra no
  have fail (i k j l : Fin 3) :
      E (lo i) (lo j)=true ∨ E (lo i) (hi l)=true ∨ E (hi k) (lo j)=true ∨ E (hi k) (hi l)=true := by
    by_contra! h
    apply no
    exact ⟨i,k,j,l,by simpa using h.1,by simpa using h.2.1,by simpa using h.2.2.1,by simpa using h.2.2.2⟩
  have q0 := dx 0 1 (by decide) (by decide)
  have q1 := dy 0 1 (by decide) (by decide)
  have q2 := sq 0 1 0 1
  have q3 := sq 0 1 0 2
  have q4 := sq 0 1 0 3
  have q5 := sq 0 1 0 4
  have q6 := sq 0 1 0 5
  have q7 := sq 0 1 1 2
  have q8 := sq 0 1 1 3
  have q9 := sq 0 1 1 4
  have q10 := sq 0 1 1 5
  have q11 := sq 0 1 2 3
  have q12 := sq 0 1 2 4
  have q13 := sq 0 1 2 5
  have q14 := sq 0 1 3 4
  have q15 := sq 0 1 3 5
  have q16 := sq 0 1 4 5
  have q17 := dx 0 2 (by decide) (by decide)
  have q18 := dy 0 2 (by decide) (by decide)
  have q19 := sq 0 2 0 1
  have q20 := sq 0 2 0 2
  have q21 := sq 0 2 0 3
  have q22 := sq 0 2 0 4
  have q23 := sq 0 2 0 5
  have q24 := sq 0 2 1 2
  have q25 := sq 0 2 1 3
  have q26 := sq 0 2 1 4
  have q27 := sq 0 2 1 5
  have q28 := sq 0 2 2 3
  have q29 := sq 0 2 2 4
  have q30 := sq 0 2 2 5
  have q31 := sq 0 2 3 4
  have q32 := sq 0 2 3 5
  have q33 := sq 0 2 4 5
  have q34 := sq 0 3 0 1
  have q35 := sq 0 3 0 2
  have q36 := sq 0 3 0 3
  have q37 := sq 0 3 0 4
  have q38 := sq 0 3 0 5
  have q39 := sq 0 3 1 2
  have q40 := sq 0 3 1 3
  have q41 := sq 0 3 1 4
  have q42 := sq 0 3 1 5
  have q43 := sq 0 3 2 3
  have q44 := sq 0 3 2 4
  have q45 := sq 0 3 2 5
  have q46 := sq 0 3 3 4
  have q47 := sq 0 3 3 5
  have q48 := sq 0 3 4 5
  have q49 := sq 0 4 0 1
  have q50 := sq 0 4 0 2
  have q51 := sq 0 4 0 3
  have q52 := sq 0 4 0 4
  have q53 := sq 0 4 0 5
  have q54 := sq 0 4 1 2
  have q55 := sq 0 4 1 3
  have q56 := sq 0 4 1 4
  have q57 := sq 0 4 1 5
  have q58 := sq 0 4 2 3
  have q59 := sq 0 4 2 4
  have q60 := sq 0 4 2 5
  have q61 := sq 0 4 3 4
  have q62 := sq 0 4 3 5
  have q63 := sq 0 4 4 5
  have q64 := sq 0 5 0 1
  have q65 := sq 0 5 0 2
  have q66 := sq 0 5 0 3
  have q67 := sq 0 5 0 4
  have q68 := sq 0 5 0 5
  have q69 := sq 0 5 1 2
  have q70 := sq 0 5 1 3
  have q71 := sq 0 5 1 4
  have q72 := sq 0 5 1 5
  have q73 := sq 0 5 2 3
  have q74 := sq 0 5 2 4
  have q75 := sq 0 5 2 5
  have q76 := sq 0 5 3 4
  have q77 := sq 0 5 3 5
  have q78 := sq 0 5 4 5
  have q79 := dx 1 2 (by decide) (by decide)
  have q80 := dy 1 2 (by decide) (by decide)
  have q81 := sq 1 2 0 1
  have q82 := sq 1 2 0 2
  have q83 := sq 1 2 0 3
  have q84 := sq 1 2 0 4
  have q85 := sq 1 2 0 5
  have q86 := sq 1 2 1 2
  have q87 := sq 1 2 1 3
  have q88 := sq 1 2 1 4
  have q89 := sq 1 2 1 5
  have q90 := sq 1 2 2 3
  have q91 := sq 1 2 2 4
  have q92 := sq 1 2 2 5
  have q93 := sq 1 2 3 4
  have q94 := sq 1 2 3 5
  have q95 := sq 1 2 4 5
  have q96 := sq 1 3 0 1
  have q97 := sq 1 3 0 2
  have q98 := sq 1 3 0 3
  have q99 := sq 1 3 0 4
  have q100 := sq 1 3 0 5
  have q101 := sq 1 3 1 2
  have q102 := sq 1 3 1 3
  have q103 := sq 1 3 1 4
  have q104 := sq 1 3 1 5
  have q105 := sq 1 3 2 3
  have q106 := sq 1 3 2 4
  have q107 := sq 1 3 2 5
  have q108 := sq 1 3 3 4
  have q109 := sq 1 3 3 5
  have q110 := sq 1 3 4 5
  have q111 := sq 1 4 0 1
  have q112 := sq 1 4 0 2
  have q113 := sq 1 4 0 3
  have q114 := sq 1 4 0 4
  have q115 := sq 1 4 0 5
  have q116 := sq 1 4 1 2
  have q117 := sq 1 4 1 3
  have q118 := sq 1 4 1 4
  have q119 := sq 1 4 1 5
  have q120 := sq 1 4 2 3
  have q121 := sq 1 4 2 4
  have q122 := sq 1 4 2 5
  have q123 := sq 1 4 3 4
  have q124 := sq 1 4 3 5
  have q125 := sq 1 4 4 5
  have q126 := sq 1 5 0 1
  have q127 := sq 1 5 0 2
  have q128 := sq 1 5 0 3
  have q129 := sq 1 5 0 4
  have q130 := sq 1 5 0 5
  have q131 := sq 1 5 1 2
  have q132 := sq 1 5 1 3
  have q133 := sq 1 5 1 4
  have q134 := sq 1 5 1 5
  have q135 := sq 1 5 2 3
  have q136 := sq 1 5 2 4
  have q137 := sq 1 5 2 5
  have q138 := sq 1 5 3 4
  have q139 := sq 1 5 3 5
  have q140 := sq 1 5 4 5
  have q141 := sq 2 3 0 1
  have q142 := sq 2 3 0 2
  have q143 := sq 2 3 0 3
  have q144 := sq 2 3 0 4
  have q145 := sq 2 3 0 5
  have q146 := sq 2 3 1 2
  have q147 := sq 2 3 1 3
  have q148 := sq 2 3 1 4
  have q149 := sq 2 3 1 5
  have q150 := sq 2 3 2 3
  have q151 := sq 2 3 2 4
  have q152 := sq 2 3 2 5
  have q153 := sq 2 3 3 4
  have q154 := sq 2 3 3 5
  have q155 := sq 2 3 4 5
  have q156 := sq 2 4 0 1
  have q157 := sq 2 4 0 2
  have q158 := sq 2 4 0 3
  have q159 := sq 2 4 0 4
  have q160 := sq 2 4 0 5
  have q161 := sq 2 4 1 2
  have q162 := sq 2 4 1 3
  have q163 := sq 2 4 1 4
  have q164 := sq 2 4 1 5
  have q165 := sq 2 4 2 3
  have q166 := sq 2 4 2 4
  have q167 := sq 2 4 2 5
  have q168 := sq 2 4 3 4
  have q169 := sq 2 4 3 5
  have q170 := sq 2 4 4 5
  have q171 := sq 2 5 0 1
  have q172 := sq 2 5 0 2
  have q173 := sq 2 5 0 3
  have q174 := sq 2 5 0 4
  have q175 := sq 2 5 0 5
  have q176 := sq 2 5 1 2
  have q177 := sq 2 5 1 3
  have q178 := sq 2 5 1 4
  have q179 := sq 2 5 1 5
  have q180 := sq 2 5 2 3
  have q181 := sq 2 5 2 4
  have q182 := sq 2 5 2 5
  have q183 := sq 2 5 3 4
  have q184 := sq 2 5 3 5
  have q185 := sq 2 5 4 5
  have q186 := dx 3 4 (by decide) (by decide)
  have q187 := dy 3 4 (by decide) (by decide)
  have q188 := sq 3 4 0 1
  have q189 := sq 3 4 0 2
  have q190 := sq 3 4 0 3
  have q191 := sq 3 4 0 4
  have q192 := sq 3 4 0 5
  have q193 := sq 3 4 1 2
  have q194 := sq 3 4 1 3
  have q195 := sq 3 4 1 4
  have q196 := sq 3 4 1 5
  have q197 := sq 3 4 2 3
  have q198 := sq 3 4 2 4
  have q199 := sq 3 4 2 5
  have q200 := sq 3 4 3 4
  have q201 := sq 3 4 3 5
  have q202 := sq 3 4 4 5
  have q203 := dx 3 5 (by decide) (by decide)
  have q204 := dy 3 5 (by decide) (by decide)
  have q205 := sq 3 5 0 1
  have q206 := sq 3 5 0 2
  have q207 := sq 3 5 0 3
  have q208 := sq 3 5 0 4
  have q209 := sq 3 5 0 5
  have q210 := sq 3 5 1 2
  have q211 := sq 3 5 1 3
  have q212 := sq 3 5 1 4
  have q213 := sq 3 5 1 5
  have q214 := sq 3 5 2 3
  have q215 := sq 3 5 2 4
  have q216 := sq 3 5 2 5
  have q217 := sq 3 5 3 4
  have q218 := sq 3 5 3 5
  have q219 := sq 3 5 4 5
  have q220 := dx 4 5 (by decide) (by decide)
  have q221 := dy 4 5 (by decide) (by decide)
  have q222 := sq 4 5 0 1
  have q223 := sq 4 5 0 2
  have q224 := sq 4 5 0 3
  have q225 := sq 4 5 0 4
  have q226 := sq 4 5 0 5
  have q227 := sq 4 5 1 2
  have q228 := sq 4 5 1 3
  have q229 := sq 4 5 1 4
  have q230 := sq 4 5 1 5
  have q231 := sq 4 5 2 3
  have q232 := sq 4 5 2 4
  have q233 := sq 4 5 2 5
  have q234 := sq 4 5 3 4
  have q235 := sq 4 5 3 5
  have q236 := sq 4 5 4 5
  have q237 := cx 0 3 0
  have q238 := cy 0 3 0
  have q239 := cx 0 3 1
  have q240 := cy 0 3 1
  have q241 := cx 0 3 2
  have q242 := cy 0 3 2
  have q243 := cx 0 3 3
  have q244 := cy 0 3 3
  have q245 := cx 0 3 4
  have q246 := cy 0 3 4
  have q247 := cx 0 3 5
  have q248 := cy 0 3 5
  have q249 := ux 0 3 4
  have q250 := uy 0 3 4
  have q251 := ux 0 3 5
  have q252 := uy 0 3 5
  have q253 := vx 3 0 1
  have q254 := vy 3 0 1
  have q255 := vx 3 0 2
  have q256 := vy 3 0 2
  have q257 := cx 0 4 0
  have q258 := cy 0 4 0
  have q259 := cx 0 4 1
  have q260 := cy 0 4 1
  have q261 := cx 0 4 2
  have q262 := cy 0 4 2
  have q263 := cx 0 4 3
  have q264 := cy 0 4 3
  have q265 := cx 0 4 4
  have q266 := cy 0 4 4
  have q267 := cx 0 4 5
  have q268 := cy 0 4 5
  have q269 := ux 0 4 5
  have q270 := uy 0 4 5
  have q271 := vx 4 0 1
  have q272 := vy 4 0 1
  have q273 := vx 4 0 2
  have q274 := vy 4 0 2
  have q275 := cx 0 5 0
  have q276 := cy 0 5 0
  have q277 := cx 0 5 1
  have q278 := cy 0 5 1
  have q279 := cx 0 5 2
  have q280 := cy 0 5 2
  have q281 := cx 0 5 3
  have q282 := cy 0 5 3
  have q283 := cx 0 5 4
  have q284 := cy 0 5 4
  have q285 := cx 0 5 5
  have q286 := cy 0 5 5
  have q287 := vx 5 0 1
  have q288 := vy 5 0 1
  have q289 := vx 5 0 2
  have q290 := vy 5 0 2
  have q291 := cx 1 3 0
  have q292 := cy 1 3 0
  have q293 := cx 1 3 1
  have q294 := cy 1 3 1
  have q295 := cx 1 3 2
  have q296 := cy 1 3 2
  have q297 := cx 1 3 3
  have q298 := cy 1 3 3
  have q299 := cx 1 3 4
  have q300 := cy 1 3 4
  have q301 := cx 1 3 5
  have q302 := cy 1 3 5
  have q303 := ux 1 3 4
  have q304 := uy 1 3 4
  have q305 := ux 1 3 5
  have q306 := uy 1 3 5
  have q307 := vx 3 1 2
  have q308 := vy 3 1 2
  have q309 := cx 1 4 0
  have q310 := cy 1 4 0
  have q311 := cx 1 4 1
  have q312 := cy 1 4 1
  have q313 := cx 1 4 2
  have q314 := cy 1 4 2
  have q315 := cx 1 4 3
  have q316 := cy 1 4 3
  have q317 := cx 1 4 4
  have q318 := cy 1 4 4
  have q319 := cx 1 4 5
  have q320 := cy 1 4 5
  have q321 := ux 1 4 5
  have q322 := uy 1 4 5
  have q323 := vx 4 1 2
  have q324 := vy 4 1 2
  have q325 := cx 1 5 0
  have q326 := cy 1 5 0
  have q327 := cx 1 5 1
  have q328 := cy 1 5 1
  have q329 := cx 1 5 2
  have q330 := cy 1 5 2
  have q331 := cx 1 5 3
  have q332 := cy 1 5 3
  have q333 := cx 1 5 4
  have q334 := cy 1 5 4
  have q335 := cx 1 5 5
  have q336 := cy 1 5 5
  have q337 := vx 5 1 2
  have q338 := vy 5 1 2
  have q339 := cx 2 3 0
  have q340 := cy 2 3 0
  have q341 := cx 2 3 1
  have q342 := cy 2 3 1
  have q343 := cx 2 3 2
  have q344 := cy 2 3 2
  have q345 := cx 2 3 3
  have q346 := cy 2 3 3
  have q347 := cx 2 3 4
  have q348 := cy 2 3 4
  have q349 := cx 2 3 5
  have q350 := cy 2 3 5
  have q351 := ux 2 3 4
  have q352 := uy 2 3 4
  have q353 := ux 2 3 5
  have q354 := uy 2 3 5
  have q355 := cx 2 4 0
  have q356 := cy 2 4 0
  have q357 := cx 2 4 1
  have q358 := cy 2 4 1
  have q359 := cx 2 4 2
  have q360 := cy 2 4 2
  have q361 := cx 2 4 3
  have q362 := cy 2 4 3
  have q363 := cx 2 4 4
  have q364 := cy 2 4 4
  have q365 := cx 2 4 5
  have q366 := cy 2 4 5
  have q367 := ux 2 4 5
  have q368 := uy 2 4 5
  have q369 := cx 2 5 0
  have q370 := cy 2 5 0
  have q371 := cx 2 5 1
  have q372 := cy 2 5 1
  have q373 := cx 2 5 2
  have q374 := cy 2 5 2
  have q375 := cx 2 5 3
  have q376 := cy 2 5 3
  have q377 := cx 2 5 4
  have q378 := cy 2 5 4
  have q379 := cx 2 5 5
  have q380 := cy 2 5 5
  have q381 : E 0 0=true ∨ E 0 3=true ∨ E 3 0=true ∨ E 3 3=true := fail 0 0 0 0
  have q382 : E 0 0=true ∨ E 0 4=true ∨ E 3 0=true ∨ E 3 4=true := fail 0 0 0 1
  have q383 : E 0 0=true ∨ E 0 5=true ∨ E 3 0=true ∨ E 3 5=true := fail 0 0 0 2
  have q384 : E 0 1=true ∨ E 0 3=true ∨ E 3 1=true ∨ E 3 3=true := fail 0 0 1 0
  have q385 : E 0 1=true ∨ E 0 4=true ∨ E 3 1=true ∨ E 3 4=true := fail 0 0 1 1
  have q386 : E 0 1=true ∨ E 0 5=true ∨ E 3 1=true ∨ E 3 5=true := fail 0 0 1 2
  have q387 : E 0 2=true ∨ E 0 3=true ∨ E 3 2=true ∨ E 3 3=true := fail 0 0 2 0
  have q388 : E 0 2=true ∨ E 0 4=true ∨ E 3 2=true ∨ E 3 4=true := fail 0 0 2 1
  have q389 : E 0 2=true ∨ E 0 5=true ∨ E 3 2=true ∨ E 3 5=true := fail 0 0 2 2
  have q390 : E 0 0=true ∨ E 0 3=true ∨ E 4 0=true ∨ E 4 3=true := fail 0 1 0 0
  have q391 : E 0 0=true ∨ E 0 4=true ∨ E 4 0=true ∨ E 4 4=true := fail 0 1 0 1
  have q392 : E 0 0=true ∨ E 0 5=true ∨ E 4 0=true ∨ E 4 5=true := fail 0 1 0 2
  have q393 : E 0 1=true ∨ E 0 3=true ∨ E 4 1=true ∨ E 4 3=true := fail 0 1 1 0
  have q394 : E 0 1=true ∨ E 0 4=true ∨ E 4 1=true ∨ E 4 4=true := fail 0 1 1 1
  have q395 : E 0 1=true ∨ E 0 5=true ∨ E 4 1=true ∨ E 4 5=true := fail 0 1 1 2
  have q396 : E 0 2=true ∨ E 0 3=true ∨ E 4 2=true ∨ E 4 3=true := fail 0 1 2 0
  have q397 : E 0 2=true ∨ E 0 4=true ∨ E 4 2=true ∨ E 4 4=true := fail 0 1 2 1
  have q398 : E 0 2=true ∨ E 0 5=true ∨ E 4 2=true ∨ E 4 5=true := fail 0 1 2 2
  have q399 : E 0 0=true ∨ E 0 3=true ∨ E 5 0=true ∨ E 5 3=true := fail 0 2 0 0
  have q400 : E 0 0=true ∨ E 0 4=true ∨ E 5 0=true ∨ E 5 4=true := fail 0 2 0 1
  have q401 : E 0 0=true ∨ E 0 5=true ∨ E 5 0=true ∨ E 5 5=true := fail 0 2 0 2
  have q402 : E 0 1=true ∨ E 0 3=true ∨ E 5 1=true ∨ E 5 3=true := fail 0 2 1 0
  have q403 : E 0 1=true ∨ E 0 4=true ∨ E 5 1=true ∨ E 5 4=true := fail 0 2 1 1
  have q404 : E 0 1=true ∨ E 0 5=true ∨ E 5 1=true ∨ E 5 5=true := fail 0 2 1 2
  have q405 : E 0 2=true ∨ E 0 3=true ∨ E 5 2=true ∨ E 5 3=true := fail 0 2 2 0
  have q406 : E 0 2=true ∨ E 0 4=true ∨ E 5 2=true ∨ E 5 4=true := fail 0 2 2 1
  have q407 : E 0 2=true ∨ E 0 5=true ∨ E 5 2=true ∨ E 5 5=true := fail 0 2 2 2
  have q408 : E 1 0=true ∨ E 1 3=true ∨ E 3 0=true ∨ E 3 3=true := fail 1 0 0 0
  have q409 : E 1 0=true ∨ E 1 4=true ∨ E 3 0=true ∨ E 3 4=true := fail 1 0 0 1
  have q410 : E 1 0=true ∨ E 1 5=true ∨ E 3 0=true ∨ E 3 5=true := fail 1 0 0 2
  have q411 : E 1 1=true ∨ E 1 3=true ∨ E 3 1=true ∨ E 3 3=true := fail 1 0 1 0
  have q412 : E 1 1=true ∨ E 1 4=true ∨ E 3 1=true ∨ E 3 4=true := fail 1 0 1 1
  have q413 : E 1 1=true ∨ E 1 5=true ∨ E 3 1=true ∨ E 3 5=true := fail 1 0 1 2
  have q414 : E 1 2=true ∨ E 1 3=true ∨ E 3 2=true ∨ E 3 3=true := fail 1 0 2 0
  have q415 : E 1 2=true ∨ E 1 4=true ∨ E 3 2=true ∨ E 3 4=true := fail 1 0 2 1
  have q416 : E 1 2=true ∨ E 1 5=true ∨ E 3 2=true ∨ E 3 5=true := fail 1 0 2 2
  have q417 : E 1 0=true ∨ E 1 3=true ∨ E 4 0=true ∨ E 4 3=true := fail 1 1 0 0
  have q418 : E 1 0=true ∨ E 1 4=true ∨ E 4 0=true ∨ E 4 4=true := fail 1 1 0 1
  have q419 : E 1 0=true ∨ E 1 5=true ∨ E 4 0=true ∨ E 4 5=true := fail 1 1 0 2
  have q420 : E 1 1=true ∨ E 1 3=true ∨ E 4 1=true ∨ E 4 3=true := fail 1 1 1 0
  have q421 : E 1 1=true ∨ E 1 4=true ∨ E 4 1=true ∨ E 4 4=true := fail 1 1 1 1
  have q422 : E 1 1=true ∨ E 1 5=true ∨ E 4 1=true ∨ E 4 5=true := fail 1 1 1 2
  have q423 : E 1 2=true ∨ E 1 3=true ∨ E 4 2=true ∨ E 4 3=true := fail 1 1 2 0
  have q424 : E 1 2=true ∨ E 1 4=true ∨ E 4 2=true ∨ E 4 4=true := fail 1 1 2 1
  have q425 : E 1 2=true ∨ E 1 5=true ∨ E 4 2=true ∨ E 4 5=true := fail 1 1 2 2
  have q426 : E 1 0=true ∨ E 1 3=true ∨ E 5 0=true ∨ E 5 3=true := fail 1 2 0 0
  have q427 : E 1 0=true ∨ E 1 4=true ∨ E 5 0=true ∨ E 5 4=true := fail 1 2 0 1
  have q428 : E 1 0=true ∨ E 1 5=true ∨ E 5 0=true ∨ E 5 5=true := fail 1 2 0 2
  have q429 : E 1 1=true ∨ E 1 3=true ∨ E 5 1=true ∨ E 5 3=true := fail 1 2 1 0
  have q430 : E 1 1=true ∨ E 1 4=true ∨ E 5 1=true ∨ E 5 4=true := fail 1 2 1 1
  have q431 : E 1 1=true ∨ E 1 5=true ∨ E 5 1=true ∨ E 5 5=true := fail 1 2 1 2
  have q432 : E 1 2=true ∨ E 1 3=true ∨ E 5 2=true ∨ E 5 3=true := fail 1 2 2 0
  have q433 : E 1 2=true ∨ E 1 4=true ∨ E 5 2=true ∨ E 5 4=true := fail 1 2 2 1
  have q434 : E 1 2=true ∨ E 1 5=true ∨ E 5 2=true ∨ E 5 5=true := fail 1 2 2 2
  have q435 : E 2 0=true ∨ E 2 3=true ∨ E 3 0=true ∨ E 3 3=true := fail 2 0 0 0
  have q436 : E 2 0=true ∨ E 2 4=true ∨ E 3 0=true ∨ E 3 4=true := fail 2 0 0 1
  have q437 : E 2 0=true ∨ E 2 5=true ∨ E 3 0=true ∨ E 3 5=true := fail 2 0 0 2
  have q438 : E 2 1=true ∨ E 2 3=true ∨ E 3 1=true ∨ E 3 3=true := fail 2 0 1 0
  have q439 : E 2 1=true ∨ E 2 4=true ∨ E 3 1=true ∨ E 3 4=true := fail 2 0 1 1
  have q440 : E 2 1=true ∨ E 2 5=true ∨ E 3 1=true ∨ E 3 5=true := fail 2 0 1 2
  have q441 : E 2 2=true ∨ E 2 3=true ∨ E 3 2=true ∨ E 3 3=true := fail 2 0 2 0
  have q442 : E 2 2=true ∨ E 2 4=true ∨ E 3 2=true ∨ E 3 4=true := fail 2 0 2 1
  have q443 : E 2 2=true ∨ E 2 5=true ∨ E 3 2=true ∨ E 3 5=true := fail 2 0 2 2
  have q444 : E 2 0=true ∨ E 2 3=true ∨ E 4 0=true ∨ E 4 3=true := fail 2 1 0 0
  have q445 : E 2 0=true ∨ E 2 4=true ∨ E 4 0=true ∨ E 4 4=true := fail 2 1 0 1
  have q446 : E 2 0=true ∨ E 2 5=true ∨ E 4 0=true ∨ E 4 5=true := fail 2 1 0 2
  have q447 : E 2 1=true ∨ E 2 3=true ∨ E 4 1=true ∨ E 4 3=true := fail 2 1 1 0
  have q448 : E 2 1=true ∨ E 2 4=true ∨ E 4 1=true ∨ E 4 4=true := fail 2 1 1 1
  have q449 : E 2 1=true ∨ E 2 5=true ∨ E 4 1=true ∨ E 4 5=true := fail 2 1 1 2
  have q450 : E 2 2=true ∨ E 2 3=true ∨ E 4 2=true ∨ E 4 3=true := fail 2 1 2 0
  have q451 : E 2 2=true ∨ E 2 4=true ∨ E 4 2=true ∨ E 4 4=true := fail 2 1 2 1
  have q452 : E 2 2=true ∨ E 2 5=true ∨ E 4 2=true ∨ E 4 5=true := fail 2 1 2 2
  have q453 : E 2 0=true ∨ E 2 3=true ∨ E 5 0=true ∨ E 5 3=true := fail 2 2 0 0
  have q454 : E 2 0=true ∨ E 2 4=true ∨ E 5 0=true ∨ E 5 4=true := fail 2 2 0 1
  have q455 : E 2 0=true ∨ E 2 5=true ∨ E 5 0=true ∨ E 5 5=true := fail 2 2 0 2
  have q456 : E 2 1=true ∨ E 2 3=true ∨ E 5 1=true ∨ E 5 3=true := fail 2 2 1 0
  have q457 : E 2 1=true ∨ E 2 4=true ∨ E 5 1=true ∨ E 5 4=true := fail 2 2 1 1
  have q458 : E 2 1=true ∨ E 2 5=true ∨ E 5 1=true ∨ E 5 5=true := fail 2 2 1 2
  have q459 : E 2 2=true ∨ E 2 3=true ∨ E 5 2=true ∨ E 5 3=true := fail 2 2 2 0
  have q460 : E 2 2=true ∨ E 2 4=true ∨ E 5 2=true ∨ E 5 4=true := fail 2 2 2 1
  have q461 : E 2 2=true ∨ E 2 5=true ∨ E 5 2=true ∨ E 5 5=true := fail 2 2 2 2
  clear no fail dx dy cx cy ux vx uy vy sq
  bv_decide
theorem graphPicks {α : Type} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (square : ∀a b c d : α, a≠b → c≠d → G.Adj a c → G.Adj b c → G.Adj a d → ¬G.Adj b d)
    (p l : I → α)
    (pd : ∀i j : I, i≠j → i.val/3=j.val/3 → p i≠p j)
    (ld : ∀i j : I, i≠j → i.val/3=j.val/3 → l i≠l j) :
    ∃a b c d : Fin 3, ¬G.Adj (p (lo a)) (l (lo c)) ∧ ¬G.Adj (p (lo a)) (l (hi d)) ∧
      ¬G.Adj (p (hi b)) (l (lo c)) ∧ ¬G.Adj (p (hi b)) (l (hi d)) := by
  let E := fun i j : I => decide (G.Adj (p i) (l j))
  let X := fun i j : I => decide (p i = p j)
  let Y := fun i j : I => decide (l i = l j)
  suffices h : picks E by simpa [picks,E] using h
  apply matrix E X Y
  · intro i j ij e
    simpa [X] using pd i j ij e
  · intro i j ij e
    simpa [Y] using ld i j ij e
  · intro i j k h
    simp only [X, decide_eq_true_eq] at h
    simp [E,h]
  · intro i j k h
    simp only [Y, decide_eq_true_eq] at h
    simp [E,h]
  · intro i j k a b
    simpa [X] using ((of_decide_eq_true a).symm.trans (of_decide_eq_true b))
  · intro i j k a b
    simpa [X] using ((of_decide_eq_true a).trans (of_decide_eq_true b).symm)
  · intro i j k a b
    simpa [Y] using ((of_decide_eq_true a).symm.trans (of_decide_eq_true b))
  · intro i j k a b
    simpa [Y] using ((of_decide_eq_true a).trans (of_decide_eq_true b).symm)
  · intro i k j m
    simp only [X,Y,E,decide_eq_true_eq,decide_eq_false_iff_not]
    by_contra! h
    exact square _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
end PEqualNP.Outside.L_meta_8526_aux.LocalFour
