import ReadHorizon
import PeriodicWord

/-!
# Exact positive deadlines inside a support box

For a genuine source, ask how many bits suffice to force the entire
read word under the sole prior that all initial marks were within a
square of radius R. The ant's original pose is not supplied.
-/
namespace LangtonsAnt.Oblique.Clock
open Footprint Chord Chord.Tripod

def Seen (s : State) (n : Nat) (p : Point) : Prop :=
  ∃ i, i<n ∧ (run s i).pos=p

def Covered (s : State) (R n : Nat) : Prop :=
  ∀ i, Near s.pos (run s i).pos R → Seen s n (run s i).pos

def Same (s t : State) (n : Nat) : Prop :=
  ∀ i, i<n → readColor s i=readColor t i

def Certain (s : State) (R n : Nat) : Prop :=
  ∀ t, Local t R → Same s t n → ∀ i, readColor s i=readColor t i

def Positive (s : State) (R P n : Nat) : Prop :=
  ∀ t, Local t R → Same s t n → ∃ v, HighwayFrom t 0 P v

variable {s t : State} {n i R P k : Nat} {p v : Point}

theorem Same.shorten (h : Same s t n) (hi : i≤n) : Same s t i :=
  fun j hj => h j (by omega)

private theorem poses (hm : Match s t) (h : Same s t n) (hi : i≤n) :
    Match (run s i) (run t i) := by
  induction i with
  | zero => exact hm
  | succ i ih =>
    have hp := ih (by omega)
    have he := h i (by omega)
    unfold readColor at he
    rw [←hp.1] at he
    exact advance hp he

theorem same_iff (hm : Match s t) :
    Same s t n ↔ ∀ i, i<n → s.board (run s i).pos=t.board (run s i).pos := by
  constructor
  · intro h i hi
    have hp := poses hm h (Nat.le_of_lt hi)
    have he := h i hi
    unfold readColor at he
    rw [←hp.1] at he
    exact (agree (n:=i) (fun j hj => poses hm h (by omega)) _).mp he
  · intro h i hi
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have he : Same s t i := fun j hj => ih j hj (by omega)
      have hg := (agree (n:=i) (fun j hj => poses hm he (Nat.le_of_lt hj)) _).mpr (h i hi)
      unfold readColor
      rw [←(poses hm he (Nat.le_refl _)).1]
      exact hg

private theorem near_turn (u q : Point) (d : Direction) (h : Near u q R) :
    Near (rotatePoint d u) (rotatePoint d q) R := by
  cases d <;> simp only [Near,rotatePoint,mag] at h ⊢ <;> omega

theorem Local.place (h : Local t R) (s : State) :
    ∃ z, Match s z ∧ Local z R ∧ ∀ i, readColor z i=readColor t i := by
  have choose (a b : Direction) : ∃ d, rotateDir d a=b := by
    cases a <;> cases b <;>
      first | exact ⟨.north,rfl⟩ | exact ⟨.east,rfl⟩ | exact ⟨.south,rfl⟩ | exact ⟨.west,rfl⟩
  obtain ⟨d,hd⟩ := choose t.dir s.dir
  let v := subPoint s.pos (rotatePoint d t.pos)
  refine ⟨translate v (rotateState d t),⟨?_,hd.symm⟩,?_,?_⟩
  · change s.pos=addPoint v (rotatePoint d t.pos)
    apply Prod.ext <;> simp only [v,addPoint,subPoint] <;> omega
  · intro p hp
    have h₀ := near_turn _ _ d (h (rotatePoint (inverseRotation d) (subPoint p v)) hp)
    rw [inverse_rotatePoint] at h₀
    change Near (addPoint v (rotatePoint d t.pos)) p R
    simp only [Near,mag,addPoint,subPoint] at h₀ ⊢
    omega
  · intro i;rw [translate_readColor,rotate_readColor]

def toggle (s : State) (p : Point) : State := ⟨flip s.board p,s.pos,s.dir⟩

theorem Local.toggle_at (h : Local s R) (hp : Near s.pos p R) : Local (toggle s p) R := by
  intro q hq
  by_cases he : q=p
  · subst q;exact hp
  · exact h q (by simpa [toggle,flip,he] using hq)

theorem toggle_same : Same s (toggle s p) n ↔ ¬Seen s n p := by
  rw [same_iff (by exact ⟨rfl,rfl⟩ : Match s (toggle s p))]
  constructor
  · rintro h ⟨i,hi,he⟩
    have hb := h i hi
    rw [he] at hb
    cases hc : s.board p <;> simp [toggle,flip,hc] at hb
  · intro hn i hi
    have he : (run s i).pos≠p := fun hp => hn ⟨i,hi,hp⟩
    simp [toggle,flip,he]

theorem Covered.certain (h : Covered s R n) (hs : Local s R) : Certain s R n := by
  intro t ht he i
  obtain ⟨z,hm,hz,hu⟩ := ht.place s
  have hx : Same s z n := fun j hj => (he j hj).trans (hu j).symm
  have hall : Same s z (i+1) := by
    apply (same_iff hm).mpr
    intro j _
    by_cases hj : Near s.pos (run s j).pos R
    · obtain ⟨k,hk,hp⟩ := h j hj
      rw [←hp]
      exact (same_iff hm).mp hx k hk
    · have hw : s.board (run s j).pos=false :=
        Bool.eq_false_iff.mpr fun hb => hj (hs _ hb)
      have hr : z.board (run s j).pos=false :=
        Bool.eq_false_iff.mpr fun hb => hj (by rw [hm.1];exact hz _ hb)
      exact hw.trans hr.symm
  exact (hall i (by omega)).trans (hu i)

theorem certain_iff (hs : Local s R) : Certain s R n ↔ Covered s R n := by
  refine ⟨?_,fun h => h.certain hs⟩
  intro h i hi
  apply Classical.byContradiction
  intro hn
  have ha := h _ (hs.toggle_at hi) (toggle_same.mpr hn)
  have hz : Same s (toggle s (run s i).pos) (i+1) := fun j _ => ha j
  exact toggle_same.mp hz ⟨i,by omega,rfl⟩

private theorem repeats (h : HighwayFrom s 0 P v) (i : Nat) :
    readColor s i=readColor s (i%P) := by
  have he := (h.word_blocks (i/P) (i%P)).2
  rw [Nat.div_add_mod] at he
  exact he

theorem positive_iff (hs : Local s R) (hp : 0<P) (hh : HighwayFrom s 0 P v) (hn : P≤n) :
    Positive s R P n ↔ Covered s R n := by
  rw [←certain_iff hs]
  constructor
  · intro h t ht hx i
    obtain ⟨w,hw⟩ := h t ht hx
    rw [repeats hh i,repeats hw i]
    exact hx _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) hn)
  · intro h t ht hx
    have he := h t ht hx
    apply reads_iff.mp
    intro i _
    rw [←he,←he,hh.reads_periodic (Nat.zero_le _)]

#print axioms same_iff
#print axioms Local.place
#print axioms toggle_same
#print axioms certain_iff
#print axioms positive_iff
end LangtonsAnt.Oblique.Clock

/-!
# Executable last-portal index from just the first P readings

Normalize the unknown starting frame to the origin facing north.
Each new local point updates a running maximum, in one forward pass
with a list of the locations already seen. No board is supplied.
-/
namespace LangtonsAnt.Oblique.Clock
open Footprint Chord Chord.Tripod

def recurring (P : Nat) (xs : List Bool) (i : Nat) : Bool :=
  xs[i%P]?.getD false

def fresh (R : Nat) (p : Point) (ps : List Point) : Bool :=
  decide (mag p.1≤R ∧ mag p.2≤R) && decide (p∉ps)

def watch (R : Nat) (w : Nat → Bool) :
    Nat → Nat → Point → Direction → List Point → Nat → Nat
  | 0,_,_,_,_,last => last
  | k+1,i,p,d,ps,last =>
    let c := turn (w i) d
    watch R w k (i+1) (move p c) c (p::ps)
      (if fresh R p ps then max last (i+1) else last)

def deadline (R P : Nat) (xs : List Bool) : Nat :=
  watch R (recurring P xs) (P*(R+P/4+1)) 0 (0,0) .north [] 0

def New (x : Nat → Point) (R i : Nat) : Prop :=
  Near (0,0) (x i) R ∧ ∀ j, j<i → x j≠x i

variable {s : State} {v : Point} {P K R i j n last : Nat} {ps : List Point}
  {w : Nat → Bool} {xs : List Bool}

private theorem fresh_iff (h : ∀ q, q∈ps ↔ ∃ j, j<i ∧ wordPos w j=q) :
    fresh R (wordPos w i) ps=true ↔ New (wordPos w) R i := by
  simp only [fresh,New,Near,Int.sub_zero,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨ha,fun j hj he => hb ((h _).mpr ⟨j,hj,he⟩)⟩
  · rintro ⟨ha,hb⟩
    refine ⟨ha,?_⟩
    intro he
    obtain ⟨j,hj,eq⟩ := (h _).mp he
    exact hb j hj eq

private theorem watch_iff (h : ∀ q, q∈ps ↔ ∃ j, j<i ∧ wordPos w j=q) :
    watch R w K i (wordPos w i) (wordTrace w i).2 ps last ≤ n ↔
    last≤n ∧ ∀ j, i≤j → j<i+K → New (wordPos w) R j → j<n := by
  induction K generalizing i ps last with
  | zero =>
    rw [watch]
    refine ⟨fun h₀ => ⟨h₀,?_⟩,fun h₀ => h₀.1⟩
    intro j h₁ h₂
    omega
  | succ K ih =>
    have hs (q : Point) : q∈wordPos w i::ps ↔ ∃ j, j<i+1 ∧ wordPos w j=q := by
      rw [List.mem_cons,h]
      constructor
      · rintro (he|⟨j,hj,he⟩)
        · exact ⟨i,by omega,he.symm⟩
        · exact ⟨j,by omega,he⟩
      · rintro ⟨j,hj,he⟩
        by_cases e : j=i
        · subst j;exact .inl he.symm
        · exact .inr ⟨j,by omega,he⟩
    let l := if fresh R (wordPos w i) ps then max last (i+1) else last
    have hl : l≤n ↔ last≤n ∧ (New (wordPos w) R i → i<n) := by
      unfold l
      rw [←fresh_iff h]
      cases fresh R (wordPos w i) ps <;> simp <;> omega
    rw [watch]
    change watch R w K (i+1) (wordPos w (i+1)) (wordTrace w (i+1)).2
      (wordPos w i::ps) l ≤ n ↔ _
    rw [ih hs,hl]
    constructor
    · rintro ⟨⟨ha,hb⟩,hc⟩
      refine ⟨ha,?_⟩
      intro j hj hk he
      by_cases e : j=i
      · subst j;exact hb he
      · exact hc j (by omega) (by omega) he
    · rintro ⟨ha,hb⟩
      exact ⟨⟨ha,hb i (by omega) (by omega)⟩, fun j hj hk => hb j (by omega) (by omega)⟩

theorem frame_position (s : State) (i : Nat) :
    (run s i).pos=addPoint s.pos (rotatePoint s.dir (wordPos (readColor s) i)) ∧
    (run s i).dir=rotateDir s.dir (wordTrace (readColor s) i).2 := by
  induction i with
  | zero => simp [wordPos,wordTrace,addPoint]
  | succ i ih =>
    change move (run s i).pos (turn (readColor s i) (run s i).dir)=_ ∧
      turn (readColor s i) (run s i).dir=_
    simp only [wordPos] at ih ⊢
    rw [ih.1,ih.2,move_addPoint]
    constructor
    · simp only [wordTrace,rotatePoint_move,rotateDir_turn]
    · simp only [wordTrace,rotateDir_turn]

theorem frame_near (s : State) (i : Nat) :
    Near (0,0) (wordPos (readColor s) i) R ↔ Near s.pos (run s i).pos R := by
  rw [(frame_position s i).1]
  cases s.dir <;> simp only [Near,mag,addPoint,rotatePoint] <;> omega

theorem frame_eq (s : State) (i j : Nat) :
    wordPos (readColor s) i=wordPos (readColor s) j ↔ (run s i).pos=(run s j).pos := by
  rw [(frame_position s i).1,(frame_position s j).1]
  constructor
  · intro h;rw [h]
  · intro h
    have he := congrArg (fun p => rotatePoint (inverseRotation s.dir) (subPoint p s.pos)) h
    simpa only [subPoint_addPoint,rotatePoint_inverse] using he

private theorem landmarks :
    Covered s R n ↔ ∀ i, New (wordPos (readColor s)) R i → i<n := by
  constructor
  · intro h i hi
    obtain ⟨j,hj,he⟩ := h i ((frame_near s i).mp hi.1)
    exact Nat.lt_of_not_ge fun hn => hi.2 j (by omega) ((frame_eq s j i).mpr he)
  · intro h i hi
    obtain ⟨j,he,hl⟩ := exists_first_nat (fun j => (run s j).pos=(run s i).pos) ⟨i,rfl⟩
    refine ⟨j,h j ⟨(frame_near s j).mpr (he.symm ▸ hi),?_⟩,he⟩
    intro k hk hg
    exact hl k hk (((frame_eq s k j).mp hg).trans he)

theorem recurring_eq (hp : 0<P) (hh : HighwayFrom s 0 P v)
    (hx : ∀ i, i<P → xs[i]?=some (readColor s i)) : recurring P xs=readColor s := by
  funext i
  rw [recurring,hx _ (Nat.mod_lt i hp),repeats hh i]
  rfl

theorem deadline_iff (hp : 0<P) (hh : HighwayFrom s 0 P v)
    (hx : ∀ i, i<P → xs[i]?=some (readColor s i)) :
    deadline R P xs≤n ↔ Covered s R n := by
  have hm : ∀ q, q∈([]:List Point) ↔ ∃ j, j<0 ∧ wordPos (readColor s) j=q := by simp
  rw [deadline,recurring_eq hp hh hx,landmarks]
  have hl := watch_iff (w:=readColor s) (i:=0) (K:=P*(R+P/4+1)) (last:=0) (n:=n)
    (R:=R) hm
  rw [Nat.zero_add] at hl
  refine hl.trans ?_
  constructor
  · rintro ⟨_,h⟩ i hi
    have hw := near_bound hp hh ((frame_near s i).mp hi.1)
    have he : copies R P v ≤ R+P/4+1 :=
      Nat.succ_le_succ (Nat.div_le_self _ _)
    exact h i (Nat.zero_le _) (Nat.lt_of_lt_of_le hw (Nat.mul_le_mul_left _ he)) hi
  · exact fun h => ⟨Nat.zero_le _,fun i _ _ => h i⟩

theorem last_price (hp : 0<P) (hh : HighwayFrom s 0 P v)
    (hx : ∀ i, i<P → xs[i]?=some (readColor s i)) :
    deadline R P xs ≤ P*copies R P v :=
  (deadline_iff hp hh hx).mpr (fun i hi => ⟨i,near_bound hp hh hi,rfl⟩)

theorem certain_deadline (hp : 0<P) (hh : HighwayFrom s 0 P v) (hs : Local s R)
    (hx : ∀ i, i<P → xs[i]?=some (readColor s i)) :
    Certain s R n ↔ deadline R P xs≤n :=
  (certain_iff hs).trans (deadline_iff hp hh hx).symm

theorem positive_deadline (hp : 0<P) (hh : HighwayFrom s 0 P v) (hs : Local s R)
    (hx : ∀ i, i<P → xs[i]?=some (readColor s i)) (hn : P≤n) :
    Positive s R P n ↔ deadline R P xs≤n :=
  (positive_iff hs hp hh hn).trans (deadline_iff hp hh hx).symm

#print axioms frame_position
#print axioms frame_near
#print axioms frame_eq
#print axioms recurring_eq
#print axioms deadline_iff
#print axioms last_price
#print axioms certain_deadline
#print axioms positive_deadline
#eval [6,7,8,9,10,20,30].map fun R => (R, deadline R 104 highwayWord)
end LangtonsAnt.Oblique.Clock

/-!
# The leading coefficient is necessary

Choose a phase that maximizes some coordinate strictly increasing
along v. Its mth translated copy cannot have been reached in any
earlier block. Inside a radius large enough to include that copy,
one changed cell there defeats an early positive verdict.
-/
namespace LangtonsAnt.Oblique.Clock
open Chord Chord.Tripod

variable {s : State} {v : Point} {R P m n : Nat} {xs : List Bool}

private theorem increasing (hv : v≠(0,0)) :
    ∃ f : Point → Int, ∃ c : Int, 0<c ∧ ∀ p, f (addPoint p v)=f p+c := by
  by_cases hx : v.1=0
  · have hy : v.2≠0 := fun h => hv (Prod.ext hx h)
    by_cases he : 0<v.2
    · exact ⟨Prod.snd,v.2,he,fun _ => rfl⟩
    · exact ⟨fun p => -p.2,-v.2,by omega,fun p => by simp only [addPoint] <;> omega⟩
  · by_cases he : 0<v.1
    · exact ⟨Prod.fst,v.1,he,fun _ => rfl⟩
    · exact ⟨fun p => -p.1,-v.1,by omega,fun p => by simp only [addPoint] <;> omega⟩

theorem new_phase (hp : 0<P) (h : HighwayFrom s 0 P v) :
    ∃ j, j<P ∧ ∀ m, ¬Seen s (P*m) (run s (j+P*m)).pos := by
  obtain ⟨f,c,hc,hf⟩ := increasing (h.drift_ne_zero hp)
  let a := fun j => f (run s j).pos
  let ys := (List.range P).map a
  have hm (x : Int) : x∈ys ↔ ∃ j, j<P ∧ a j=x := by
    simp only [ys,List.mem_map,List.mem_range]
  have hn : ys≠[] := by
    intro he
    have hx := (hm _).mpr ⟨0,hp,rfl⟩
    rw [he] at hx
    contradiction
  obtain ⟨j,hj,he⟩ := (hm _).mp (List.max_mem hn)
  have move (i k : Nat) : a (i+P*k)=a i+(k:Int)*c := by
    induction k with
    | zero => simp
    | succ k ih =>
      have stepHi (r : Nat) : a (r+P)=a r+c := by
        have hr : (run s (r+P)).pos=addPoint (run s r).pos v := (h r (Nat.zero_le _)).1
        unfold a
        rw [hr,hf]
      rw [Nat.mul_succ,←Nat.add_assoc,stepHi,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]
      omega
  refine ⟨j,hj,?_⟩
  rintro m ⟨i,hi,eq⟩
  have hu : a (i%P)≤a j := by
    rw [he]
    exact List.le_max_of_mem ((hm _).mpr ⟨i%P,Nat.mod_lt _ hp,rfl⟩)
  have hk : i/P<m := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [Nat.mul_comm m])
  have hs := Int.mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hk) hc
  have hb := move (i%P) (i/P)
  rw [Nat.mod_add_div] at hb
  have hz : a i=a (j+P*m) := congrArg f eq
  rw [move j m] at hz
  omega

private theorem in_price (h : HighwayFrom s 0 P v) (hm : P/2+m*speed v≤R)
    {j : Nat} (hj : j<P) : Near s.pos (run s (j+P*m)).pos R := by
  have hz := Tripod.close (T:=0) (P:=P) (i:=0) (j:=j) s
    (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega)
  rw [run_zero] at hz
  have hx : ((m:Int)*v.1).natAbs≤m*speed v := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (Nat.le_max_left _ _)
  have hy : ((m:Int)*v.2).natAbs≤m*speed v := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
  rw [(repeat_shift h m j (Nat.zero_le _)).1]
  simp only [Near,mag,times] at hz ⊢
  omega

theorem deadline_lower (hp : 0<P) (hh : HighwayFrom s 0 P v)
    (hx : ∀ i, i<P → xs[i]?=some (readColor s i)) (hm : P/2+m*speed v≤R) :
    P*m<deadline R P xs := by
  apply Nat.lt_of_not_ge
  intro hn
  have hc := (deadline_iff hp hh hx).mp hn
  obtain ⟨j,hj,hnew⟩ := new_phase hp hh
  exact hnew m (hc _ (in_price hh hm hj))

theorem radius_sandwich (hp : 0<P) (hh : HighwayFrom s 0 P v)
    (hx : ∀ i, i<P → xs[i]?=some (readColor s i)) :
    P*((R-P/2)/speed v)<deadline R P xs ∧
    deadline R P xs≤P*((R+P/4)/speed v+1) := by
  refine ⟨?_,last_price hp hh hx⟩
  by_cases hr : P/2≤R
  · apply deadline_lower hp hh hx
    have := Nat.div_mul_le_self (R-P/2) (speed v)
    omega
  · rw [Nat.sub_eq_zero_of_le (by omega : R≤P/2),Nat.zero_div,Nat.mul_zero]
    apply Nat.lt_of_not_ge
    intro he
    have hc := (deadline_iff hp hh hx).mp he
    obtain ⟨j,hj,_⟩ := hc 0 (by simp [Near,mag])
    omega

#print axioms new_phase
#print axioms deadline_lower
#print axioms radius_sandwich
end LangtonsAnt.Oblique.Clock

/-!
# Later entrances and competing clocks

The support bound still refers to the original ant and original
board. Nothing about a translated black set is assumed.
-/
namespace LangtonsAnt.Oblique.Clock
open Chord Chord.Tripod

def delayed (T P : Nat) (xs : List Bool) (i : Nat) : Bool :=
  if i<T then xs[i]?.getD false else xs[T+(i-T)%P]?.getD false

def lateDeadline (R T P : Nat) (xs : List Bool) : Nat :=
  watch R (delayed T P xs) (T + P*(laterRadius R T+P/4+1)) 0 (0,0) .north [] 0

def Lag (T P : Nat) (s : State) : Prop := ∃ v, HighwayFrom s T P v

def Within (T K : Nat) (s : State) : Prop := ∃ P, 0<P ∧ P≤K ∧ Lag T P s

variable {s t : State} {v u : Point} {P Q R T K n i : Nat} {xs : List Bool}

theorem reduce (hh : HighwayFrom s T P v) (hi : T≤i) :
    readColor s i=readColor s (T+(i-T)%P) := by
  have hw := (repeat_shift hh ((i-T)/P)).reads_periodic
    (n:=T+(i-T)%P) (by omega)
  rw [Nat.add_assoc,Nat.mod_add_div,Nat.add_sub_of_le hi] at hw
  exact hw

theorem delayed_eq (hp : 0<P) (hh : HighwayFrom s T P v)
    (hx : ∀ j, j<T+P → xs[j]?=some (readColor s j)) :
    delayed T P xs=readColor s := by
  funext j
  unfold delayed
  split
  next hj => rw [hx j (by omega)];rfl
  next hj =>
    have hm := Nat.mod_lt (j-T) hp
    rw [hx _ (by omega),reduce hh (Nat.le_of_not_lt hj)]
    rfl

theorem near_late (hp : 0<P) (hh : HighwayFrom s T P v)
    (hi : Near s.pos (run s i).pos R) :
    i<T + P*copies (laterRadius R T) P v := by
  by_cases h : i<T
  · omega
  obtain ⟨j,rfl⟩ := Nat.le.dest (Nat.le_of_not_lt h)
  have hg : HighwayFrom (run s T) 0 P v := by
    intro j _
    simp only [←run_add,←Nat.add_assoc]
    exact hh (T+j) (by omega)
  have hw := Tripod.close (T:=0) (P:=T+1) (i:=0) (j:=T) s
    (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega)
  rw [run_zero] at hw
  have hn : Near (run s T).pos (run (run s T) j).pos (laterRadius R T) := by
    rw [←run_add]
    simp only [Near,mag,laterRadius] at hw hi ⊢
    omega
  exact Nat.add_lt_add_left (near_bound hp hg hn) T

theorem late_iff (hp : 0<P) (hh : HighwayFrom s T P v)
    (hx : ∀ j, j<T+P → xs[j]?=some (readColor s j)) :
    lateDeadline R T P xs≤n ↔ Covered s R n := by
  have hm : ∀ q, q∈([]:List Point) ↔ ∃ j, j<0 ∧ wordPos (readColor s) j=q := by simp
  rw [lateDeadline,delayed_eq hp hh hx,landmarks]
  have hl := watch_iff (w:=readColor s) (i:=0)
    (K:=T+P*(laterRadius R T+P/4+1)) (last:=0) (n:=n) (R:=R) hm
  rw [Nat.zero_add] at hl
  refine hl.trans ?_
  constructor
  · rintro ⟨_,h⟩ i hi
    have hw := near_late hp hh ((frame_near s i).mp hi.1)
    have he : copies (laterRadius R T) P v≤laterRadius R T+P/4+1 :=
      Nat.succ_le_succ (Nat.div_le_self _ _)
    exact h i (Nat.zero_le _)
      (Nat.lt_of_lt_of_le hw (Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _)) hi
  · exact fun h => ⟨Nat.zero_le _,fun i _ _ => h i⟩

theorem one_block (hp : 0<P) (hh : HighwayFrom s T P v)
    (hg : HighwayFrom t T P u) (hn : T+P≤n) (he : Same s t n) :
    ∀ i, readColor s i=readColor t i := by
  intro i
  by_cases hi : T≤i
  · rw [reduce hh hi,reduce hg hi]
    have := Nat.mod_lt (i-T) hp
    exact he _ (by omega)
  · exact he i (by omega)

/-- Agreement through the two block lengths identifies the full word
without first determining which proposed period is primitive. -/
theorem two_blocks (hp : 0<P) (hq : 0<Q) (hh : HighwayFrom s T P v)
    (hg : HighwayFrom t T Q u) (hn : T+P+Q≤n) (he : Same s t n) :
    ∀ i, readColor s i=readColor t i := by
  have hr : Reads s T Q := by
    intro i hi
    let j := T+(i-T)%P
    let k := (i-T)/P
    have hj : T≤j := by unfold j;omega
    have hk : j+P*k=i := by unfold j k;rw [Nat.add_assoc,Nat.mod_add_div,Nat.add_sub_of_le hi]
    have h₀ := (repeat_shift hh k).reads_periodic (n:=j+Q) (by omega)
    have h₁ := (repeat_shift hh k).reads_periodic (n:=j) hj
    rw [show j+Q+P*k=i+Q by omega] at h₀
    rw [hk] at h₁
    have hz : j<T+P := by unfold j;have := Nat.mod_lt (i-T) hp;omega
    rw [h₀,h₁,he (j+Q) (by omega),he j (by omega),hg.reads_periodic hj]
  obtain ⟨w,hw⟩ := hr.highway
  exact one_block hq hw hg (by omega) he

theorem late_positive (hp : 0<P) (hh : HighwayFrom s T P v) (hs : Local s R)
    (hx : ∀ j, j<T+P → xs[j]?=some (readColor s j)) (hn : T+P≤n) :
    (∀ t, Local t R → Same s t n → Lag T P t) ↔ lateDeadline R T P xs≤n := by
  rw [late_iff hp hh hx,←certain_iff hs]
  constructor
  · intro h t ht he
    obtain ⟨u,hg⟩ := h t ht he
    exact one_block hp hh hg hn he
  · intro h t ht he
    have hc := h t ht he
    apply reads_iff.mp
    intro i hi
    rw [←hc,←hc,hh.reads_periodic hi]

theorem family_positive (hp : 0<P) (hk : P≤K) (hh : HighwayFrom s T P v) (hs : Local s R)
    (hx : ∀ j, j<T+P → xs[j]?=some (readColor s j)) (hn : T+P+K≤n) :
    (∀ t, Local t R → Same s t n → Within T K t) ↔ lateDeadline R T P xs≤n := by
  rw [←late_positive hp hh hs hx (by omega : T+P≤n)]
  constructor
  · intro h t ht he
    obtain ⟨Q,hq,hk',u,hg⟩ := h t ht he
    have hc := two_blocks hp hq hh hg (by omega) he
    apply reads_iff.mp
    intro i hi
    rw [←hc,←hc,hh.reads_periodic hi]
  · exact fun h t ht he => ⟨P,hp,hk,h t ht he⟩

#print axioms near_late
#print axioms late_iff
#print axioms one_block
#print axioms two_blocks
#print axioms late_positive
#print axioms family_positive
end LangtonsAnt.Oblique.Clock
