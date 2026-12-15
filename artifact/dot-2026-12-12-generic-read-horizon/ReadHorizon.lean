import CanonicalClock
import ChordTripod

/-!
# Finite read comparisons already remove spurious rotations

A prefix repeated with lag P can, a priori, rotate the pose by a
quarter or half turn at each block. Four complete blocks of pairwise
comparisons suffice to rule this out, on any board.
-/
namespace LangtonsAnt.Oblique.Clock
open Footprint

def Echo (s : State) (P N : Nat) : Prop :=
  ∀ i, i<N → readColor s (i+P)=readColor s i

variable {s r : State} {P n N i : Nat} {d : Direction} {v : Point}

theorem Echo.take (h : Echo s P N) (hn : n≤N) : Echo s P n :=
  fun i hi => h i (by omega)

theorem Echo.matching (h : Echo s P N) (hm : Match r (run s P))
    (hr : ∀ j, readColor r j=readColor s j) (hi : i≤N) :
    Match (run r i) (run (run s P) i) := by
  induction i with
  | zero => exact hm
  | succ i ih =>
    have he := ih (by omega)
    apply advance he
    have hj := (hr i).trans (h i (by omega)).symm
    rw [Nat.add_comm i P] at hj
    unfold readColor at hj
    rw [run_add,←he.1] at hj
    exact hj

private def turnAt (v : Point) (d : Direction) (p : Point) :=
  addPoint v (rotatePoint d p)

private theorem spin (hd : d≠.north) (p : Point) :
    turnAt v d (turnAt v d (turnAt v d (turnAt v d p)))=p := by
  cases d <;> first | contradiction |
    (apply Prod.ext <;> simp only [turnAt,addPoint,rotatePoint] <;> omega)

/-- Under agreement up to this time the current observation still
belongs to the first four blocks. No claim about later agreement
is needed to make this inference. -/
private theorem inside (hp : 0<P) (hd : d≠.north)
    (h : ∀ j, j<i → (run r (j+P)).pos=turnAt v d (run r j).pos) :
    ∃ k, k<P*4 ∧ (run r i).pos=(run r k).pos := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i<P*4
    · exact ⟨i,hi,rfl⟩
    let j := i-P*4
    have hj : j+P+P+P+P=i := by unfold j;omega
    obtain ⟨k,hk,he⟩ := ih j (by omega) (fun l hl => h l (by omega))
    refine ⟨k,hk,?_⟩
    rw [←hj,h (j+P+P+P) (by omega),h (j+P+P) (by omega),h (j+P) (by omega),
      h j (by omega),spin hd,he]

private theorem loops (hp : 0<P) (hd : d≠.north)
    (hr : ∀ i, (run r i).pos=turnAt v d (run s i).pos)
    (hm : ∀ i, i≤P*4 → Match (run r i) (run (run s P) i)) :
    ∀ i, Match (run r i) (run (run s P) i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => exact hm 0 (by omega)
    | succ i =>
      apply advance (ih i (by omega))
      apply (agree (n:=i) (fun j hj => ih j (by omega)) _).mpr
      have hs (j : Nat) (hj : j<i) :
          (run r (j+P)).pos=turnAt v d (run r j).pos := by
        rw [hr (j+P),(ih j (by omega)).1,←run_add,Nat.add_comm P j]
      obtain ⟨k,hk,he⟩ := inside hp hd hs
      rw [he]
      apply (agree (n:=k) (fun j hj => hm j (by omega)) _).mp
      exact read (hm k (by omega)) (hm (k+1) (by omega))

private theorem choose_turn (a b : Direction) : ∃ z, rotateDir z a=b := by
  cases a <;> cases b <;>
    first | exact ⟨.north,rfl⟩ | exact ⟨.east,rfl⟩ | exact ⟨.south,rfl⟩ | exact ⟨.west,rfl⟩

theorem Echo.heading (h : Echo s P N) (hp : 0<P) (hn : P*4≤N) :
    (run s P).dir=s.dir := by
  obtain ⟨d,he⟩ := choose_turn s.dir (run s P).dir
  by_cases hd : d=.north
  · subst d;exact he.symm
  let v := subPoint (run s P).pos (rotatePoint d s.pos)
  let r := translate v (rotateState d s)
  have hm : Match r (run s P) := by
    refine ⟨?_,he⟩
    change addPoint v (rotatePoint d s.pos)=(run s P).pos
    apply Prod.ext <;> simp only [v,addPoint,subPoint] <;> omega
  have hr (j : Nat) : readColor r j=readColor s j := by
    unfold r;rw [translate_readColor,rotate_readColor]
  have ha (i : Nat) : (run r i).pos=turnAt v d (run s i).pos := by
    unfold r;rw [translate_run,rotate_run];rfl
  have h₀ := loops hp hd ha (fun _ hi => (h.take hn).matching hm hr hi)
  have ht : Reads s 0 P := by
    intro i _
    have hi := read (h₀ i) (h₀ (i+1))
    have hy : readColor r i=readColor (run s P) i := by
      unfold readColor;rw [←(h₀ i).1];exact hi
    rw [hr] at hy
    rw [Nat.add_comm i P]
    unfold readColor at hy ⊢
    rw [run_add]
    exact hy.symm
  obtain ⟨w,hw⟩ := ht.highway
  have hv := (hw 0 (by omega)).2
  rw [Nat.zero_add] at hv
  exact hv

#print axioms Echo.matching
#print axioms Echo.heading
end LangtonsAnt.Oblique.Clock

/-!
# How far can a relevant translated ray reach a finite support?

Consider the two complementary paths between two phases of one block.
Their lengths sum to P. In either coordinate the two displacements
therefore have total absolute value at most floor(P/2)+1. This keeps
the P term in the sufficient number of comparisons near P/4.
-/
namespace LangtonsAnt.Oblique.Clock
open Footprint Chord Chord.Tripod

def speed (v : Point) := max v.1.natAbs v.2.natAbs

def Local (s : State) (R : Nat) : Prop :=
  ∀ p, s.board p=true → Near s.pos p R

private def Arc (v u q : Point) (P : Nat) : Prop :=
  mag (2*(q.1-u.1)-v.1)≤(P/2+1:Nat) ∧ mag (2*(q.2-u.2)-v.2)≤(P/2+1:Nat)

variable {s : State} {P i j R k : Nat} {u q v : Point}

private theorem part (s : State) {i j : Nat} (h : i≤j) :
    Near (run s i).pos (run s j).pos ((j-i+1)/2) :=
  Tripod.close (T:=i) (P:=j-i+1) s (Nat.le_refl _) h (by omega) (by omega)

private theorem arc (s : State) (h : ∀ i, i<P → (run s (i+P)).pos=addPoint v (run s i).pos)
    (hij : i≤j) (hj : j<P) : Arc v (run s i).pos (run s j).pos P := by
  have h₀ := part s hij
  have h₁ := part s (show j≤i+P by omega)
  rw [h i (by omega)] at h₁
  simp only [Arc,Near,mag,addPoint] at h₀ h₁ ⊢
  constructor <;> omega

private theorem Arc.complement (h : Arc v u q P) : Arc v q (addPoint v u) P := by
  simp only [Arc,mag,addPoint] at h ⊢
  constructor <;> omega

private theorem one_price {u q v : Int}
    (h : mag (2*(q-u)-v)≤(P/2+1:Nat))
    (e : mag (q+(k:Int)*v-u)≤R) : (2*k+1)*v.natAbs ≤ 2*R+P/2+1 := by
  have hw : (((2*k+1:Nat):Int)*v).natAbs≤2*R+P/2+1 := by
    rw [Int.natCast_add,Int.natCast_mul]
    change ((2*(k:Int)+1)*v).natAbs≤2*R+P/2+1
    rw [Int.add_mul,Int.mul_assoc,Int.one_mul]
    unfold mag at h e
    omega
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hw
  exact hw

private theorem Arc.price (h : Arc v u q P) (h₀ : Near u (ray v q k) R) :
    (2*k+1)*speed v ≤ 2*R+P/2+1 := by
  unfold speed
  rcases Nat.le_total v.1.natAbs v.2.natAbs with he|he
  · rw [Nat.max_eq_right he]
    exact one_price h.2 h₀.2
  · rw [Nat.max_eq_left he]
    exact one_price h.1 h₀.1

private theorem shifted (v p : Point) (k : Nat) :
    ray v (addPoint v p) k=ray v p (k+1) := by
  rw [more]
  apply Prod.ext <;> simp only [ray,addPoint] <;> omega

/-- If a comparison at the kth translated copy of a phase can still
see an old point visited by the first block, k is small. -/
private theorem visit_price (h : ∀ i, i<P → (run s (i+P)).pos=addPoint v (run s i).pos)
    (hi : i<P) (hj : j<P) (he : (run s j).pos=ray v (run s i).pos (k+1)) :
    (2*k+1)*speed v ≤ P/2+1 := by
  have hz (u : Point) : Near u u 0 := by simp [Near,mag]
  rcases Nat.le_total i j with hij|hji
  · have h₀ := (arc s h hij hj).complement
    have hw : Near (run s j).pos (ray v (addPoint v (run s i).pos) k) 0 := by
      rw [shifted,he]
      exact hz _
    simpa using h₀.price hw
  · have h₀ := arc s h hji hi
    have hw : Near (run s j).pos (ray v (run s i).pos (k+1)) 0 := by
      rw [he]
      exact hz _
    have hl := Nat.mul_le_mul_right (speed v) (show 2*k+1≤2*(k+1)+1 by omega)
    have := h₀.price hw
    omega

private theorem untouched {p : Point}
    (h : ∀ j, j<P → (run s j).pos≠p) : (run s P).board p=s.board p := by
  induction P with
  | zero => rfl
  | succ P ih =>
    have he : p≠(run s P).pos := Ne.symm (h P (by omega))
    simp only [run_succ,step,flip,ite_eq_right he]
    exact ih (fun j hj => h j (by omega))

set_option maxHeartbeats 600000 in
/-- Past this price both boards have to be white at the corresponding
future test point, regardless of what happens beyond the sample. -/
theorem ray_white (hl : Local s R)
    (h : ∀ i, i<P → (run s (i+P)).pos=addPoint v (run s i).pos)
    (hi : i<P) (hk : 2*R+P/2+1 < (2*k+1)*speed v) :
    let p := ray v (run (translate v s) i).pos k
    (translate v s).board p=false ∧ (run s P).board p=false := by
  rw [translate_run]
  change (translate v s).board (ray v (addPoint v (run s i).pos) k)=false ∧
    (run s P).board (ray v (addPoint v (run s i).pos) k)=false
  rw [shifted]
  have ha := arc (P:=P) (i:=0) (j:=i) (v:=v) s h (Nat.zero_le i) hi
  rw [run_zero] at ha
  have black (m : Nat) (hm : k≤m) : s.board (ray v (run s i).pos m)=false := by
    apply Bool.eq_false_iff.mpr
    intro hb
    have hp := Arc.price (k:=m) (R:=R) ha (hl _ hb)
    have he := Nat.mul_le_mul_right (speed v) (show 2*k+1≤2*m+1 by omega)
    omega
  constructor
  · rw [more]
    change s.board (subPoint (addPoint v (ray v (run s i).pos k)) v)=false
    rw [subPoint_addPoint]
    exact black k (by omega)
  · have hu (j : Nat) (hj : j<P) : (run s j).pos≠ray v (run s i).pos (k+1) := by
      intro he
      have := visit_price (i:=i) (j:=j) (k:=k) h hi hj he
      omega
    rw [untouched hu]
    exact black (k+1) (by omega)

def laterRadius (R T : Nat) := R+(T+1)/2

theorem Local.later (h : Local s R) (T : Nat) :
    Local (run s T) (laterRadius R T) := by
  intro p hp
  have h₀ := part s (Nat.zero_le T)
  apply Classical.byContradiction
  intro hn
  have hu (j : Nat) (hj : j<T) : (run s j).pos≠p := by
    intro he
    have h₁ := part s (Nat.le_of_lt hj)
    rw [he] at h₁
    simp only [Near,mag,laterRadius] at h₁ hn
    omega
  rw [untouched hu] at hp
  have h₁ := h p hp
  rw [run_zero] at h₀
  simp only [Near,mag,laterRadius] at h₁ h₀ hn
  omega

#print axioms Local.later
#print axioms ray_white
end LangtonsAnt.Oblique.Clock

/-!
# A priori finite horizon

No positive translating tail is assumed. A fixed square enclosing
the initial support suffices, with no need for an exact count of
its black cells. The zero period case is tautological and the API
below concerns positive lag.
-/
namespace LangtonsAnt.Oblique.Clock
open Footprint Chord.Tripod

variable {s : State} {P R n N i k l : Nat} {v : Point}

def offsetAt (s : State) (P : Nat) : Point :=
  subPoint (run s P).pos s.pos

def copies (R P : Nat) (v : Point) : Nat :=
  (R+P/4)/speed v + 1

def length (R P : Nat) := P * max 4 (R+P/4+1)

private theorem source (hd : (run s P).dir=s.dir) :
    Match (translate (offsetAt s P) s) (run s P) := by
  refine ⟨?_,hd.symm⟩
  apply Prod.ext <;> simp only [translate,offsetAt,addPoint,subPoint] <;> omega

private theorem in_sample
    (ha : ∀ i, i≤N → Match (run (translate v s) i) (run (run s P) i))
    (hn : i+P*k < N) :
    (run (translate v s) (i+P*k)).pos=ray v (run (translate v s) i).pos k := by
  induction k with
  | zero => rw [zero,Nat.mul_zero,Nat.add_zero]
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc] at hn ⊢
    rw [next_pos (ha _ (by omega)),ih (by omega),more]

private theorem paid
    (ha : ∀ i, i≤N → Match (run (translate v s) i) (run (run s P) i))
    (hn : i+P*k < N) :
    let p := ray v (run (translate v s) i).pos k
    (translate v s).board p=(run s P).board p := by
  dsimp only
  rw [←in_sample ha hn]
  apply (agree (n:=i+P*k) (fun j hj => ha j (by omega)) _).mp
  exact Footprint.read (ha (i+P*k) (by omega)) (ha (i+P*k+1) (by omega))

theorem speed_pos (hv : v≠(0,0)) : 0<speed v := by
  unfold speed
  apply Nat.pos_of_ne_zero
  intro he
  exact hv (Prod.ext (by omega) (by omega))

private theorem behind (hv : v≠(0,0)) (hk : copies R P v≤k) :
    2*R+P/2+1 < (2*k+1)*speed v := by
  have hs := speed_pos hv
  have he : R+P/4 < k*speed v := (Nat.div_lt_iff_lt_mul hs).mp hk
  rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
  omega


/-- Every possible query inside the R-box, not just every first hit,
has an explicit upper deadline depending on the actual speed.
The displayed upper deadline need not be attained. -/
theorem near_bound (hp : 0<P) (h : HighwayFrom s 0 P v)
    (hi : Near s.pos (run s i).pos R) : i<P*copies R P v := by
  have ha (j : Nat) (_ : j<P) : (run s (j+P)).pos=addPoint v (run s j).pos := by
    rw [(h j (Nat.zero_le _)).1]
    apply Prod.ext <;> simp only [addPoint] <;> omega
  have he : (run s i).pos=ray v (run s (i%P)).pos (i/P) := by
    have hw := (repeat_shift h (i/P) (i%P) (Nat.zero_le _)).1
    rw [Nat.mod_add_div] at hw
    exact hw
  rw [he] at hi
  have harc := arc (P:=P) (i:=0) (j:=i%P) (v:=v) s ha (Nat.zero_le (i%P)) (Nat.mod_lt i hp)
  rw [run_zero] at harc
  have hm := Arc.price (k:=i/P) (R:=R) harc hi
  have hl : i/P<copies R P v := by
    apply Nat.lt_of_not_ge
    intro hn
    exact Nat.not_lt.mpr hm (behind (h.drift_ne_zero hp) hn)
  rw [Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul hp).mp hl

#print axioms near_bound

/-- Fast variant, when the displacement and heading after one block
are available as extra observations. -/
theorem Echo.lock (h : Echo s P N) (hp : 0<P) (hs : Local s R)
    (hd : (run s P).dir=s.dir) (hn : P*copies R P (offsetAt s P)≤N) :
    HighwayFrom s 0 P (offsetAt s P) := by
  let v := offsetAt s P
  have hP : P≤N := Nat.le_trans (Nat.le_mul_of_pos_right _
    (show 0<copies R P v from Nat.succ_pos _)) hn
  have hm : Match (translate v s) (run s P) := source hd
  have ha : ∀ i, i≤N → Match (run (translate v s) i) (run (run s P) i) :=
    fun _ hi => h.matching hm (translate_readColor v s) hi
  have he (i : Nat) (hi : i<P) : (run s (i+P)).pos=addPoint v (run s i).pos := by
    have eq := (ha i (by omega)).1
    rw [translate_run,←run_add,Nat.add_comm P i] at eq
    exact eq.symm
  apply (physical hp).mpr
  refine ⟨hm,?_⟩
  rintro p ⟨i,k,hi,rfl⟩
  by_cases hv : v=(0,0)
  · have eq : ray v (run (translate v s) i).pos k=ray v (run (translate v s) i).pos 0 := by
      simp [hv,ray]
    change (translate v s).board (ray v (run (translate v s) i).pos k)=
      (run s P).board (ray v (run (translate v s) i).pos k)
    rw [eq]
    exact paid ha (by simpa using Nat.lt_of_lt_of_le hi hP : i+P*0<N)
  by_cases hk : k<copies R P v
  · have hw := Nat.mul_le_mul_left P (show k+1≤copies R P v from hk)
    rw [Nat.mul_succ] at hw
    change P*copies R P v≤N at hn
    exact paid ha (by omega : i+P*k<N)
  · have hw := ray_white hs he hi (behind hv (Nat.le_of_not_lt hk))
    exact hw.1.trans hw.2.symm

theorem Echo.force (h : Echo s P (length R P)) (hp : 0<P) (hs : Local s R) :
    HighwayFrom s 0 P (offsetAt s P) := by
  have hd := h.heading hp (Nat.mul_le_mul_left P (Nat.le_max_left _ _))
  have hc : copies R P (offsetAt s P)≤max 4 (R+P/4+1) :=
    Nat.le_trans (Nat.succ_le_succ (Nat.div_le_self _ _)) (Nat.le_max_right _ _)
  exact h.lock hp hs hd (Nat.mul_le_mul_left _ hc)

theorem window_iff (hp : 0<P) (hs : Local s R) :
    Echo s P (length R P) ↔ Reads s 0 P :=
  ⟨fun h => reads_iff.mpr ⟨_,h.force hp hs⟩,fun h i _ => h i (Nat.zero_le _)⟩

def test (R P : Nat) (xs : List Bool) : Bool :=
  decide (length R P + P≤xs.length) &&
    (List.range (length R P)).all fun i => xs[i+P]? == xs[i]?

theorem test_iff {xs : List Bool} (hp : 0<P) (hs : Local s R)
    (hl : length R P+P≤xs.length)
    (hr : ∀ i, i<length R P+P → xs[i]?=some (readColor s i)) :
    test R P xs=true ↔ ∃ v, HighwayFrom s 0 P v := by
  rw [←reads_iff,←window_iff hp hs]
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,hl,true_and,List.all_eq_true,
    List.mem_range,beq_iff_eq]
  constructor
  · intro h i hi
    have he := h i hi
    rw [hr _ (by omega),hr _ (by omega)] at he
    exact Option.some.inj he
  · intro h i hi
    rw [hr _ (by omega),hr _ (by omega),h i hi]

#print axioms Echo.lock
#print axioms Echo.force
#print axioms window_iff
#print axioms test_iff
end LangtonsAnt.Oblique.Clock



/-!
# A binary read tape recovers the exact primitive clock in a bounded box

The observer knows three numbers: a radius R enclosing every initially
black point about the initial ant, a maximum onset T, and a maximum
period K. No initial heading, starting coordinates, board or actual
periodic future enter the algorithm. The tape is promised to contain
a genuine prefix; unphysical words are outside the specification.
-/
namespace LangtonsAnt.Oblique.Clock

def expense (R T K : Nat) := T + length (laterRadius R T) K + K

structure Sample (s : State) (R T K : Nat) (xs : List Bool) : Prop where
  localBox : Local s R
  enough : expense R T K≤xs.length
  entries : ∀ i, i<expense R T K → xs[i]?=some (readColor s i)

def probe (R T K : Nat) (xs : List Bool) :=
  (List.range' 1 K).find? (fun P => test (laterRadius R T) P (xs.drop T))

/-- Scan backward to the most recent mismatching pair. -/
def repair (P : Nat) (xs : List Bool) : Nat → Nat
  | 0 => 0
  | i+1 => if xs[i+P]?=xs[i]? then repair P xs i else i+1

def recover (R T K : Nat) (xs : List Bool) : Option (Nat × Nat) :=
  (probe R T K xs).map fun P => (repair P xs T,P)

variable {s : State} {R T K t P Q i : Nat} {xs : List Bool} {v : Point}

theorem Sample.period (h : Sample s R T K xs) (hp : 0<P) (hk : P≤K) :
    test (laterRadius R T) P (xs.drop T)=true ↔ Reads s T P := by
  have h₀ : length (laterRadius R T) P≤length (laterRadius R T) K := by
    unfold length
    exact Nat.mul_le_mul hk (by omega)
  have h₁ := h.enough
  unfold expense at h₁
  have hl : length (laterRadius R T) P+P≤(xs.drop T).length := by
    rw [List.length_drop];omega
  have hr (j : Nat) (hj : j<length (laterRadius R T) P+P) :
      (xs.drop T)[j]?=some (readColor (run s T) j) := by
    rw [List.getElem?_drop,h.entries _ (by unfold expense;omega)]
    unfold readColor
    rw [run_add]
  rw [test_iff hp (h.localBox.later T) hl hr,←reads_iff]
  constructor
  · intro he j hj
    obtain ⟨i,rfl⟩ := Nat.le.dest hj
    have hi := he i (Nat.zero_le _)
    unfold readColor at hi ⊢
    simpa only [←run_add,Nat.add_assoc] using hi
  · intro he j _
    have hj := he (T+j) (by omega)
    unfold readColor at hj ⊢
    simpa only [←run_add,Nat.add_assoc] using hj

theorem Sample.probe_iff (h : Sample s R T K xs) :
    probe R T K xs=some P ↔
      0<P ∧ P≤K ∧ Reads s T P ∧ ∀ Q, 0<Q → Q<P → ¬Reads s T Q := by
  rw [probe,List.find?_range'_eq_some,List.mem_range'_1]
  constructor
  · rintro ⟨he,⟨h₁,h₂⟩,hl⟩
    refine ⟨h₁,by omega,(h.period h₁ (by omega)).mp he,?_⟩
    intro Q hq hs hg
    have hu := hl Q hq hs
    have hw := (h.period hq (by omega)).mpr hg
    rw [hw] at hu
    contradiction
  · rintro ⟨hp,hk,hr,hl⟩
    refine ⟨(h.period hp hk).mpr hr,⟨hp,by omega⟩,?_⟩
    intro Q hq hs
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr fun he => hl Q hq hs ((h.period hq (by omega)).mp he)

private theorem repair_spec (hr : Reads s i P)
    (hx : ∀ j, j<i+P → xs[j]?=some (readColor s j)) :
    repair P xs i≤t ↔ Reads s t P := by
  induction i with
  | zero => exact ⟨fun _ j _ => hr j (Nat.zero_le _),fun _ => Nat.zero_le _⟩
  | succ i ih =>
    rw [repair,hx (i+P) (by omega),hx i (by omega)]
    split
    next h =>
      apply ih _ (fun j hj => hx j (by omega))
      intro j hj
      by_cases he : j=i
      · subst j
        exact Option.some.inj h
      · exact hr j (by omega)
    next h =>
      constructor
      · exact fun ht j hj => hr j (by omega)
      · intro h'
        apply Nat.le_of_not_lt
        intro ht
        exact h (congrArg some (h' i (by omega)))

theorem Sample.repair_iff (h : Sample s R T K xs) (hk : P≤K) (hr : Reads s T P) :
    repair P xs T≤t ↔ Reads s t P :=
  repair_spec hr fun j hj => h.entries j (by unfold expense;omega)

theorem Sample.extract (h : Sample s R T K xs) (he : probe R T K xs=some P) :
    repair P xs T≤T ∧ P≤K ∧ ∃ v, Fundamental s (repair P xs T) P v := by
  obtain ⟨hp,hk,hr,hl⟩ := h.probe_iff.mp he
  have ht : repair P xs T≤T := (h.repair_iff hk hr).mpr hr
  have ha : Reads s (repair P xs T) P := (h.repair_iff hk hr).mp (Nat.le_refl _)
  obtain ⟨v,hv⟩ := ha.highway
  obtain ⟨u,hu⟩ := hr.highway
  refine ⟨ht,hk,v,hp,hv,?_,?_⟩
  · intro t Q w hq g
    exact (h.repair_iff hk hr).mpr (reads_iff.mpr ⟨v,pull g hq hv⟩)
  · intro t Q w hq g
    apply Nat.le_of_not_lt
    intro hq'
    exact hl Q hq hq' (reads_iff.mpr ⟨w,pull hu hp g⟩)

theorem Sample.recover_iff (h : Sample s R T K xs) :
    recover R T K xs=some (t,P) ↔ t≤T ∧ P≤K ∧ ∃ v, Fundamental s t P v := by
  constructor
  · intro he
    unfold recover at he
    cases hh : probe R T K xs with
    | none => rw [hh] at he;contradiction
    | some Q =>
      rw [hh,Option.map_some] at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact h.extract hh
  · rintro ⟨ht,hk,v,g⟩
    have hr : Reads s T P := fun j hj => g.shift.reads_periodic (by omega)
    have he : probe R T K xs=some P := by
      apply h.probe_iff.mpr
      refine ⟨g.pos,hk,hr,?_⟩
      intro Q hq hl hq'
      obtain ⟨w,hw⟩ := hq'.highway
      exact Nat.not_lt.mpr (g.least _ _ _ hq hw) hl
    obtain ⟨_,_,w,hw⟩ := h.extract he
    rw [recover,he,Option.map_some,(hw.eq g).1]

theorem Sample.none_iff (h : Sample s R T K xs) :
    recover R T K xs=none ↔
      ¬∃ t P v, t≤T ∧ 0<P ∧ P≤K ∧ HighwayFrom s t P v := by
  constructor
  · rintro he ⟨t,P,v,ht,hp,hk,g⟩
    obtain ⟨u,Q,w,hw⟩ := fundamental_of g hp
    have hg : recover R T K xs=some (u,Q) := h.recover_iff.mpr
      ⟨Nat.le_trans (hw.entry t P v hp g) ht,Nat.le_trans (hw.least t P v hp g) hk,w,hw⟩
    rw [he] at hg
    contradiction
  · intro he
    cases hh : recover R T K xs with
    | none => rfl
    | some pair =>
      obtain ⟨t,P⟩ := pair
      obtain ⟨ht,hk,v,hv⟩ := h.recover_iff.mp hh
      exact (he ⟨t,P,v,ht,hv.pos,hk,hv.shift⟩).elim

#print axioms Sample.period
#print axioms Sample.probe_iff
#print axioms Sample.repair_iff
#print axioms Sample.extract
#print axioms Sample.recover_iff
#print axioms Sample.none_iff

#eval [1,2,3,4,5,10,52,104].map (fun P => (P,expense 6 0 P))
end LangtonsAnt.Oblique.Clock
