import LastPortal

/-!
# Stabilization of a translated square

A vector v moves the fastest coordinate by S = max(|vx|, |vy|).
Each slower coordinate eventually trails it by the entire diameter
of a base box. Beyond then a one-period translation increases the
square radius needed for a query by exactly S.
-/
namespace LangtonsAnt.Oblique.Clock.Growth
open Chord Chord.Tripod

def Slack (a : Int) (S B K : Nat) : Prop :=
  a.natAbs=S ∨ 2*B≤K*(S-a.natAbs)

structure Gate (v : Point) (B K : Nat) : Prop where
  far : 2*B<K*speed v
  x : Slack v.1 (speed v) B K
  y : Slack v.2 (speed v) B K

variable {a x : Int} {o u v : Point} {B K k R S : Nat}

theorem automatic (hv : v≠(0,0)) (B : Nat) : Gate v B (2*B+1) := by
  have hl (a : Int) (ha : a.natAbs≤speed v) : Slack a (speed v) B (2*B+1) := by
    by_cases he : a.natAbs=speed v
    · exact .inl he
    · exact .inr (Nat.le_trans (by omega : 2*B≤2*B+1)
        (Nat.le_mul_of_pos_right _ (by omega)))
  exact ⟨Nat.le_mul_of_pos_right _ (speed_pos hv),
    hl _ (Nat.le_max_left _ _),hl _ (Nat.le_max_right _ _)⟩

private theorem price (h : Near o u B) (hr : Near o (addPoint u (times v k)) R) :
    k*speed v≤R+B := by
  have hm (a : Int) : ((k:Int)*a).natAbs=k*a.natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
  have hx := hm v.1
  have hy := hm v.2
  simp only [Near,mag,addPoint,times] at h hr
  unfold speed
  rcases Nat.le_total v.1.natAbs v.2.natAbs with he|he
  · rw [Nat.max_eq_right he];omega
  · rw [Nat.max_eq_left he];omega

private theorem reverse_axis (ha : Slack a S B K) (hv : a.natAbs≤S) (hk : K≤k)
    (hx : mag x≤B) (hb : B≤R) (ht : k*S≤R+B)
    (h : mag (x+(k:Int)*a+a)≤R+S) : mag (x+(k:Int)*a)≤R := by
  have hm : ((k:Int)*a).natAbs=k*a.natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
  unfold mag at hx h ⊢
  rcases ha with he|he
  · by_cases h₀ : 0≤a
    · have := Int.mul_nonneg (Int.natCast_nonneg k) h₀
      omega
    · have := Int.mul_nonpos_of_nonneg_of_nonpos
        (Int.natCast_nonneg k) (by omega : a≤0)
      omega
  · have hl := Nat.le_trans he (Nat.mul_le_mul_right (S-a.natAbs) hk)
    rw [Nat.mul_sub] at hl
    have := Nat.mul_le_mul_left k hv
    omega

private theorem reverse (g : Gate v B K) (hk : K≤k) (h : Near o u B) (hb : B≤R)
    (hr : Near o (addPoint (addPoint u (times v k)) v) (R+speed v)) :
    Near o (addPoint u (times v k)) R := by
  have he : addPoint (addPoint u (times v k)) v=addPoint u (times v (k+1)) := by
    apply Prod.ext <;>
      simp only [addPoint,times,Int.natCast_succ,Int.add_mul,Int.one_mul] <;> omega
  have hc := price h (he ▸ hr : Near o (addPoint u (times v (k+1))) (R+speed v))
  rw [Nat.succ_mul] at hc
  have ht : k*speed v≤R+B := by omega
  have ax := reverse_axis g.x (Nat.le_max_left _ _) hk h.1 hb ht
  have ay := reverse_axis g.y (Nat.le_max_right _ _) hk h.2 hb ht
  simp only [Near,mag,addPoint,times] at ax ay hr ⊢
  constructor
  · have hx := ax (by omega)
    omega
  · have hy := ay (by omega)
    omega

private theorem ahead (hu : Near o u B) (v : Point) (k : Nat) (h : B+k*speed v≤R) :
    Near o (addPoint u (times v k)) R := by
  have hx : ((k:Int)*v.1).natAbs≤k*speed v := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (Nat.le_max_left _ _)
  have hy : ((k:Int)*v.2).natAbs≤k*speed v := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
  simp only [Near,mag,addPoint,times] at hu ⊢
  omega

private theorem advance (hu : Near o u R) (v : Point) :
    Near o (addPoint u v) (R+speed v) := by
  simp only [Near,mag,addPoint,speed] at hu ⊢
  omega
end LangtonsAnt.Oblique.Clock.Growth

/-!
# Shifting the coverage problem by a full period

Once late phases lie outside the first T+P positions, witnesses
to a repeated visit can be translated forward or backward without
mistaking an early, transient query for a periodic one.
-/
namespace LangtonsAnt.Oblique.Clock.Growth
open Chord Chord.Tripod

def Base (s : State) (T P B : Nat) : Prop :=
  ∀ i, i<T+P → Near s.pos (run s i).pos B

variable {s : State} {v : Point} {T P B K n i R : Nat}

private theorem frame (hp : 0<P) (h : HighwayFrom s T P v) (hb : Base s T P B)
    (hi : T+P*K≤i) :
    ∃ z k, Near s.pos z B ∧ K≤k ∧ (run s i).pos=addPoint z (times v k) := by
  let j := T+(i-T)%P
  let k := (i-T)/P
  have hj : j<T+P := by unfold j;have := Nat.mod_lt (i-T) hp;omega
  have hk : K≤k := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm K];omega)
  have he : j+P*k=i := by
    unfold j k
    rw [Nat.add_assoc,Nat.mod_add_div,Nat.add_sub_of_le (by omega)]
  refine ⟨(run s j).pos,k,hb _ hj,hk,?_⟩
  have hw := (repeat_shift h k j (by unfold j;omega)).1
  rw [he] at hw
  exact hw

theorem outside (hp : 0<P) (h : HighwayFrom s T P v) (hb : Base s T P B)
    (g : Gate v B K) (hi : T+P*K≤i) : ¬Near s.pos (run s i).pos B := by
  obtain ⟨z,k,hz,hk,he⟩ := frame hp h hb hi
  rw [he]
  intro ht
  have hm := price hz ht
  have := Nat.lt_of_lt_of_le g.far (Nat.mul_le_mul_right (speed v) hk)
  omega

theorem near_shift (hp : 0<P) (h : HighwayFrom s T P v) (hb : Base s T P B)
    (g : Gate v B K) (hr : B≤R) (hi : T+P*K≤i) :
    Near s.pos (run s (i+P)).pos (R+speed v) ↔ Near s.pos (run s i).pos R := by
  have ha : (run s (i+P)).pos=addPoint (run s i).pos v := (h i (by omega)).1
  rw [ha]
  refine ⟨?_,fun h => advance h v⟩
  obtain ⟨z,k,hz,hk,he⟩ := frame hp h hb hi
  rw [he]
  exact reverse g hk hz hr

theorem covered_shift (hp : 0<P) (h : HighwayFrom s T P v) (hb : Base s T P B)
    (g : Gate v B K) (hr : B≤R) (hn : T+P*K≤n) :
    Covered s (R+speed v) (n+P) ↔ Covered s R n := by
  have add (i : Nat) (hi : T≤i) : (run s (i+P)).pos=addPoint (run s i).pos v := (h i hi).1
  constructor
  · intro hc i hi
    by_cases hl : i<n
    · exact ⟨i,hl,rfl⟩
    obtain ⟨j,hj,he⟩ := hc (i+P) ((near_shift hp h hb g hr (by omega)).mpr hi)
    have h₀ : T+P≤j := by
      apply Nat.le_of_not_lt
      intro ht
      exact outside hp h hb g (by omega : T+P*K≤i+P) (he ▸ hb j ht)
    obtain ⟨l,rfl⟩ := Nat.le.dest (by omega : P≤j)
    refine ⟨l,by omega,?_⟩
    rw [Nat.add_comm P l,add l (by omega),add i (by omega)] at he
    simp only [addPoint,Prod.mk.injEq] at he
    exact Prod.ext (by omega) (by omega)
  · intro hc i hi
    by_cases hl : i<n+P
    · exact ⟨i,hl,rfl⟩
    obtain ⟨j,rfl⟩ := Nat.le.dest (by omega : P≤i)
    rw [Nat.add_comm P j] at hi ⊢
    obtain ⟨l,hl',he⟩ := hc j ((near_shift hp h hb g hr (by omega)).mp hi)
    have h₀ : T≤l := by
      apply Nat.le_of_not_lt
      intro ht
      exact outside hp h hb g (by omega : T+P*K≤j) (he ▸ hb l (by omega))
    refine ⟨l+P,by omega,?_⟩
    rw [add l h₀,add j (by omega),he]

/-- At least one phase of the Kth block is genuinely new and still
inside the requested radius. -/
theorem missed (hp : 0<P) (h : HighwayFrom s T P v) (hb : Base s T P B)
    (g : Gate v B K) (hr : B+K*speed v≤R) : ¬Covered s R (T+P*K) := by
  have hg : HighwayFrom (run s T) 0 P v := by
    intro j _
    simp only [←run_add,←Nat.add_assoc]
    exact h (T+j) (by omega)
  obtain ⟨j,hj,hnew⟩ := new_phase hp hg
  have hi : Near s.pos (run s (T+j+P*K)).pos R := by
    rw [(repeat_shift h K (T+j) (by omega)).1]
    exact ahead (hb (T+j) (by omega)) v K hr
  intro hc
  obtain ⟨l,hl,he⟩ := hc _ hi
  have h₀ : T≤l := by
    apply Nat.le_of_not_lt
    intro ht
    exact outside hp h hb g (by omega : T+P*K≤T+j+P*K) (he ▸ hb l (by omega))
  obtain ⟨i,rfl⟩ := Nat.le.dest h₀
  apply hnew K
  refine ⟨i,by omega,?_⟩
  rw [←run_add,←run_add,←Nat.add_assoc]
  exact he
end LangtonsAnt.Oblique.Clock.Growth

/-!
# An exact tail recurrence with a concrete threshold

A genuine translating source is required. The horizon itself
is computed from just the first T+P readings. For all sufficiently
large radii it costs exactly one more block per maximal drift step.
-/
namespace LangtonsAnt.Oblique.Clock.Growth
open Chord Chord.Tripod

def gap (S a : Nat) := if a=S then S else S-a

def margin (v : Point) :=
  min (gap (speed v) v.1.natAbs) (gap (speed v) v.2.natAbs)

def blocks (B : Nat) (v : Point) := (2*B)/(margin v)+1

def cutoff (B : Nat) (v : Point) := B+blocks B v * speed v

variable {s : State} {v : Point} {T P B K R : Nat} {xs : List Bool}

theorem margin_bound (hv : v≠(0,0)) : 0<margin v ∧ margin v≤speed v := by
  have hs := speed_pos hv
  have hm (a : Nat) (ha : a≤speed v) : 0<gap (speed v) a ∧ gap (speed v) a≤speed v := by
    unfold gap
    split <;> omega
  have hx := hm _ (show v.1.natAbs≤speed v from Nat.le_max_left _ _)
  have hy := hm _ (show v.2.natAbs≤speed v from Nat.le_max_right _ _)
  unfold margin
  omega

theorem gate (hv : v≠(0,0)) (B : Nat) : Gate v B (blocks B v) := by
  have hm := margin_bound hv
  have hc : 2*B<blocks B v * margin v := (Nat.div_lt_iff_lt_mul hm.1).mp
    (Nat.lt_succ_self _)
  have ha (a : Int) (he : margin v≤gap (speed v) a.natAbs) :
      Slack a (speed v) B (blocks B v) := by
    by_cases h : a.natAbs=speed v
    · exact .inl h
    · rw [gap,ite_eq_right h] at he
      exact .inr (Nat.le_trans (Nat.le_of_lt hc) (Nat.mul_le_mul_left _ he))
  exact ⟨Nat.lt_of_lt_of_le hc (Nat.mul_le_mul_left _ hm.2),
    ha _ (Nat.min_le_left _ _),ha _ (Nat.min_le_right _ _)⟩

theorem recurrence (hp : 0<P) (h : HighwayFrom s T P v)
    (hx : ∀ j, j<T+P → xs[j]?=some (readColor s j))
    (hb : Base s T P B) (g : Gate v B K) (hr : B+K*speed v≤R) :
    lateDeadline (R+speed v) T P xs=lateDeadline R T P xs+P := by
  have hc (n : Nat) := late_iff (n:=n) (R:=R) hp h hx
  have hc' (n : Nat) := late_iff (n:=n) (R:=R+speed v) hp h hx
  have hf : T+P*K<lateDeadline R T P xs := by
    exact Nat.lt_of_not_ge (fun e => missed hp h hb g hr ((hc _).mp e))
  have hg : T+P*K+P<lateDeadline (R+speed v) T P xs := by
    apply Nat.lt_of_not_ge
    intro e
    exact missed hp h hb g hr
      ((covered_shift hp h hb g (by omega : B≤R) (Nat.le_refl _)).mp ((hc' _).mp e))
  have rise : lateDeadline (R+speed v) T P xs≤lateDeadline R T P xs+P :=
    (hc' _).mpr ((covered_shift hp h hb g (by omega : B≤R) (Nat.le_of_lt hf)).mpr
      ((hc _).mp (Nat.le_refl _)))
  have fall : lateDeadline R T P xs≤lateDeadline (R+speed v) T P xs-P :=
    (hc _).mpr ((covered_shift hp h hb g (by omega : B≤R) (by omega)).mp
      ((hc' _).mp (by omega)))
  omega

theorem step_at (hp : 0<P) (h : HighwayFrom s T P v)
    (hx : ∀ j, j<T+P → xs[j]?=some (readColor s j))
    (hb : Base s T P B) (hr : cutoff B v≤R) :
    lateDeadline (R+speed v) T P xs=lateDeadline R T P xs+P :=
  recurrence hp h hx hb (gate (h.drift_ne_zero hp) B) hr

theorem universal (hp : 0<P) (h : HighwayFrom s T P v)
    (hx : ∀ j, j<T+P → xs[j]?=some (readColor s j))
    (hr : cutoff ((T+P)/2) v≤R) :
    lateDeadline (R+speed v) T P xs=lateDeadline R T P xs+P := by
  refine step_at hp h hx ?_ hr
  intro i hi
  exact Tripod.close (T:=0) (P:=T+P) (i:=0) (j:=i) s (Nat.zero_le _) (Nat.zero_le _)
    (by omega) (by omega)

theorem intervals (hp : 0<P) (h : HighwayFrom s T P v)
    (hx : ∀ j, j<T+P → xs[j]?=some (readColor s j))
    (hb : Base s T P B) (hr : cutoff B v≤R) (k : Nat) :
    lateDeadline (R+speed v*k) T P xs=lateDeadline R T P xs+P*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,step_at (R:=R+speed v*k) hp h hx hb (by omega),ih,Nat.mul_succ,
      Nat.add_assoc]

theorem residues (hp : 0<P) (h : HighwayFrom s T P v)
    (hx : ∀ j, j<T+P → xs[j]?=some (readColor s j))
    (hb : Base s T P B) (hr : cutoff B v≤R) :
    let S := speed v
    let J := cutoff B v
    lateDeadline R T P xs=
      lateDeadline (J+(R-J)%S) T P xs+P*((R-J)/S) := by
  have hi := intervals hp h hx hb
    (Nat.le_add_right (cutoff B v) ((R-cutoff B v)%speed v)) ((R-cutoff B v)/speed v)
  rw [Nat.add_assoc,Nat.mod_add_div,Nat.add_sub_of_le hr] at hi
  exact hi

#print axioms automatic
#print axioms outside
#print axioms near_shift
#print axioms covered_shift
#print axioms missed
#print axioms margin_bound
#print axioms gate
#print axioms recurrence
#print axioms step_at
#print axioms universal
#print axioms intervals
#print axioms residues
end LangtonsAnt.Oblique.Clock.Growth

/-!
# Skip distant copies without being given a board or a pose

Reconstruct the maximal base radius and drift in the north-facing
frame from the observed T+P bits. One smaller observation problem
plus integer division gives the exact deadline for any larger R.
-/
namespace LangtonsAnt.Oblique.Clock.Growth
open Chord Chord.Tripod

def extent (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => max (extent w n) (speed (wordPos w n))

def radius (T P : Nat) (xs : List Bool) := extent (delayed T P xs) (T+P)

def drift (T P : Nat) (xs : List Bool) :=
  let w := delayed T P xs
  subPoint (wordPos w (T+P)) (wordPos w T)

def quick (R T P : Nat) (xs : List Bool) :=
  let u := drift T P xs
  let S := speed u
  let J := cutoff (radius T P xs) u
  if R<J then lateDeadline R T P xs
  else lateDeadline (J+(R-J)%S) T P xs+P*((R-J)/S)

variable {s : State} {v : Point} {T P R : Nat} {xs : List Bool}

private theorem extent_bound (w : Nat → Bool) (i n : Nat) (hi : i<n) :
    Near (0,0) (wordPos w i) (extent w n) := by
  have h : speed (wordPos w i)≤extent w n := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [extent]
      by_cases he : i=n
      · subst i;exact Nat.le_max_right _ _
      · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)
  simp only [Near,mag,Int.sub_zero,speed] at h ⊢
  omega

theorem observed_base (hp : 0<P) (h : HighwayFrom s T P v)
    (hx : ∀ j, j<T+P → xs[j]?=some (readColor s j)) :
    Base s T P (radius T P xs) := by
  rw [radius,delayed_eq hp h hx]
  intro i hi
  exact (frame_near s i).mp (extent_bound _ _ _ hi)

theorem observed_drift (hp : 0<P) (h : HighwayFrom s T P v)
    (hx : ∀ j, j<T+P → xs[j]?=some (readColor s j)) :
    rotatePoint s.dir (drift T P xs)=v := by
  have hh : (run s (T+P)).pos=addPoint (run s T).pos v := (h T (Nat.le_refl _)).1
  rw [(frame_position s (T+P)).1,(frame_position s T).1] at hh
  simp only [drift,delayed_eq hp h hx]
  have rot (d : Direction) (a b : Point) :
      rotatePoint d (subPoint a b)=subPoint (rotatePoint d a) (rotatePoint d b) := by
    cases d <;> apply Prod.ext <;> simp only [rotatePoint,subPoint] <;> omega
  rw [rot]
  simp only [addPoint,Prod.mk.injEq] at hh
  apply Prod.ext <;> simp only [subPoint] <;> omega

private theorem invariant (d : Direction) (u : Point) :
    speed (rotatePoint d u)=speed u ∧ margin (rotatePoint d u)=margin u := by
  have hs : speed (rotatePoint d u)=speed u := by
    cases d <;> simp [speed,rotatePoint,Nat.max_comm]
  refine ⟨hs,?_⟩
  unfold margin
  rw [hs]
  cases d <;> simp [rotatePoint,Nat.min_comm]

theorem quick_eq (hp : 0<P) (h : HighwayFrom s T P v)
    (hx : ∀ j, j<T+P → xs[j]?=some (readColor s j)) :
    quick R T P xs=lateDeadline R T P xs := by
  have hi := invariant s.dir (drift T P xs)
  rw [observed_drift hp h hx] at hi
  have hc : cutoff (radius T P xs) (drift T P xs)=cutoff (radius T P xs) v := by
    unfold cutoff blocks
    rw [hi.1,hi.2]
  simp only [quick,hc,←hi.1]
  split
  · rfl
  next hr =>
    exact (residues hp h hx (observed_base hp h hx) (Nat.le_of_not_lt hr)).symm

theorem quick_iff (hp : 0<P) (h : HighwayFrom s T P v)
    (hx : ∀ j, j<T+P → xs[j]?=some (readColor s j)) (n : Nat) :
    quick R T P xs≤n ↔ Covered s R n := by
  rw [quick_eq hp h hx]
  exact late_iff hp h hx

#print axioms observed_base
#print axioms observed_drift
#print axioms quick_eq
#print axioms quick_iff

#eval (radius 0 104 highwayWord,drift 0 104 highwayWord)
#eval [1000000,1000001].map fun R => (R,quick R 0 104 highwayWord)
end LangtonsAnt.Oblique.Clock.Growth
