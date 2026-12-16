import SnowStrip

/-!
# Self-avoiding finite experiments

A trace stores one actual finite initial board, not a stream of
external inputs. Its n queries are pairwise distinct and all its
initial marks were queried. At a new site one may additionally
paint that site on the initial board without altering the past.
This implements each extension as a single genuine run.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral
open Ink Survey

structure Trace where
  seed : FiniteState
  n : Nat
  clean : seed.black.Nodup
  used : ∀ p∈seed.black, Seen seed.toState n p
  fresh : ∀ i, i<n → First seed.toState i

def Trace.head (s : Trace) := run s.seed.toState s.n
def Trace.hit (s : Trace) (p : Point) := Seen s.seed.toState s.n p
def Trace.cost (s : Trace) := s.seed.black.length
def coin (b : Bool) : Nat := if b then 1 else 0

variable {s t : Trace} {a b : State} {n i : Nat}

private theorem volume (h : ∀ i, i<n → First a i) : reach a n=n := by
  unfold reach
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [advance,ih (fun i hi => h i (by omega)),fresh_iff.mpr (h n (by omega))]
    rfl

private theorem colors (a : State) (n : Nat) :
    reach a n=white a n+(arrivals a a.board n).length := by
  unfold reach white
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [advance,advance,advance,ih]
    cases Survey.fresh a n <;> cases a.board (run a n).pos <;>
      simp <;> omega

theorem Trace.counts (s : Trace) :
    reach s.seed.toState s.n=s.n ∧ white s.seed.toState s.n+s.cost=s.n := by
  have hv := volume s.fresh
  have he : (arrivals s.seed.toState s.seed.toState.board s.n).length=s.cost := by
    apply Nat.le_antisymm
    · apply (Survey.unique _ _ _).length_le_of_subset
      intro p hp
      exact of_decide_eq_true (arrivals_iff.mp hp).2
    · apply s.clean.length_le_of_subset
      intro p hp
      exact arrivals_iff.mpr ⟨s.used p hp,decide_eq_true hp⟩
  have := colors s.seed.toState s.n
  exact ⟨hv,by omega⟩

def Trace.paint (s : Trace) (c : Bool) : FiniteState :=
  { s.seed with black:=if c then s.head.pos::s.seed.black else s.seed.black }

private theorem follow (hm : Footprint.Match a b) (h : Same a b n) (hi : i≤n) :
    Footprint.Match (run a i) (run b i) := by
  induction i with
  | zero => exact hm
  | succ i ih =>
    have hp := ih (by omega)
    have he := h i (by omega)
    unfold readColor at he
    rw [←hp.1] at he
    exact Footprint.advance hp he

theorem Trace.back (h : ¬s.hit s.head.pos) (c : Bool) (hi : i≤s.n) :
    Footprint.Match (run s.seed.toState i) (run (s.paint c).toState i) := by
  have hm : Footprint.Match s.seed.toState (s.paint c).toState := ⟨rfl,rfl⟩
  refine follow (n:=s.n) hm ((Clock.same_iff hm).mpr ?_) hi
  intro j hj
  have he : (run s.seed.toState j).pos≠s.head.pos := fun eq => h ⟨j,hj,eq⟩
  unfold FiniteState.toState at he
  cases c <;> simp [Trace.paint,FiniteState.toState,he]

theorem Trace.push (h : ¬s.hit s.head.pos) (c : Bool) :
    ∃ t : Trace, t.n=s.n+1 ∧ t.cost=s.cost+coin c ∧
      t.head.dir=turn c s.head.dir ∧ t.head.pos=move s.head.pos (turn c s.head.dir) ∧
      ∀ p, t.hit p → s.hit p ∨ p=s.head.pos := by
  let f := s.paint c
  have old (i : Nat) (hi : i≤s.n) :
      Footprint.Match (run s.seed.toState i) (run f.toState i) :=
    Trace.back h c hi
  have h₀ : ¬s.head.pos∈s.seed.black := fun hp => h (s.used _ hp)
  have ho : First s.seed.toState s.n := fun i hi he => h ⟨i,hi,he⟩
  have hc : f.black.Nodup := by
    cases c <;> simp [f,paint,h₀,s.clean]
  have hf (i : Nat) (hi : i<s.n+1) : First f.toState i := by
    intro j hj he
    rw [←(old i (by omega)).1,←(old j (by omega)).1] at he
    by_cases hj' : i<s.n
    · exact s.fresh i hj' j hj he
    · rw [show i=s.n by omega] at he
      exact ho j (by omega) he
  have hn : (run f.toState s.n).pos=s.head.pos := (old _ (Nat.le_refl _)).1.symm
  have hd : (run f.toState s.n).dir=s.head.dir := (old _ (Nat.le_refl _)).2.symm
  have hu (p : Point) (hp : p∈f.black) : Seen f.toState (s.n+1) p := by
    by_cases he : p=s.head.pos
    · exact ⟨s.n,by omega,hn.trans he.symm⟩
    have hb : p∈s.seed.black := by
      cases c <;> simpa [f,paint,he] using hp
    obtain ⟨i,hi,hip⟩ := s.used p hb
    exact ⟨i,by omega,(old _ (by omega : i≤s.n)).1.symm.trans hip⟩
  have hr : readColor f.toState s.n=c := by
    rw [(hf _ (by omega : s.n<s.n+1)).ink,hn]
    cases c <;> simp [f,paint,FiniteState.toState,h₀]
  refine ⟨⟨f,s.n+1,hc,hu,hf⟩,rfl,?_,?_,?_,?_⟩
  · change f.black.length=s.seed.black.length+coin c
    cases c <;> simp [f,paint,coin]
  · change turn (readColor f.toState s.n) (run f.toState s.n).dir=_
    rw [hr,hd]
  · change move (run f.toState s.n).pos (turn (readColor f.toState s.n) (run f.toState s.n).dir)=_
    rw [hr,hd,hn]
  · rintro p ⟨i,hi,he⟩
    change i<s.n+1 at hi
    by_cases ha : i<s.n
    · exact .inl ⟨i,ha,(old _ (by omega : i≤s.n)).1.trans he⟩
    · change (run f.toState i).pos=p at he
      rw [show i=s.n by omega,hn] at he
      exact .inr he.symm

#print axioms Trace.counts
#print axioms Trace.push
end LangtonsAnt.Oblique.Clock.Snow.Spiral

/-!
# Side geometry in signed diagonal coordinates

d selects the sign of (u,v)=(x+y,x−y). Each half-circuit
travels first along u and then along v. The switched coordinates
along and side express both segments with a single induction.
The index is the number of complete pairs, and the endpoint is
always outside the half-open footprint.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral

def u (d : Bool) (z : Point) := if d then z.1+z.2 else -(z.1+z.2)
def v (d : Bool) (z : Point) := if d then z.1-z.2 else -(z.1-z.2)
def along (d l : Bool) (z : Point) := if l then u d z else v d z
def side (d l : Bool) (z : Point) := if l then v d z else u d z

def north (d : Bool) : Direction := if d then .north else .south
def east (d : Bool) : Direction := if d then .east else .west
def forward (d l : Bool) := if l then north d else north (!d)

def lead (d l : Bool) (i : Nat) := if i=0 then north d else forward d l
def color (l : Bool) (i : Nat) := if i=0 then false else !l
def bill (l : Bool) (m : Nat) := if l then m else m-1

def Strip (d l : Bool) (x y : Int) (m : Nat) (z : Point) : Prop :=
  x≤along d l z ∧ along d l z<x+2*(m:Int) ∧
  y≤side d l z ∧ side d l z≤y+1 ∧
  (along d l z+1=x+2*(m:Int) → side d l z=y+1)

structure At (s : Trace) (d l : Bool) (x y : Int) (h : Direction) : Prop where
  a : along d l s.head.pos=x
  b : side d l s.head.pos=y
  dir : s.head.dir=h

structure Arc (s t : Trace) (d l : Bool) (x y : Int) (m : Nat) : Prop where
  pose : At t d l (x+2*(m:Int)) y (lead d l m)
  time : t.n=s.n+2*m
  paint : t.cost=s.cost+bill l m
  band : ∀ z, t.hit z → s.hit z ∨ Strip d l x y m z

variable {s t : Trace} {d l : Bool} {x y : Int} {m : Nat}

theorem horiz (d l : Bool) (z : Point) :
    along d l (move z (east d))=along d l z+1 ∧
    side d l (move z (east d))=side d l z+1 := by
  cases d <;> cases l <;> simp [along,side,east,move,u,v] <;> omega

theorem vert (d l : Bool) (z : Point) :
    along d l (move z (forward d l))=along d l z+1 ∧
    side d l (move z (forward d l))=side d l z-1 := by
  cases d <;> cases l <;> simp [along,side,forward,north,move,u,v] <;> omega

theorem turn_first (d l : Bool) (i : Nat) : turn (color l i) (lead d l i)=east d := by
  cases i <;> cases d <;> cases l <;> rfl

theorem turn_last (d l : Bool) : turn l (east d)=forward d l := by
  cases d <;> cases l <;> rfl

theorem bill_next (l : Bool) (i : Nat) : bill l (i+1)=bill l i+coin (color l i)+coin l := by
  cases i <;> cases l <;> simp [bill,coin,color]

theorem Arc.more (h : Arc s t d l x y m)
    (hole : ∀ z, s.hit z → ¬Strip d l x y (m+1) z) :
    ∃ w, Arc s w d l x y (m+1) := by
  have h₀ := h.pose.a
  have h₁ := h.pose.b
  have hr : Strip d l x y (m+1) t.head.pos := by unfold Strip;omega
  have hf : ¬t.hit t.head.pos := by
    intro he
    rcases h.band _ he with ha|ha
    · exact hole _ ha hr
    · unfold Strip at ha
      omega
  obtain ⟨r,rt,rb,rd,rp,rh⟩ := Trace.push hf (color l m)
  rw [h.pose.dir,turn_first] at rd rp
  have r₀ : along d l r.head.pos=x+2*(m:Int)+1 := by
    rw [rp,(horiz d l _).1,h₀]
  have r₁ : side d l r.head.pos=y+1 := by
    rw [rp,(horiz d l _).2,h₁]
  have hs : Strip d l x y (m+1) r.head.pos := by unfold Strip;omega
  have hg : ¬r.hit r.head.pos := by
    intro he
    rcases rh _ he with ha|ha
    · rcases h.band _ ha with hb|hb
      · exact hole _ hb hs
      · unfold Strip at hb
        omega
    · rw [ha] at r₁
      omega
  obtain ⟨w,wt,wb,wd,wp,wh⟩ := Trace.push hg l
  rw [rd,turn_last] at wd wp
  refine ⟨w,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · rw [wp,(vert d l _).1,r₀]
    omega
  · rw [wp,(vert d l _).2,r₁]
    omega
  · exact wd
  · rw [wt,rt,h.time]
    omega
  · rw [wb,rb,h.paint,bill_next]
    omega
  · intro z hz
    rcases wh z hz with a|rfl
    · rcases rh z a with b|rfl
      · rcases h.band z b with c|c
        · exact .inl c
        · right
          unfold Strip at c ⊢
          omega
      · exact .inr hr
    · exact .inr hs

theorem travel (h : At s d l x y (north d))
    (hole : ∀ z, s.hit z → ¬Strip d l x y m z) : ∃ t, Arc s t d l x y m := by
  induction m with
  | zero =>
    refine ⟨s,?_,rfl,?_,fun _ hz => .inl hz⟩
    · simpa [lead] using h
    · simp [bill]
  | succ m ih =>
    have hg (z : Point) (hz : s.hit z) : ¬Strip d l x y m z := by
      intro he
      apply hole z hz
      unfold Strip at he ⊢
      omega
    obtain ⟨t,ht⟩ := ih hg
    exact ht.more hole

#print axioms horiz
#print axioms vert
#print axioms Arc.more
#print axioms travel
end LangtonsAnt.Oblique.Clock.Snow.Spiral

/-!
# A square coil in the diagonal coordinates

The k-th half-circuit consists of k pairs on the u-side followed
by k+1 pairs on the v-side. The two sides are disjoint under the
half-open convention. Reversing both signs places the endpoint
back in opening position. The top fringe of the last side is
the only point that can face the next half-circuit at v-offset 1.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral

def Box (d : Bool) (x y : Int) (k : Nat) (z : Point) : Prop :=
  x-1≤u d z ∧ u d z<x+2*(k:Int) ∧
  y<v d z ∧ v d z≤y+2*(k:Int) ∧ (v d z=y+1 → u d z=x-1)

structure Ready (s : Trace) (d : Bool) (x y : Int) (k : Nat) : Prop where
  pose : At s d true x y (north d)
  box : ∀ z, s.hit z → Box d x y k z

variable {s t : Trace} {d : Bool} {x y : Int} {k : Nat}

theorem signs (d : Bool) (z : Point) : u (!d) z= -u d z ∧ v (!d) z= -v d z := by
  cases d <;> simp [u,v]

theorem Ready.left (h : Ready s d x y k) :
    ∃ t, Arc s t d true x y k := by
  apply travel h.pose
  intro z hz ho
  have hb := h.box z hz
  unfold Box at hb
  simp only [Strip,along,side,ite_true] at ho
  omega

theorem Ready.right (h : Ready s d x y k) (ht : Arc s t d true x y k) :
    ∃ f, Arc t f d false y (x+2*(k:Int)) (k+1) := by
  have hp : At t d false y (x+2*(k:Int)) (north d) := by
    refine ⟨ht.pose.b,ht.pose.a,?_⟩
    simpa [lead,forward] using ht.pose.dir
  apply travel hp
  intro z hz ho
  have hz' : x+2*(k:Int)≤u d z := ho.2.2.1
  rcases ht.band _ hz with hb|hb
  · have := (h.box _ hb).2.1
    omega
  · have he : u d z<x+2*(k:Int) := hb.2.1
    omega

theorem Ready.flip (h : Ready s d x y k) (ht : Arc s t d true x y k)
    {f : Trace} (hf : Arc t f d false y (x+2*(k:Int)) (k+1)) :
    Ready f (!d) (-(x+2*(k:Int))) (-(y+2*↑(k+1))) (k+1) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · change u (!d) f.head.pos=_
    have hu : u d f.head.pos=x+2*(k:Int) := hf.pose.b
    rw [(signs d _).1,hu]
  · change v (!d) f.head.pos=_
    have hv : v d f.head.pos=y+2*↑(k+1) := hf.pose.a
    rw [(signs d _).2,hv]
  · simpa [lead,forward] using hf.pose.dir
  · intro z hz
    unfold Box
    rw [(signs d z).1,(signs d z).2]
    rcases hf.band _ hz with hm|hm
    · rcases ht.band _ hm with hn|hn
      · have := h.box _ hn
        unfold Box at this
        omega
      · simp only [Strip,along,side,ite_true] at hn
        by_cases hk : k=0
        · omega
        · omega
    · simp [Strip,along,side] at hm
      omega

theorem Ready.half (h : Ready s d x y k) :
    ∃ f x' y', Ready f (!d) x' y' (k+1) ∧
      f.n=s.n+4*k+2 ∧ f.cost=s.cost+2*k := by
  obtain ⟨t,ht⟩ := h.left
  obtain ⟨f,hf⟩ := h.right ht
  refine ⟨f,_,_,h.flip ht hf,?_,?_⟩
  · rw [hf.time,ht.time]
    omega
  · rw [hf.paint,ht.paint]
    simp [bill] <;> omega

/-- Two additional white queries: first the endpoint, then its
    horizontal neighbor, which lies on the free side of the fringe. -/
theorem Ready.finish (h : Ready s d x y k) :
    ∃ f : Trace, f.n=s.n+2 ∧ f.cost=s.cost := by
  have hu : u d s.head.pos=x := h.pose.a
  have hv : v d s.head.pos=y := h.pose.b
  have hs : ¬s.hit s.head.pos := by
    intro hh
    have := (h.box _ hh).2.2.1
    omega
  obtain ⟨t,ht,hb,_,hpos,hseen⟩ := Trace.push hs false
  rw [h.pose.dir,show turn false (north d)=east d by cases d <;> rfl] at hpos
  have ht₁ : u d t.head.pos=x+1 := by
    rw [hpos]
    exact (horiz d true _).1.trans (congrArg (·+1) hu)
  have ht₂ : v d t.head.pos=y+1 := by
    rw [hpos]
    exact (horiz d true _).2.trans (congrArg (·+1) hv)
  have he : ¬t.hit t.head.pos := by
    intro hz
    rcases hseen _ hz with hm|hm
    · have := (h.box _ hm).2.2.2.2 ht₂
      omega
    · rw [hm] at ht₂
      omega
  obtain ⟨f,hf,hc,_⟩ := Trace.push he false
  refine ⟨f,?_,?_⟩
  · rw [hf,ht]
  · rw [hc,hb] <;> rfl

def origin : Trace :=
  ⟨⟨[],(0,0),.north⟩,0,by simp,by simp,by simp⟩

theorem open_start : Ready origin true 0 0 0 := by
  refine ⟨⟨rfl,rfl,rfl⟩,?_⟩
  rintro z ⟨i,hi,_⟩
  exact False.elim (Nat.not_lt_zero _ hi)

theorem coils (k : Nat) :
    ∃ s d x y, Ready s d x y k ∧ s.n=2*k*k ∧ s.cost+k=k*k := by
  induction k with
  | zero => exact ⟨origin,true,0,0,open_start,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨s,d,x,y,h,ht,hb⟩ := ih
    obtain ⟨f,x',y',hf,hu,hc⟩ := h.half
    refine ⟨f,!d,x',y',hf,?_,?_⟩
    · rw [hu,ht,Nat.mul_succ 2,Nat.mul_succ,Nat.add_mul]
      omega
    · rw [hc,Nat.mul_succ (k+1) k,Nat.succ_mul k k]
      omega

theorem family (k : Nat) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length+k=k*k ∧
      (∀ i, i<2*k*k+2 → Ink.First f.toState i) ∧
      Survey.reach f.toState (2*k*k+2)=2*k*k+2 ∧ white f.toState (2*k*k+2)=k*k+k+2 := by
  obtain ⟨s,d,x,y,h,ht,hb⟩ := coils k
  obtain ⟨t,ht',hb'⟩ := h.finish
  have hv := t.counts
  rw [ht,Nat.mul_assoc] at ht'
  have hc : t.cost+k=k*k := by rw [hb',hb]
  refine ⟨t.seed,t.clean,hc,?_⟩
  rw [Nat.mul_assoc 2,←ht']
  exact ⟨t.fresh,hv.1,by omega⟩

#print axioms Ready.left
#print axioms Ready.right
#print axioms Ready.flip
#print axioms Ready.half
#print axioms Ready.finish
#print axioms coils
#print axioms family
end LangtonsAnt.Oblique.Clock.Snow.Spiral

/-!
# A strict obstruction for affine prices

Each k uses its own finite board. In particular the argument
does not exhibit one fixed finite start with positive limiting
black density or with indefinitely full discovery.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral

def Price (p q a C : Nat) : Prop :=
  ∀ f : FiniteState, f.black.Nodup → ∀ n,
    q*Survey.reach f.toState n≤p*n+a*f.black.length+C

variable {p q a b C : Nat}

theorem curve (h : Price p q a C) (k : Nat) :
    q*(2*k*k+2)+a*k≤p*(2*k*k+2)+a*(k*k)+C := by
  obtain ⟨f,hf,hb,_,hv,_⟩ := family k
  have hx := h f hf (2*k*k+2)
  rw [hv] at hx
  rw [←hb,Nat.mul_add a]
  omega

theorem rising (h : Price p q a C) (ha : a≤b) : Price p q b C := by
  intro f hf n
  have := h f hf n
  have := Nat.mul_le_mul_right f.black.length ha
  omega

theorem strict (h : Price p q a C) (hp : p<q) : 2*q<2*p+a := by
  apply Classical.byContradiction
  intro hn
  let b := 2*q-2*p
  let k := C+1
  have hb : a≤b := by unfold b;omega
  have hs := curve (rising h hb) k
  rw [Nat.mul_add q,Nat.mul_add p,Nat.mul_assoc 2 k k,←Nat.mul_assoc q 2,
    ←Nat.mul_assoc p 2,Nat.mul_comm q 2,Nat.mul_comm p 2] at hs
  have hm := Nat.mul_le_mul_right (k*k) (show 2*p+b≤2*q by unfold b;omega)
  rw [Nat.add_mul] at hm
  have ht := Nat.mul_le_mul_right k (show 1≤b by unfold b;omega)
  rw [Nat.one_mul] at ht
  have : C<k := by unfold k;omega
  omega

theorem linear (h : Price p q a C) : 6*q≤8*p+a := by
  have hw := h (train (C+1)) (train_unique _) (8*(C+1))
  rw [(train_counts _).1,train_size,←Nat.mul_assoc q 6,←Nat.mul_assoc p 8,
    Nat.mul_comm q 6,Nat.mul_comm p 8] at hw
  apply Nat.le_of_not_lt
  intro hn
  have hk := Nat.mul_le_mul_right (C+1) (show 8*p+a+1≤6*q from hn)
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at hk
  omega

theorem paid (h : Price p q a C) (hp : p<q) :
    6*q≤8*p+a ∧ 2*q+1≤2*p+a ∧
      ∀ k, q*(2*k*k+2)+a*k≤p*(2*k*k+2)+a*(k*k)+C :=
  ⟨linear h,strict h hp,curve h⟩

theorem fails : ¬∃ C, Price 2 3 2 C := by
  rintro ⟨C,h⟩
  have := strict h (by decide)
  omega

/-- The sharp low-slope tariff cannot keep the same algebraic
    form above 20/31: the k=3 coil has six marks and twenty queries. -/
theorem tariff_limit (h : Price p q a C) (ha : 8*p+a=6*q) (hc : 3*p+C=4*q) :
    31*p≤20*q := by
  have hx := curve h 3
  change q*20+a*3≤p*20+a*9+C at hx
  omega

#print axioms tariff_limit
#print axioms curve
#print axioms strict
#print axioms linear
#print axioms paid
#print axioms fails
end LangtonsAnt.Oblique.Clock.Snow.Spiral
