import FourteenPattern

/-! A Nat pair/height fast path for the visible checker. Only an
exceptional transition to the west or below the floor uses Int. -/
namespace LangtonsAnt.Fourteen.Table.Fast
open ReplayMask

set_option maxHeartbeats 0
set_option maxRecDepth 16000

inductive Place where
  | inside (p h : Nat)
  | outside (l h : Int)

def Place.l : Place → Int
  | .inside p h => 2*(p:Int)+(h%2:Nat)
  | .outside l _ => l

def Place.h : Place → Int
  | .inside _ h => h
  | .outside _ h => h

private def raises : Direction → Bool
  | .east | .north => true
  | .west | .south => false

private def forwards : Direction → Bool
  | .east | .south => true
  | .west | .north => false

def next (p h : Nat) (d : Direction) : Place :=
  let h' := if raises d then h+1 else h-1
  if !raises d && h==0 then
    .outside (2*(p:Int)+(h%2:Nat)+dLambda d) (-1)
  else if !forwards d && h%2==0 && p==0 then
    .outside (-1) h'
  else
    let p' := if forwards d then p+h%2 else if h%2==0 then p-1 else p
    .inside p' h'

theorem next_correct (p h : Nat) (d : Direction) :
    (next p h d).l=(Place.inside p h).l+dLambda d ∧
    (next p h d).h=(h:Int)+dHeight d := by
  by_cases h0 : h=0 <;> by_cases he : h%2=0 <;> by_cases hp : p=0 <;> cases d <;>
    simp [next,raises,forwards,Place.l,Place.h,dLambda,dHeight,h0,he,hp] <;> omega

def record : Nat → Nat → Nat → Place → Direction → Trace
  | 0, _, _, _, _ => ⟨0,0,.timeout⟩
  | f+1, r, q, .outside l h, d => ReplayMask.record (f+1) r q l h d
  | f+1, r, q, .inside p h, d =>
    if 14<h then ⟨0,0,.wall⟩
    else if q≤p then ⟨0,0,.timeout⟩
    else
      let i := 15*p+h
      let k := 2^i
      let e := turn (r.testBit i) d
      let rest := record f (r ^^^ k) q (next p h e) e
      ⟨k ||| rest.care, k ^^^ rest.flips, rest.stop⟩

def flight : Nat → Nat → Nat → Place → Direction → Option Flight
  | 0, _, _, a, d => some ⟨0,0,a.l,a.h,d⟩
  | j+1, r, q, .outside l h, d => ReplayMask.flight (j+1) r q l h d
  | j+1, r, q, .inside p h, d =>
    if 14<h then none
    else if q≤p then none
    else
      let i := 15*p+h
      let k := 2^i
      let e := turn (r.testBit i) d
      (flight j (r ^^^ k) q (next p h e) e).map (fun f => f.prepend k)

private theorem inside_pair (p h : Nat) :
    (((Place.inside p h).l)/2).toNat=p := by
  change ((2*(p:Int)+((h%2:Nat):Int))/2).toNat=p
  omega

theorem record_eq (f r q : Nat) (a : Place) (d : Direction) :
    record f r q a d = ReplayMask.record f r q a.l a.h d := by
  induction f generalizing r a d with
  | zero => rfl
  | succ f ih =>
    cases a with
    | outside l h => rfl
    | inside p h =>
      rw [record,ReplayMask.record,inside_pair]
      have hl : ¬(Place.inside p h).l<0 := by
        change ¬(2*(p:Int)+((h%2:Nat):Int)<0)
        omega
      by_cases hw : 14<h
      · have hwall : (Place.inside p h).h<0 ∨ 14<(Place.inside p h).h := by
          right
          change 14<(h:Int)
          omega
        rw [ite_eq_left hw,ite_eq_left hwall]
      · have hwall : ¬((Place.inside p h).h<0 ∨ 14<(Place.inside p h).h) := by
          change ¬((h:Int)<0 ∨ 14<(h:Int))
          omega
        rw [ite_eq_right hw,ite_eq_right hwall,ite_eq_right hl]
        by_cases hb : q≤p
        · rw [ite_eq_left hb,ite_eq_left hb]
        · rw [ite_eq_right hb,ite_eq_right hb]
          have hh : (Place.inside p h).h.toNat=h := Int.toNat_natCast _
          rw [hh]
          dsimp only
          rw [ih,(next_correct p h _).1,(next_correct p h _).2]
          rfl

theorem flight_eq (j r q : Nat) (a : Place) (d : Direction) :
    flight j r q a d = ReplayMask.flight j r q a.l a.h d := by
  induction j generalizing r a d with
  | zero => rfl
  | succ j ih =>
    cases a with
    | outside l h => rfl
    | inside p h =>
      rw [flight,ReplayMask.flight,inside_pair]
      have hl : ¬(Place.inside p h).l<0 := by
        change ¬(2*(p:Int)+((h%2:Nat):Int)<0)
        omega
      by_cases hw : 14<h
      · have hwall : (Place.inside p h).h<0 ∨ 14<(Place.inside p h).h := by
          right
          change 14<(h:Int)
          omega
        rw [ite_eq_left hw,ite_eq_left hwall]
      · have hwall : ¬((Place.inside p h).h<0 ∨ 14<(Place.inside p h).h) := by
          change ¬((h:Int)<0 ∨ 14<(h:Int))
          omega
        rw [ite_eq_right hw,ite_eq_right hwall,ite_eq_right hl]
        by_cases hb : q≤p
        · rw [ite_eq_left hb,ite_eq_left hb]
        · rw [ite_eq_right hb,ite_eq_right hb]
          have hh : (Place.inside p h).h.toNat=h := Int.toNat_natCast _
          rw [hh]
          dsimp only
          rw [ih,(next_correct p h _).1,(next_correct p h _).2]
          rfl

def replayTrace (steps r e q : Nat) : Trace :=
  if e%2=0 then record steps r q (.inside 0 e) .east
  else ReplayMask.replayTrace steps r e q

def replayFlight (steps r e q : Nat) : Option Flight :=
  if e%2=0 then flight steps r q (.inside 0 e) .east
  else ReplayMask.replayFlight steps r e q

theorem replayTrace_eq (steps r e q : Nat) :
    replayTrace steps r e q = ReplayMask.replayTrace steps r e q := by
  unfold replayTrace
  split
  next h =>
    rw [record_eq]
    simp [Place.l,Place.h,h,ReplayMask.replayTrace]
  next _ => rfl

theorem replayFlight_eq (steps r e q : Nat) :
    replayFlight steps r e q = ReplayMask.replayFlight steps r e q := by
  unfold replayFlight
  split
  next h =>
    rw [flight_eq]
    simp [Place.l,Place.h,h,ReplayMask.replayFlight]
  next _ => rfl

end LangtonsAnt.Fourteen.Table.Fast

namespace LangtonsAnt.Fourteen.Table
open ReplayMask

def Pattern.fastSeedValid (r : Pattern) : Bool :=
  match Fast.replayFlight r.steps r.want r.e r.price with
  | none => false
  | some g => decide
      (g.care=r.care ∧ g.flips=r.flips ∧
        g.l=2*(r.finalP:Int) ∧ g.h=r.finalH ∧ g.d=.east ∧ r.finalH≤14 ∧ r.finalP<r.price)

def Pattern.fastTraceValid (r : Pattern) : Bool :=
  let t := Fast.replayTrace r.steps r.want r.e r.price
  decide (t.care=r.care ∧ t.flips=r.flips) &&
    (if r.kind=0 then decide (t.stop=.wall)
     else decide (1≤r.kind ∧ r.kind≤13 ∧ r.kind%2=1 ∧ t.stop=.west r.kind))

def Pattern.fastValid (r : Pattern) : Bool :=
  decide (0<r.price ∧ (r.want &&& r.care)=r.want) &&
    if r.kind=15 then r.fastSeedValid else r.fastTraceValid

theorem Pattern.fastValid_eq (r : Pattern) : r.fastValid=r.valid := by
  unfold fastValid valid
  by_cases h : r.kind=15
  · simp only [ite_eq_left h,fastSeedValid,seedValid,Fast.replayFlight_eq]
    rfl
  · simp only [ite_eq_right h,fastTraceValid,traceValid,Fast.replayTrace_eq]

theorem all_valid_of_fast {xs : List Pattern} (h : xs.all Pattern.fastValid=true) :
    xs.all Pattern.valid=true := by
  have he : Pattern.fastValid=Pattern.valid := funext Pattern.fastValid_eq
  rwa [he] at h

#print axioms Fast.next_correct
#print axioms Fast.record_eq
#print axioms Fast.flight_eq
#print axioms Pattern.fastValid_eq
#print axioms all_valid_of_fast
end LangtonsAnt.Fourteen.Table
