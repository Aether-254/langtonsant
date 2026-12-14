import FourteenReplay

/-! A short visible path can certify many input boards. Ignoring seed
detection computes the care mask of the path and its cumulative flips.
The genuine detector either stops early at a seed or follows that path. -/
namespace LangtonsAnt.Fourteen.ReplayMask

set_option maxHeartbeats 0
set_option maxRecDepth 12000

inductive Stop where
  | wall
  | west (h : Nat)
  | timeout
  deriving Repr, DecidableEq

structure Trace where
  care : Nat
  flips : Nat
  stop : Stop
  deriving Repr

def Trace.finish (t : Trace) (b : Nat) : Outcome :=
  match t.stop with
  | .wall => .wall
  | .west h => .west (b ^^^ t.flips) h
  | .timeout => .timeout

def record : Nat → Nat → Nat → Int → Int → Direction → Trace
  | 0, _, _, _, _, _ => ⟨0,0,.timeout⟩
  | f+1, r, q, l, h, d =>
    if h<0 ∨ 14<h then ⟨0,0,.wall⟩
    else if l<0 then
      if l = -1 ∧ d = .north ∧ h%2=1 then ⟨0,0,.west h.toNat⟩ else ⟨0,0,.timeout⟩
    else if q≤(l/2).toNat then ⟨0,0,.timeout⟩
    else
      let i := 15*(l/2).toNat+h.toNat
      let k := 2^i
      let e := turn (r.testBit i) d
      let rest := record f (r ^^^ k) q (l+dLambda e) (h+dHeight e) e
      ⟨k ||| rest.care, k ^^^ rest.flips, rest.stop⟩

def replayTrace (fuel r e q : Nat) : Trace :=
  record fuel r q 0 e .east

def Agrees (care b r : Nat) : Prop :=
  ∀ i, care.testBit i=true → b.testBit i=r.testBit i

theorem agrees_iff_mask (care b r : Nat) :
    Agrees care b r ↔ (b &&& care)=(r &&& care) := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_and]
    cases e : care.testBit i
    · simp
    · rw [h i e]
  · intro h i hi
    have he := congrArg (fun x => x.testBit i) h
    change (b &&& care).testBit i=(r &&& care).testBit i at he
    simpa only [Nat.testBit_and,hi,Bool.and_true] using he

private theorem finish_step (t : Trace) (b k : Nat) :
    t.finish (b ^^^ k) = (Trace.mk (k ||| t.care) (k ^^^ t.flips) t.stop).finish b := by
  cases h : t.stop <;> simp [Trace.finish,h,Nat.xor_assoc]

theorem loop_agrees {fuel b r q : Nat} {l h : Int} {dir : Direction}
    (ha : Agrees (record fuel r q l h dir).care b r) :
    loop fuel b q l h dir=.seed ∨
      loop fuel b q l h dir=(record fuel r q l h dir).finish b := by
  induction fuel generalizing b r l h dir with
  | zero => exact Or.inr rfl
  | succ f ih =>
    by_cases hw : h<0 ∨ 14<h
    · simp [loop,record,hw,Trace.finish]
    by_cases hl : l<0
    · by_cases hwest : l = -1 ∧ dir = .north ∧ h%2=1
      · simp [loop,record,hw,hwest,Trace.finish]
      · simp [loop,record,hw,hl,hwest,Trace.finish]
    by_cases hq : q≤(l/2).toNat
    · simp [loop,record,hw,hl,hq,Trace.finish]
    let i := 15*(l/2).toNat+h.toNat
    let k := 2^i
    let e := turn (r.testBit i) dir
    let rest := record f (r ^^^ k) q (l+dLambda e) (h+dHeight e) e
    simp only [record,loop,ite_eq_right hw,ite_eq_right hl,ite_eq_right hq] at ha ⊢
    by_cases hs : dir=.east ∧ seed b (l/2).toNat h.toNat=true
    · rw [ite_eq_left hs]
      exact Or.inl rfl
    · rw [ite_eq_right hs]
      have hA : Agrees (k ||| rest.care) b r := ha
      have hbit : b.testBit i=r.testBit i := by
        apply hA i
        unfold k
        rw [Nat.testBit_or,Nat.testBit_two_pow]
        simp
      have he : turn (b.testBit i) dir=e := by rw [hbit]
      have hsub : Agrees rest.care (b ^^^ k) (r ^^^ k) := by
        intro a hcare
        have hsame : b.testBit a=r.testBit a := by
          apply hA a
          rw [Nat.testBit_or,hcare,Bool.or_true]
        rw [Nat.testBit_xor,Nat.testBit_xor,hsame]
      have hh := ih (l:=l+dLambda e) (h:=h+dHeight e) (dir:=e) hsub
      change loop f (b ^^^ k) q (l+dLambda (turn (b.testBit i) dir))
        (h+dHeight (turn (b.testBit i) dir)) (turn (b.testBit i) dir)=.seed ∨
        loop f (b ^^^ k) q (l+dLambda (turn (b.testBit i) dir))
          (h+dHeight (turn (b.testBit i) dir)) (turn (b.testBit i) dir)=
        (Trace.mk (k ||| rest.care) (k ^^^ rest.flips) rest.stop).finish b
      rw [he]
      exact hh.imp_right (fun h₂ => h₂.trans (finish_step rest b k))

/-- Both inputs follow the same visible action path if the packed care
bits agree, unless the true replay already certifies a standard seed. -/
theorem replay_agrees {fuel b r e q : Nat}
    (ha : (b &&& (replayTrace fuel r e q).care) =
      (r &&& (replayTrace fuel r e q).care)) :
    replay fuel b e q=.seed ∨
      replay fuel b e q=(replayTrace fuel r e q).finish b :=
  loop_agrees ((agrees_iff_mask _ _ _).2 ha)

#print axioms agrees_iff_mask
#print axioms loop_agrees
#print axioms replay_agrees
end LangtonsAnt.Fourteen.ReplayMask
