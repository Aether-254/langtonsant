import FourteenReplayMask

/-! Masked prefixes also accelerate seeds that should be tested at a
specified target pose, rather than only full wall/west paths. -/
namespace LangtonsAnt.Fourteen.ReplayMask

set_option maxHeartbeats 0
set_option maxRecDepth 12000

structure Flight where
  care : Nat
  flips : Nat
  l : Int
  h : Int
  d : Direction
  deriving Repr

def Flight.prepend (f : Flight) (k : Nat) : Flight :=
  { f with care := k ||| f.care, flips := k ^^^ f.flips }

def flight : Nat → Nat → Nat → Int → Int → Direction → Option Flight
  | 0, _, _, l, h, d => some ⟨0,0,l,h,d⟩
  | j+1, r, q, l, h, d =>
    if h<0 ∨ 14<h then none
    else if l<0 then none
    else if q≤(l/2).toNat then none
    else
      let i := 15*(l/2).toNat+h.toNat
      let k := 2^i
      let e := turn (r.testBit i) d
      (flight j (r ^^^ k) q (l+dLambda e) (h+dHeight e) e).map
        (fun f => f.prepend k)

private theorem first_bit {i b r : Nat} {f : Flight}
    (ha : Agrees (f.prepend (2^i)).care b r) : b.testBit i=r.testBit i := by
  apply ha
  change ((2^i) ||| f.care).testBit i=true
  rw [Nat.testBit_or,Nat.testBit_two_pow]
  simp

private theorem agree_after {k b r : Nat} {f : Flight}
    (ha : Agrees (f.prepend k).care b r) : Agrees f.care (b ^^^ k) (r ^^^ k) := by
  intro i hi
  have he : b.testBit i=r.testBit i := by
    apply ha
    change (k ||| f.care).testBit i=true
    rw [Nat.testBit_or,hi,Bool.or_true]
  rw [Nat.testBit_xor,Nat.testBit_xor,he]

/-- The true replay may detect a seed along the masked prefix. Otherwise
it reaches the recorded frame with exactly the recorded flips. -/
theorem loop_from_flight {j fuel b r q : Nat} {l h : Int} {dir : Direction}
    {g : Flight} (hj : j≤fuel) (hf : flight j r q l h dir=some g)
    (ha : Agrees g.care b r) :
    loop fuel b q l h dir=.seed ∨
      loop fuel b q l h dir=loop (fuel-j) (b ^^^ g.flips) q g.l g.h g.d := by
  induction j generalizing fuel b r l h dir g with
  | zero =>
    have he : g = ⟨0,0,l,h,dir⟩ := (Option.some.inj hf).symm
    subst g
    exact Or.inr (by simp)
  | succ j ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      by_cases hw : h<0 ∨ 14<h
      · simp [flight,hw] at hf
      by_cases hl : l<0
      · simp [flight,hw,hl] at hf
      by_cases hq : q≤(l/2).toNat
      · simp [flight,hw,hl,hq] at hf
      by_cases hseed : dir=.east ∧ seed b (l/2).toNat h.toNat=true
      · simp [loop,hw,hl,hq,hseed]
      · let i := 15*(l/2).toNat+h.toNat
        let k := 2^i
        let e := turn (r.testBit i) dir
        simp only [loop,flight,ite_eq_right hw,ite_eq_right hl,ite_eq_right hq,
          ite_eq_right hseed] at hf ⊢
        change (flight j (r ^^^ k) q (l+dLambda e) (h+dHeight e) e).map
          (fun z => z.prepend k)=some g at hf
        cases hh : flight j (r ^^^ k) q (l+dLambda e) (h+dHeight e) e with
        | none => rw [hh] at hf; contradiction
        | some z =>
          rw [hh] at hf
          have hg : g=z.prepend k := (Option.some.inj hf).symm
          subst g
          have he : turn (b.testBit i) dir=e := by
            have hbit := first_bit (i:=i) ha
            rw [hbit]
          have hrec := ih (by omega : j≤f) hh (agree_after ha)
          change loop f (b ^^^ k) q (l+dLambda (turn (b.testBit i) dir))
            (h+dHeight (turn (b.testBit i) dir)) (turn (b.testBit i) dir)=.seed ∨
            loop f (b ^^^ k) q (l+dLambda (turn (b.testBit i) dir))
              (h+dHeight (turn (b.testBit i) dir)) (turn (b.testBit i) dir)=
            loop (f+1-(j+1)) (b ^^^ (k ^^^ z.flips)) q z.l z.h z.d
          rw [he,show f+1-(j+1)=f-j by omega,←Nat.xor_assoc]
          exact hrec

def replayFlight (j r e q : Nat) : Option Flight := flight j r q 0 e .east

def Flight.checkSeed (g : Flight) (b q : Nat) : Bool :=
  decide (0≤g.h ∧ g.h≤14 ∧ 0≤g.l ∧ (g.l/2).toNat<q ∧ g.d=.east) &&
    seed (b ^^^ g.flips) (g.l/2).toNat g.h.toNat

theorem replay_seed_of_flight {j fuel b r e q : Nat} {g : Flight}
    (hj : j<fuel) (hf : replayFlight j r e q=some g)
    (ha : (b &&& g.care)=(r &&& g.care)) (hs : g.checkSeed b q=true) :
    replay fuel b e q=.seed := by
  have h := loop_from_flight (Nat.le_of_lt hj) hf ((agrees_iff_mask _ _ _).2 ha)
  rcases h with h|h
  · exact h
  · change replay fuel b e q=loop (fuel-j) (b ^^^ g.flips) q g.l g.h g.d at h
    rw [h]
    obtain ⟨⟨hh,hh',hl,hq,hd⟩,hs⟩ := (by
      simpa only [Flight.checkSeed,Bool.and_eq_true,decide_eq_true_eq] using hs :
      (0≤g.h ∧ g.h≤14 ∧ 0≤g.l ∧ (g.l/2).toNat<q ∧ g.d=.east) ∧
        seed (b ^^^ g.flips) (g.l/2).toNat g.h.toNat=true)
    obtain ⟨k,hk⟩ : ∃ k, fuel-j=k+1 := ⟨fuel-j-1,by omega⟩
    rw [hk,loop,ite_eq_right (show ¬ (g.h<0 ∨ 14<g.h) by omega),
      ite_eq_right (show ¬g.l<0 by omega),
      ite_eq_right (show ¬q≤(g.l/2).toNat by omega),ite_eq_left ⟨hd,hs⟩]

#print axioms loop_from_flight
#print axioms replay_seed_of_flight
end LangtonsAnt.Fourteen.ReplayMask
