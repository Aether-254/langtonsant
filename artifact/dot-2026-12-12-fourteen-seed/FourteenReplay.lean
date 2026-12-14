import FourteenVisibleSeed
import SingleFlipReduction

namespace LangtonsAnt.Fourteen

set_option maxHeartbeats 0
set_option maxRecDepth 10000

def lambda (p : Point) : Int := p.1-p.2

def relLambda (X B : Int) (p : Point) : Int := lambda p-(2*X-B)
def relHeight (B : Int) (p : Point) : Int := weight p-B

def westPoint (X B : Int) (h : Nat) : Point :=
  (X + ((h/2 : Nat) : Int), B-X + ((h/2 : Nat) : Int) + 1)

def dLambda : Direction → Int
  | .east | .south => 1
  | .west | .north => -1

def dHeight : Direction → Int
  | .east | .north => 1
  | .west | .south => -1

inductive Outcome where
  | wall
  | seed
  | west (b h : Nat)
  | timeout
  deriving Repr, DecidableEq

def loop : Nat → Nat → Nat → Int → Int → Direction → Outcome
  | 0, _, _, _, _, _ => .timeout
  | fuel+1, b, q, l, h, dir =>
    if h<0 ∨ 14<h then .wall
    else if l<0 then
      if l = -1 ∧ dir = .north ∧ h%2=1 then .west b h.toNat else .timeout
    else if q≤(l/2).toNat then .timeout
    else if dir=.east ∧ seed b (l/2).toNat h.toNat=true then .seed
    else
      let i := 15*(l/2).toNat+h.toNat
      let e := turn (b.testBit i) dir
      loop fuel (b ^^^ 2^i) q (l+dLambda e) (h+dHeight e) e

def replay (fuel b e q : Nat) : Outcome := loop fuel b q 0 e .east

theorem point_lambda (X B : Int) (p h : Nat) :
    relLambda X B (point X B p h) = 2*(p:Int)+(h%2:Nat) := by
  simp only [relLambda,lambda,point]
  omega

theorem westPoint_lambda (X B : Int) (h : Nat) :
    relLambda X B (westPoint X B h) = -1 := by
  simp [relLambda,westPoint,lambda]
  omega

private theorem at_visible {X B : Int} {p : Point}
    (hl : 0≤relLambda X B p) (hh : 0≤relHeight B p) :
    p=point X B ((relLambda X B p)/2).toNat (relHeight B p).toNat := by
  have hel : 0≤relLambda X B p / 2 := by omega
  have h0 : (((relLambda X B p / 2).toNat:Nat):Int)=relLambda X B p / 2 :=
    Int.toNat_of_nonneg hel
  have h1 : (((relHeight B p).toNat:Nat):Int)=relHeight B p :=
    Int.toNat_of_nonneg hh
  apply Prod.ext <;> simp only [point] <;>
    unfold relLambda relHeight lambda weight at * <;> omega

private theorem at_west {X B : Int} {p : Point}
    (hl : relLambda X B p = -1) (hh : 0≤relHeight B p)
    (ho : relHeight B p % 2 = 1) :
    p=westPoint X B (relHeight B p).toNat := by
  have h : (((relHeight B p).toNat:Nat):Int)=relHeight B p :=
    Int.toNat_of_nonneg hh
  apply Prod.ext <;> simp only [westPoint] <;>
    unfold relLambda relHeight lambda weight at * <;> omega

private theorem move_l (p : Point) (d : Direction) :
    relLambda X B (move p d)=relLambda X B p+dLambda d := by
  cases d <;> simp [move,relLambda,lambda,dLambda] <;> omega

private theorem move_h (p : Point) (d : Direction) :
    relHeight B (move p d)=relHeight B p+dHeight d := by
  cases d <;> simp [move,relHeight,weight,dHeight] <;> omega

def Before (X B : Int) (q : Nat) (s : State) (t : Nat) : Prop :=
  ∀ i<t, 0≤relLambda X B (run s i).pos ∧ relLambda X B (run s i).pos<2*(q:Int)

def WestAt (X B : Int) (s : State) (t b h : Nat) : Prop :=
  h≤13 ∧ h%2=1 ∧
  (run s t).pos=westPoint X B h ∧ (run s t).dir=.north ∧
  Visible X B (run s t).board b ∧
  ∀ p, lambda p<2*X-B → (run s t).board p=s.board p

def Sound (X B : Int) (q : Nat) (s : State) (fuel : Nat) : Outcome → Prop
  | .wall => ∃ t<fuel, Before X B q s t ∧
      (weight (run s t).pos < B ∨ B+14 < weight (run s t).pos)
  | .seed => EventuallyStandard s
  | .west b h => ∃ t<fuel, Before X B q s t ∧ WestAt X B s t b h
  | .timeout => True

private theorem run_step_add (s : State) (n : Nat) : run (step s) n = run s (n+1) := by
  rw [Nat.add_comm,run_add]
  rfl

private theorem Before.prepend {X B : Int} {q t : Nat} {s : State}
    (h0 : 0≤relLambda X B s.pos) (hq : relLambda X B s.pos<2*(q:Int))
    (h : Before X B q (step s) t) : Before X B q s (t+1) := by
  intro i hi
  cases i with
  | zero => exact ⟨h0,hq⟩
  | succ j =>
    have hh := h j (by omega)
    simpa only [run_step_add] using hh

private theorem Sound.prepend {X B : Int} {q f : Nat} {s : State} {o : Outcome}
    (h0 : 0≤relLambda X B s.pos) (hq : relLambda X B s.pos<2*(q:Int))
    (h : Sound X B q (step s) f o) : Sound X B q s (f+1) o := by
  cases o with
  | timeout => trivial
  | seed => exact EventuallyStandard.of_run (n:=1) h
  | wall =>
    obtain ⟨t,ht,hb,hw⟩ := h
    refine ⟨t+1,by omega,hb.prepend h0 hq,?_⟩
    simpa only [run_step_add] using hw
  | west b j =>
    obtain ⟨t,ht,hb,hh,ho,hp,hd,hv,ha⟩ := h
    refine ⟨t+1,by omega,hb.prepend h0 hq,hh,ho,?_,?_,?_,?_⟩
    · simpa only [run_step_add] using hp
    · simpa only [run_step_add] using hd
    · simpa only [run_step_add] using hv
    · intro p hl
      have he : p≠s.pos := by
        intro e
        subst p
        unfold relLambda at h0
        omega
      have hEq := (ha p hl).trans (show (step s).board p=s.board p from flip_other _ he)
      simpa only [run_step_add] using hEq

theorem loop_sound {X B : Int} {s : State} {b q fuel : Nat}
    (hb : Visible X B s.board b) :
    Sound X B q s fuel
      (loop fuel b q (relLambda X B s.pos) (relHeight B s.pos) s.dir) := by
  induction fuel generalizing s b with
  | zero => trivial
  | succ f ih =>
    let l := relLambda X B s.pos
    let h := relHeight B s.pos
    change Sound X B q s (f+1) (loop (f+1) b q l h s.dir)
    unfold loop
    by_cases hw : h<0 ∨ 14<h
    · rw [ite_eq_left hw]
      refine ⟨0,by omega,?_ ,?_⟩
      · intro i hi; omega
      · change weight s.pos < B ∨ B+14 < weight s.pos
        unfold h relHeight at hw
        omega
    · rw [ite_eq_right hw]
      have h0 : 0≤h := by omega
      have h14 : h≤14 := by omega
      by_cases hl : l<0
      · rw [ite_eq_left hl]
        by_cases hwest : l = -1 ∧ s.dir=.north ∧ h%2=1
        · rw [ite_eq_left hwest]
          refine ⟨0,by omega,?_,by omega,by omega,at_west hwest.1 h0 hwest.2.2,
            hwest.2.1,hb,?_⟩
          · intro i hi; omega
          · intro p _; rfl
        · rw [ite_eq_right hwest]
          trivial
      · rw [ite_eq_right hl]
        let p := (l/2).toNat
        let j := h.toNat
        have hp : s.pos=point X B p j := at_visible (by omega : 0≤l) h0
        by_cases hend : q≤p
        · rw [ite_eq_left hend]
          trivial
        · rw [ite_eq_right hend]
          by_cases hs : s.dir=.east ∧ seed b p j=true
          · rw [ite_eq_left hs]
            exact seed_sound hb hp hs.1 hs.2
          · rw [ite_eq_right hs]
            let e := turn (b.testBit (15*p+j)) s.dir
            have he : turn (s.board s.pos) s.dir=e := by
              unfold e
              rw [hp,hb p j (by omega)]
            have hh : j≤14 := by dsimp [j]; omega
            let b' := b ^^^ 2^(15*p+j)
            have hb' : Visible X B (step s).board b' := by
              change Visible X B (flip s.board s.pos) b'
              rw [hp]
              exact hb.flip_at hh
            have hl' : relLambda X B (step s).pos=l+dLambda e := by
              change relLambda X B (move s.pos (turn (s.board s.pos) s.dir))=_
              rw [he,move_l]
            have hh' : relHeight B (step s).pos=h+dHeight e := by
              change relHeight B (move s.pos (turn (s.board s.pos) s.dir))=_
              rw [he,move_h]
            have hd' : (step s).dir=e := he
            have hnext := ih hb'
            rw [hl',hh',hd'] at hnext
            have hq' : l<2*(q:Int) := by
              dsimp [p] at hend
              omega
            exact hnext.prepend (by omega : 0≤l) hq'

theorem replay_sound {X B : Int} {s : State} {b e q fuel : Nat}
    (he : e%2=0) (hp : s.pos=point X B 0 e) (hd : s.dir=.east)
    (hv : Visible X B s.board b) :
    Sound X B q s fuel (replay fuel b e q) := by
  have h := loop_sound (fuel:=fuel) (q:=q) hv
  have hl : relLambda X B s.pos=0 := by rw [hp,point_lambda,he]; decide
  have hh : relHeight B s.pos=e := by rw [hp]; unfold relHeight; rw [point_weight]; omega
  rw [hl,hh,hd] at h
  exact h

/-- A successful replay through a band-bound orbit cannot read the far fence.
The observed west return is consequently strictly earlier than that visit. -/
theorem replay_temporal {X B : Int} {s : State} {b e q fuel N : Nat}
    (he : e%2=0) (hp : s.pos=point X B 0 e) (hd : s.dir=.east)
    (hv : Visible X B s.board b)
    (hband : ∀ i≤N, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+14)
    (hfar : 2*(X+(q:Int))-B≤lambda (run s N).pos)
    (hok : replay fuel b e q ≠ .timeout) :
    EventuallyStandard s ∨
      ∃ b' h t, replay fuel b e q=.west b' h ∧ 0<t ∧ t<N ∧ WestAt X B s t b' h := by
  have hs := replay_sound (fuel:=fuel) (q:=q) he hp hd hv
  have hfar' : 2*(q:Int)≤relLambda X B (run s N).pos := by
    unfold relLambda
    omega
  generalize hR : replay fuel b e q = o at hs hok
  cases o with
  | timeout => exact False.elim (hok rfl)
  | seed => exact Or.inl hs
  | wall =>
    obtain ⟨t,_,hbefore,hwall⟩ := hs
    have ht : t≤N := by
      by_cases hb : t≤N
      · exact hb
      · have hh := hbefore N (by omega)
        omega
    have hb := hband t ht
    exact False.elim (by omega)
  | west b' h =>
    obtain ⟨t,_,hbefore,hw⟩ := hs
    have hl : relLambda X B (run s t).pos = -1 := by
      rw [hw.2.2.1,westPoint_lambda]
    have ht : t<N := by
      by_cases hlt : N<t
      · have hh := hbefore N hlt
        omega
      · by_cases hEq : t=N
        · rw [hEq] at hl
          omega
        · omega
    have hp0 : 0<t := by
      by_cases ht0 : t=0
      · subst t
        change relLambda X B s.pos = -1 at hl
        rw [hp,point_lambda,he] at hl
        omega
      · omega
    exact Or.inr ⟨b',h,t,rfl,hp0,ht,hw⟩

#print axioms loop_sound
#print axioms replay_sound
#print axioms replay_temporal
end LangtonsAnt.Fourteen
