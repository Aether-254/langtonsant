import TwelveRun
namespace LangtonsAnt.Twelve
open WidthTen (Outcome)

private structure Tracks (X B : Int) (a b x H : Nat) (east : Bool) (s : State) : Prop where
  col : ColMask X B s.board a
  tape : Tape (X+1) B s.board b
  xpos : s.pos.1 = X+x
  ypos : weight s.pos = B+H-1
  dir : s.dir = horizontal east
  west : x=0 → east=false

private theorem Tracks.seed {X B : Int} {a b x H : Nat} {east : Bool} {s : State}
    (t : Tracks X B a b x H east s) (hx : 0 < x)
    (hg : isSeed b x H east = true) : Subband.Embedded 13 B s := by
  have hpos := t.xpos
  have hwt := t.ypos
  apply (Subband.gate_iff t.tape (by omega)).mp
  simp only [isSeed,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hg
  obtain ⟨⟨he,hh⟩,_,h⟩ := hg
  simp only [Subband.gate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  rw [show (s.pos.1-(X+1)).toNat = x-1 by omega,
    show (weight s.pos-B-2).toNat = H-3 by omega]
  exact ⟨⟨by rw [t.dir,he];rfl,by omega,by omega⟩,h⟩

private theorem ColMask.keep {X B : Int} {q : Board} {p : Point} {a : Nat}
    (ha : ColMask X B q a) (hx : X < p.1) : ColMask X B (flip q p) a := by
  intro r hr h₀ h₁
  rw [flip_other _ (by intro h;subst r;omega : r ≠ p)]
  exact ha _ hr h₀ h₁

private theorem horizontal_turn (c east : Bool) :
    turn c (horizontal east) = vertical (c == east) := by cases c <;> cases east <;> rfl

private theorem vertical_turn (c up : Bool) :
    turn c (vertical up) = horizontal (c != up) := by cases c <;> cases up <;> rfl

private theorem shift_cast {n : Nat} (hn : 0<n) (u : Bool) :
    (shift n u : Int) = (n:Int) + (if u then 1 else -1) := by
  cases u <;> simp [shift] <;> omega

private theorem vertical_move (p : Point) (u : Bool) :
    (move p (vertical u)).1 = p.1 ∧
      weight (move p (vertical u)) = weight p + if u then 1 else -1 := by
  cases u <;> simp [vertical,weight,move] <;> omega

private theorem horizontal_move (p : Point) (u : Bool) :
    (move p (horizontal u)).1 = p.1 + (if u then 1 else -1) ∧
      weight (move p (horizontal u)) = weight p + if u then 1 else -1 := by
  cases u <;> simp [horizontal,weight,move] <;> omega


private theorem Tracks.advance {X B : Int} {a b x H : Nat} {east : Bool} {s : State}
    (t : Tracks X B a b x H east s) (hx : 0 < x)
    (h₀ : B ≤ weight s.pos ∧ weight s.pos ≤ B+12)
    (h₁ : B ≤ weight (step s).pos ∧ weight (step s).pos ≤ B+12) :
    let base := 13*(x-1)
    let i := base+(H-1)
    let up := b.testBit i == east
    let M := shift H up
    let j := base+(M-1)
    let right := b.testBit j != up
    inBand M = true ∧
      Tracks X B a (b ^^^ 2^i ^^^ 2^j) (shift x right) (shift M right) right
        (step (step s)) := by
  let p := s.pos
  let r := step s
  let q := r.pos
  let base := 13*(x-1)
  let i := base+(H-1)
  let up := b.testBit i == east
  let M := shift H up
  let j := base+(M-1)
  let right := b.testBit j != up
  have hpos : p.1 = X+x := t.xpos
  have hwt : weight p = B+H-1 := t.ypos
  change B ≤ weight p ∧ weight p ≤ B+12 at h₀
  change B ≤ weight q ∧ weight q ≤ B+12 at h₁
  have hx₀ : X+1 ≤ p.1 := by omega
  have hi : 13*(p.1-(X+1)).toNat+(weight p-B).toNat = i := by
    dsimp [i,base];omega
  have hm := t.tape.flip_at hx₀ h₀.1 (by omega)
  rw [hi] at hm
  have hd : r.dir = vertical up := by
    change turn (s.board p) s.dir = _
    rw [t.dir,t.tape p hx₀ h₀.1 (by omega),hi,horizontal_turn]
  have hmove : q = move p (vertical up) := by
    change move p r.dir = _
    rw [hd]
  obtain ⟨hqx,hqy⟩ := vertical_move p up
  rw [←hmove] at hqx hqy
  have hM : (M:Int) = H + (if up then 1 else -1 : Int) := shift_cast (by omega) up
  have hqwt : weight q = B+M-1 := by omega
  have hne : q ≠ p := by
    intro he
    rw [he] at hqy
    split at hqy <;> omega
  have hx₁ : X+1 ≤ q.1 := by omega
  have hj : 13*(q.1-(X+1)).toNat+(weight q-B).toNat = j := by
    dsimp [j,base];omega
  have hm' := hm.flip_at hx₁ h₁.1 (by omega)
  rw [hj] at hm'
  have hd' : (step r).dir = horizontal right := by
    change turn (flip s.board p q) r.dir = _
    rw [flip_other _ hne,t.tape q hx₁ h₁.1 (by omega),hj,hd,vertical_turn]
  have ho : (step r).pos = move q (horizontal right) := by
    change move q (step r).dir = _
    rw [hd']
  obtain ⟨hox,hoy⟩ := horizontal_move q right
  rw [←ho] at hox hoy
  have hc : ColMask X B r.board a := t.col.keep (p:=p) (by omega)
  have hc' : ColMask X B (step r).board a := hc.keep (p:=q) (by omega)
  have hw : shift x right = 0 → right = false := by
    cases right <;> simp [shift]
  have hshift := shift_cast hx right
  have hshift' := shift_cast (by omega : 0<M) right
  change inBand M = true ∧ Tracks X B a (b ^^^ 2^i ^^^ 2^j)
    (shift x right) (shift M right) right (step r)
  refine ⟨?_,hc',hm',by omega,by omega,hd',hw⟩
  simp [inBand];omega

/-- Replay witnesses are about the actual trajectory at absolute time t.
The timeout branch is deliberately vacuous; the row checker rejects it. -/
def Evidence (s : State) (X B : Int) (a t : Nat) : Outcome → Prop
  | .timeout => True
  | .wall => False
  | .seed => ∃ j, t ≤ j ∧ Subband.Embedded 13 B (run s j)
  | .west z y => ∃ j, t ≤ j ∧ (run s j).pos.1=X ∧ (run s j).dir=.west ∧
      weight (run s j).pos-B=y ∧ ColMask X B (run s j).board a ∧ Tape (X+1) B (run s j).board z

private theorem Evidence.earlier {s : State} {X B : Int} {a i j : Nat} {o : Outcome}
    (h : Evidence s X B a j o) (hle : i ≤ j) : Evidence s X B a i o := by
  cases o with
  | timeout => trivial
  | wall => exact h
  | seed =>
    obtain ⟨k,hk,hs⟩ := h
    exact ⟨k,by omega,hs⟩
  | west z y =>
    obtain ⟨k,hk,hs⟩ := h
    exact ⟨k,by omega,hs⟩

private theorem paired_sound {s : State} {X B : Int} {a b x H t : Nat} {east : Bool}
    (hs : ∀ i, B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+12)
    (h : Tracks X B a b x H east (run s t)) (k : Nat) :
    Evidence s X B a t (paired k b x H east) := by
  induction k generalizing t b x H east with
  | zero => trivial
  | succ k ih =>
    have hwt := h.ypos
    have hh := hs t
    have hin : inBand H = true := by simp [inBand];omega
    rw [paired,hin]
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,beq_iff_eq]
    by_cases hx : x=0
    · rw [ite_eq_left hx]
      have hpos := h.xpos
      exact ⟨t,by omega,by omega,by rw [h.dir,h.west hx];rfl,by omega,h.col,h.tape⟩
    rw [ite_eq_right hx]
    by_cases hg : isSeed b x H east = true
    · rw [ite_eq_left hg]
      exact ⟨t,Nat.le_refl _,h.seed (by omega) hg⟩
    rw [ite_eq_right hg]
    obtain ⟨hin',hnext⟩ := h.advance (by omega) hh (hs (t+1))
    simp only [hin',Bool.not_true,Bool.false_eq_true,↓reduceIte]
    exact (ih (t:=t+2) hnext).earlier (by omega)

theorem replay_sound {s : State} {X B : Int} {a b t : Nat} (k : Nat)
    (hs : ∀ i, B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+12)
    (hx : (run s t).pos.1=X+1) (hd : (run s t).dir=.east)
    (ha : ColMask X B (run s t).board a) (hz : Tape (X+1) B (run s t).board b) :
    Evidence s X B a t (replay k b (weight (run s t).pos-B)) := by
  have hp := hs t
  exact paired_sound (t:=t) (x:=1) (H:=(weight (run s t).pos-B).toNat+1) (east:=true)
    hs ⟨ha,hz,by omega,by omega,hd,by decide⟩ k

#print axioms replay_sound

end LangtonsAnt.Twelve
