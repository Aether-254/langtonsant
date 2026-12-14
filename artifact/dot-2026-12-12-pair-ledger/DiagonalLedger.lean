import LangtonsAnt

/-!
# A two-layer diagonal traffic ledger

The layers are levels of x−y, not vertical columns. On a suitably aligned
first exposed pair the front layer can only be entered from the southbound
port, and each such visit reads white. The resulting endpoint bits recover
the *exact* number of east entries at each port of the preceding layer.
-/
namespace LangtonsAnt.DiagonalLedger

def level (p : Point) : Int := p.1-p.2

def ink (q : State) (p : Point) : Nat := if q.board p then 1 else 0

theorem ink_le (q : State) (p : Point) : ink q p ≤ 1 := by
  unfold ink; split <;> omega

/-- Read events, counting times 0,...,n-1. -/
def tally (s : State) (f : State → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tally s f n + f (run s n)

def atSite (p : Point) (q : State) : Nat := if q.pos = p then 1 else 0

def incoming (p : Point) (d : Direction) (q : State) : Nat :=
  if q.pos=p ∧ q.dir=d then 1 else 0

def outgoing (p : Point) (d : Direction) (q : State) : Nat :=
  if q.pos=p ∧ (step q).dir=d then 1 else 0

def darkWest (p : Point) (q : State) : Nat :=
  if q.pos=p ∧ q.dir=.west ∧ q.board p then 1 else 0

variable {s : State} {L : Int} {p : Point} {n t : Nat}

theorem tally_congr {f g : State → Nat}
    (h : ∀ i, i<n → f (run s i)=g (run s i)) : tally s f n=tally s g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,ih (fun i hi => h i (by omega)), h n (by omega)]

theorem tally_zero {f : State → Nat} (hz : tally s f n=0) (ht : t<n) :
    f (run s t)=0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tally] at hz
    by_cases h : n=t
    · subst n;omega
    exact ih (by omega) (by omega)

private theorem translate_count {f g : State → Nat}
    (h : ∀ i, i<n → f (run s i)=g (run s (i+1))) :
    tally s f n + g s=tally s g n + g (run s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    specialize ih (fun i hi => h i (by omega))
    rw [tally,tally,h n (by omega)]
    omega

theorem tally_ink (h : ∀ i, i<n → (run s i).pos=p → (run s i).board p=false) :
    tally s (atSite p) n + ink s p = ink (run s n) p := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    specialize ih (fun i hi => h i (by omega))
    rw [tally,run_succ]
    by_cases he : (run s n).pos=p
    · have hb := h n (by omega) he
      simp only [ink,atSite,step,he,hb,flip_same, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte] at ih ⊢
      omega
    have hn : p ≠ (run s n).pos := Ne.symm he
    simp only [ink,atSite,step,he,flip_other _ hn,↓reduceIte] at ih ⊢
    omega

/-- A local turn/flip identity. A west arrival on black would cost
four units of traffic, which will be impossible on an exposed pair. -/
theorem horizontal_ledger
    (ha : ∀ i, i<n → (run s i).pos=p → (run s i).dir.horizontal=true) :
    tally s (incoming p .east) n + ink (run s n) p + 4*tally s (darkWest p) n =
      2*tally s (outgoing p .south) n + tally s (incoming p .west) n + ink s p := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    specialize ih (fun i hi => ha i (by omega))
    rw [tally,tally,tally,tally,run_succ]
    by_cases he : (run s n).pos=p
    · have hh := ha n (by omega) he
      cases hd : (run s n).dir <;> cases hb : (run s n).board p <;>
        simp only [incoming,ink,darkWest,outgoing,step,he,hb,hd,flip_same,
          Direction.horizontal,turn,Direction.right,Direction.left] at hh ih ⊢ <;>
        simp_all only [Bool.not_true,Bool.not_false,Bool.false_eq_true,and_false, and_true, reduceCtorEq, ↓reduceIte] <;> omega
    have hn : p ≠ (run s n).pos := Ne.symm he
    simp only [incoming,ink,darkWest,outgoing,step,he,flip_other _ hn,false_and,
      ↓reduceIte] at ih ⊢
    omega

/-- No assumption on colours away from the two named levels. -/
structure Exposed (s : State) (L : Int) (n : Nat) : Prop where
  aligned : (L+1)%2=axisParity s
  start : level s.pos<L
  stop : level (run s n).pos<L
  ceiling : ∀ i, i≤n → level (run s i).pos≤L+1

theorem Exposed.horizontal (w : Exposed s L n) (hp : level p=L)
    (t : Nat) (h : (run s t).pos=p) : (run s t).dir.horizontal=true := by
  have he := w.aligned.trans (axisParity_run s t).symm
  unfold axisParity at he
  rw [h] at he
  unfold level at hp
  unfold weight at he
  cases hd : (run s t).dir.horizontal <;> rw [hd] at he <;> simp only [Bool.false_eq_true,↓reduceIte] at he
  · omega

theorem Exposed.front (w : Exposed s L n) (hp : level p=L+1)
    (ht : t<n) (h : (run s t).pos=p) :
    (run s t).dir=.south ∧ (run s t).board p=false ∧ (run s (t+1)).dir=.west := by
  have he := w.aligned.trans (axisParity_run s t).symm
  unfold axisParity at he
  rw [h] at he
  have hd : (run s t).dir=.south := by
    cases t with
    | zero => have := w.start; rw [run_zero] at h; rw [h] at this;omega
    | succ t =>
      have mv : (run s (t+1)).pos = move (run s t).pos (run s (t+1)).dir := rfl
      have hc := w.ceiling t (by omega)
      rw [h] at mv
      cases hx : (run s (t+1)).dir <;> rw [hx] at he mv <;>
        simp only [Direction.horizontal,Bool.false_eq_true,↓reduceIte,move] at he mv
      all_goals first | rfl | (unfold level at hp hc; unfold weight at he; rw [mv] at hp he;omega)
  have hc := w.ceiling (t+1) ht
  refine ⟨hd,?_⟩
  cases hb : (run s t).board p <;>
    simp [step,h,hd,hb,turn,Direction.right,Direction.left] at hc ⊢
  simp only [level,move] at hp hc
  omega

theorem Exposed.front_ink (w : Exposed s L n) (hp : level p=L+1)
    (hb : s.board p=false) : tally s (atSite p) n = ink (run s n) p := by
  have h := tally_ink (s:=s) (p:=p) (n:=n) (fun _ hi he => (w.front hp hi he).2.1)
  simpa only [ink,hb,Bool.false_eq_true,↓reduceIte,Nat.add_zero] using h

theorem Exposed.south_count (w : Exposed s L n) (hp : level p=L)
    (hb : s.board (move p .south)=false) :
    tally s (outgoing p .south) n = ink (run s n) (move p .south) := by
  let a := move p .south
  have ha : level a=L+1 := by simp only [a,level,move] at *;omega
  have hg : ∀ i, i<n → outgoing p .south (run s i) = atSite a (run s (i+1)) := by
    intro i hi
    by_cases h : (run s (i+1)).pos=a
    · have ht : i+1<n := by
        apply Nat.lt_of_not_ge;intro hx
        rw [show i+1=n by omega] at h
        have := w.stop;rw [h] at this;omega
      have hd := (w.front ha ht h).1
      have hm : (run s (i+1)).pos = move (run s i).pos (run s (i+1)).dir := rfl
      rw [h,hd] at hm
      have he : (run s i).pos=p := by
        have hx := congrArg Prod.fst hm
        have hy := congrArg Prod.snd hm
        simp only [a,move] at hx hy
        apply Prod.ext <;> omega
      change (step (run s i)).dir=.south at hd
      simp only [outgoing,atSite,h,he,hd,true_and,↓reduceIte]
    have hn : ¬ ((run s i).pos=p ∧ (step (run s i)).dir=.south) := by
      rintro ⟨he,hd⟩
      apply h
      change move (run s i).pos (step (run s i)).dir=a
      rw [he,hd]
    simp only [outgoing,atSite,h,hn,↓reduceIte]
  have eq := translate_count hg
  have hs : s.pos ≠ a := by intro h; have := w.start;rw [h] at this;omega
  have ht : (run s n).pos ≠ a := by intro h; have := w.stop;rw [h] at this;omega
  rw [show atSite a s=0 by simp [atSite,hs],show atSite a (run s n)=0 by simp [atSite,ht],
    Nat.add_zero,Nat.add_zero] at eq
  exact eq.trans (w.front_ink ha hb)

theorem Exposed.west_count (w : Exposed s L n) (hp : level p=L)
    (hb : s.board (move p .east)=false) :
    tally s (incoming p .west) n = ink (run s n) (move p .east) := by
  let a := move p .east
  have ha : level a=L+1 := by simp only [a,level,move] at *;omega
  have hg : ∀ i, i<n → atSite a (run s i) = incoming p .west (run s (i+1)) := by
    intro i hi
    by_cases h : (run s i).pos=a
    · have hd := (w.front ha hi h).2.2
      have hm : (run s (i+1)).pos=p := by
        change move (run s i).pos (run s (i+1)).dir=p
        rw [h,hd]
        simp [a,move]
      simp only [incoming,atSite,h,hd,hm,true_and,↓reduceIte]
    have hn : ¬ ((run s (i+1)).pos=p ∧ (run s (i+1)).dir=.west) := by
      rintro ⟨he,hd⟩
      change move (run s i).pos (run s (i+1)).dir=p at he
      rw [hd] at he
      apply h
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      simp only [move] at hx hy
      apply Prod.ext <;> simp only [a,move] <;> omega
    simp only [atSite,incoming,h,hn,↓reduceIte]
  have eq := translate_count hg
  have hs : s.pos≠p := by intro h;have := w.start;rw [h] at this;omega
  have ht : (run s n).pos≠p := by intro h;have := w.stop;rw [h] at this;omega
  rw [show incoming p .west s=0 by simp [incoming,hs],
    show incoming p .west (run s n)=0 by simp [incoming,ht],
    Nat.add_zero,Nat.add_zero] at eq
  exact eq.symm.trans (w.front_ink ha hb)

/-- Exact per-port balance and exclusion of dark west reads. Only the
initial colours of the centre, its southern neighbour and its eastern
neighbour are assumed. -/
theorem Exposed.port (w : Exposed s L n) (hp : level p=L)
    (hc : s.board p=false) (hs : s.board (move p .south)=false)
    (he : s.board (move p .east)=false) :
    tally s (incoming p .east) n + ink (run s n) p =
      2*ink (run s n) (move p .south)+ink (run s n) (move p .east) ∧
    ∀ i, i<n → (run s i).pos=p → (run s i).dir=.west → (run s i).board p=false := by
  have hc' : ink s p=0 := by simp [ink,hc]
  have h := horizontal_ledger (n:=n) (s:=s) (p:=p) (fun i _ => w.horizontal hp i)
  rw [hc',Nat.add_zero,w.south_count hp hs,w.west_count hp he] at h
  have := ink_le (run s n) (move p .south)
  have := ink_le (run s n) (move p .east)
  have hz : tally s (darkWest p) n=0 := by omega
  refine ⟨by omega,?_⟩
  intro i hi hx hd
  have he' := tally_zero hz hi
  cases hb : (run s i).board p <;> simp [darkWest,hx,hd,hb] at he' ⊢

#print axioms Exposed.port

end LangtonsAnt.DiagonalLedger
