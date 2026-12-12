import RefinedClock
import DoubleRecordSearch

namespace LangtonsAnt.FrontClock.Double

open Refined

/-- `z` is the fixed target at the first double record; `n` counts
actual remaining steps and `f` bounds them in pairs. -/
private structure Trip (X Y : Int) (f n : Nat) (s z : State) : Prop where
  within : n ≤ 2*f
  first : ∀ k, k < n → (run s k).pos.1 < X+2
  last : run s n = z
  finish : z.pos.1 = X+2
  offset : (z.pos.2-Y).natAbs ≤ 2
  aligned : axisParity s = (X+Y+1)%2

private theorem Trip.skip {X Y : Int} {f n k t : Nat} {s z : State}
    (h : Trip X Y f n s z) (hk : k ≤ n) (ht : 2*t ≤ k) :
    Trip X Y (f-t) (n-k) (run s k) z := by
  refine ⟨by have := h.within; omega, ?_, ?_, h.finish, h.offset, ?_⟩
  · intro i hi
    rw [← run_add]
    apply h.first
    omega
  · rw [← run_add, show k+(n-k)=n by omega, h.last]
  · exact (axisParity_run s k).trans h.aligned

private def horizontal (s : State) : Int := if s.dir.horizontal then 1 else 0

private theorem vertical_length (s : State) (n : Nat) :
    2 * ((run s n).pos.2-s.pos.2).natAbs ≤
      (n:Int) + horizontal s - horizontal (run s n) := by
  have h (q : State) :
      2 * ((step q).pos.2 - q.pos.2).natAbs ≤ 1 + horizontal q - horizontal (step q) := by
    cases hq : q.dir <;> cases hb : q.board q.pos <;>
      simp [horizontal,step,move,turn,Direction.horizontal,Direction.right,Direction.left,hq,hb] <;> omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [run_succ]
    have := h (run s n)
    omega

private theorem Trip.bounds {X Y x y : Int} {e : Bool} {f n : Nat} {s z : State}
    (h : Trip X Y f n s z) (hp : s.pos = (X+x,Y+y)) (hd : s.dir = face e) :
    2 ≤ x+f ∧ y.natAbs ≤ f+2 := by
  have hm := hor_length s hd n
  have hv := vertical_length s n
  rw [h.last,hp] at hm hv
  have hf := h.finish
  have hy := h.offset
  have hw := h.within
  have h1 : horizontal s ≤ 1 := by unfold horizontal; split <;> omega
  have h2 : 0 ≤ horizontal z := by unfold horizontal; split <;> omega
  omega

private theorem Trip.two {X Y x y : Int} {f n : Nat} {s z : State}
    (h : Trip X Y f n s z) (hp : s.pos = (X+x,Y+y))
    (hp' : (run s 1).pos.1 = X+x) (hx : x < 2) :
    2 ≤ n := by
  have he := h.finish
  rw [← h.last] at he
  cases n with
  | zero => rw [run_zero,hp] at he; omega
  | succ n =>
    cases n with
    | zero => change (run s 1).pos.1 = X+2 at he; omega
    | succ n => omega

private def Logged (X : Int) (l : Log) (z : State) : Prop :=
  ∀ a ∈ l, z.board (X+(2+a.1),z.pos.2+a.2.1) = a.2.2

private def Waiting (X Y : Int) (v : View) (b : Board) (z : State) : Prop :=
  ∀ i j, -4 ≤ i → i < 0 → v i j = none →
    b (X+i,Y+j) = z.board (X+(2+i),z.pos.2+j)

private theorem record {X Y x y : Int} {v : View} {b : Board} {z : State}
    {l : Log} {c : Bool} (hl : Logged X l z) (hw : Waiting X Y v b z)
    (hc : b (X+x,Y+y) = c) :
    Logged X (remember v l x y c) z ∧
    Waiting X Y (put v x y (!c)) (flip b (X+x,Y+y)) z := by
  constructor
  · unfold remember
    split
    · rename_i hv
      intro a ha
      cases List.mem_cons.mp ha with
      | inl h => subst a; exact (hw x y hv.1 hv.2.1 hv.2.2).symm.trans hc
      | inr h => exact hl a h
    · exact hl
  · intro i j hi hj hv
    unfold put at hv
    split at hv
    · contradiction
    · rename_i hn
      have he : (X+i,Y+j) ≠ (X+x,Y+y) := by
        intro h
        simp only [Prod.mk.injEq] at h
        omega
      rw [flip_other _ he]
      exact hw _ _ hi hj hv

private theorem no_clash {X Y x y : Int} {f n : Nat} {s z : State} {v : View} {l : Log}
    (h : Trip X Y f n s z) (hp : s.pos = (X+x,Y+y)) (hx : 2 ≤ x)
    (hm : Matches X Y v s.board) (hl : Logged X l z) (hc : clash v l y = true) :
    False := by
  have hn : n = 0 := by
    by_cases he : n = 0
    · exact he
    have ha := h.first 0 (by omega)
    rw [run_zero,hp] at ha
    omega
  have hs := h.last
  rw [hn,run_zero] at hs
  subst z
  have hf := h.offset
  rw [hp] at hf
  unfold clash at hc
  split at hc
  · omega
  rw [List.any_eq_true] at hc
  obtain ⟨a,ha,hc⟩ := hc
  have hv := hm _ _ _ (beq_iff_eq.mp hc)
  have hw := hl a ha
  rw [hp] at hw
  dsimp only at hw
  rw [← Int.add_assoc Y,hw] at hv
  cases h : a.2.2 <;> rw [h] at hv <;> contradiction

private theorem kept {X Y : Int} {v : View} {s : State} {k : Nat}
    (hm : Matches X Y v s.board) (hh : ∀ i, i < k → (run s i).pos.1 ≤ X-1) :
    Matches X Y (forget v) (run s k).board := by
  intro x y c hc
  unfold forget at hc
  split at hc
  · rename_i hx
    induction k with
    | zero => exact hm _ _ _ hc
    | succ k ih =>
      have hn : (X+x,Y+y) ≠ (run s k).pos := by
        have := hh k (by omega)
        intro he
        rw [← he] at this
        omega
      change flip (run s k).board (run s k).pos _ = _
      rw [flip_other _ hn]
      exact ih (fun i hi => hh i (by omega))
  · contradiction

private theorem reentry {X Y x y : Int} {e : Bool} {f n : Nat}
    {s z : State} {v : View}
    (h : Trip X Y f n s z) (hp : s.pos = (X+x,Y+y)) (hd : s.dir = face e)
    (hm : Matches X Y v s.board) (hx : x < 0) (hr : x+f ≤ 12) :
    ∃ k j, j ∈ spots ∧ (run s k).pos = (X+0,Y+j) ∧ (run s k).dir = face true ∧
      Trip X Y (f-cost x y j) (n-k) (run s k) z ∧
      Matches X Y (forget v) (run s k).board ∧
      cost x y j+2 ≤ f ∧ cost x y j+j.natAbs ≤ f+2 := by
  have he : X-1 < (run s n).pos.1 := by rw [h.last,h.finish]; omega
  obtain ⟨k,hkn,hk,hpre⟩ := first_hit he
  have hdir : (run s k).pos.1 = X ∧ (run s k).dir = .east := by
    cases k with
    | zero => rw [run_zero,hp] at hk; omega
    | succ k =>
      have hi := hpre k (by omega)
      have hn : (run s (k+1)).pos = move (run s k).pos (run s (k+1)).dir := rfl
      rw [hn] at hk ⊢
      cases hd : (run s (k+1)).dir <;> rw [hd] at hk <;> simp [move] at hk ⊢ <;> omega
  let j := (run s k).pos.2 - Y
  have hpos : (run s k).pos = (X+0,Y+j) := by
    apply Prod.ext
    · have := hdir.1; dsimp only; omega
    · dsimp only [j]; omega
  have ha : j%2 = 0 := by
    have hit := (axisParity_run s k).trans h.aligned
    simp only [axisParity,weight,hpos,hdir.2,Direction.horizontal,↓reduceIte] at hit
    omega
  have hc : 2*cost x y j ≤ k := by
    have hm' := hor_length s hd k
    have hv := vertical_length s k
    rw [hpos,hp] at hm' hv
    have hx1 : horizontal s ≤ 1 := by unfold horizontal; split <;> omega
    have hx2 : horizontal (run s k) = 1 := by unfold horizontal; rw [hdir.2]; rfl
    unfold cost
    omega
  have hs := h.skip hkn hc
  have hb := hs.bounds hpos (e := true) hdir.2
  have hw := h.within
  have hl : cost x y j + 2 ≤ f ∧ cost x y j + j.natAbs ≤ f+2 := by omega
  have hj : j ∈ spots := by
    have hj' : j.natAbs ≤ 14 := by unfold cost at hl; omega
    simp [spots]
    omega
  exact ⟨k,j,hj,hpos,hdir.2,hs,kept hm hpre,hl⟩

private theorem probe_sound {X Y : Int} {depth f n : Nat} {s z : State}
    {v : View} {l : Log} {x y : Int} {e : Bool}
    (h : Trip X Y f n s z) (hp : s.pos = (X+x,Y+y)) (hd : s.dir = face e)
    (hm : Matches X Y v s.board) (hl : Logged X l z)
    (hc : probe depth f v l x y e = true) : False := by
  induction depth generalizing f n s v x y e with
  | zero => contradiction
  | succ depth ih =>
    rw [probe] at hc
    split at hc
    · exact no_clash h hp (by assumption) hm hl hc
    rename_i ht
    obtain ⟨bx,by'⟩ := h.bounds hp hd
    rw [ite_eq_right (show ¬ (x + f < 2 ∨ f+2 < y.natAbs) by omega)] at hc
    split at hc
    · rename_i hx
      split at hc
      · rename_i hr
        obtain ⟨k,j,hj,hpos,hdir,hs,hkeep,ht1,ht2⟩ := reentry h hp hd hm hx hr
        have hchild := List.all_eq_true.mp hc j hj
        dsimp only at hchild
        rw [ite_eq_right (show ¬ (f < cost x y j+2 ∨ f+2 < cost x y j+j.natAbs)
          by omega)] at hchild
        exact ih hs hpos hdir hkeep hchild
      · contradiction
    let c := s.board (X+x,Y+y)
    let j := y + dy e c
    let w := put v x y (!c)
    let b := flip s.board (X+x,Y+y)
    let d := b (X+x,Y+j)
    let r := east e c d
    have hwm : Matches X Y w b := matches_flip hm rfl
    have h1 := use_read (b := c) (hm x y) hc
    have h2 : probe depth (f-1) (put w x j (!d)) l (x+dx r) j r = true :=
      use_read (b := d) (hwm x j) h1
    obtain ⟨hpos,hpos',hdir',hboard'⟩ := two_steps (c := c) (d := d) hp hd rfl rfl
    have hn := h.two hp (congrArg Prod.fst hpos) (by omega)
    have hm' : Matches X Y (put w x j (!d)) (run s 2).board := by
      rw [hboard']
      exact matches_flip hwm rfl
    exact ih (h.skip (t := 1) hn (by omega)) hpos' hdir' hm' h2

private def Early (X : Int) (cap f : Nat) (s : State) (seen : Bool) : Prop :=
  seen = true ∨ ∃ k, k+cap ≤ 2*f ∧ (run s k).pos.1 = X+1

private theorem early_next {X x y : Int} {cap f : Nat} {s : State} {seen : Bool}
    {Y : Int} (h : Early X cap (f+1) s seen) (hp : s.pos = (X+x,Y+y))
    (hpos : (run s 1).pos.1 = X+x) :
    Early X cap f (run s 2) (seen || x == 1) := by
  by_cases hx : x = 1
  · exact Or.inl (by simp [hx])
  rcases h with he | ⟨k,hk,hxk⟩
  · exact Or.inl (by simp [he])
  have ht : 2 ≤ k := by
    cases k with
    | zero => rw [run_zero,hp] at hxk; omega
    | succ k =>
      cases k with
      | zero => change (run s 1).pos.1 = X+1 at hxk; omega
      | succ k => omega
  right
  refine ⟨k-2,by omega,?_⟩
  rw [← run_add,show 2+(k-2)=k by omega,hxk]

private theorem check_sound {X Y : Int} {cap f n : Nat} {s z : State}
    {v : View} {l : Log} {x y : Int} {e seen : Bool}
    (h : Trip X Y f n s z) (hp : s.pos = (X+x,Y+y)) (hd : s.dir = face e)
    (hm : Matches X Y v s.board) (hl : Logged X l z)
    (hw : Waiting X Y v s.board z) (ha : Early X cap f s seen)
    (hc : check cap f [] v l x y e seen = true) : False := by
  induction f generalizing n s v l x y e seen with
  | zero =>
    have hb := h.bounds hp hd
    have hx : 2 ≤ x := by omega
    rw [check,ite_eq_left hx] at hc
    exact no_clash h hp hx hm hl hc
  | succ f ih =>
    rw [check] at hc
    split at hc
    · exact no_clash h hp (by assumption) hm hl hc
    rename_i ht
    split at hc
    · rename_i hcut
      obtain ⟨bx,by'⟩ := h.bounds hp hd
      rcases hcut with hu | hv | ⟨hx,hy,hz⟩
      · omega
      · omega
      rcases ha with hs | ⟨k,hk,hxk⟩
      · rw [hs] at hx; contradiction
      · have hv := hor_length s hd k
        rw [hxk,hp] at hv
        omega
    split at hc
    · rename_i he
      exact probe_sound h hp hd hm hl he.2.2
    let c := s.board (X+x,Y+y)
    let j := y + dy e c
    let w := put v x y (!c)
    let b := flip s.board (X+x,Y+y)
    let d := b (X+x,Y+j)
    let r := east e c d
    let m := remember v l x y c
    have hwm : Matches X Y w b := matches_flip hm rfl
    have h1 := use_read (b := c) (hm x y) hc
    have h2 : check cap f [] (put w x j (!d)) (remember w m x j d)
        (x+dx r) j r (seen || x == 1) = true :=
      use_read (b := d) (hwm x j) h1
    obtain ⟨hpos,hpos',hdir',hboard'⟩ := two_steps (c := c) (d := d) hp hd rfl rfl
    have hn := h.two hp (congrArg Prod.fst hpos) (by omega)
    have hm' : Matches X Y (put w x j (!d)) (run s 2).board := by
      rw [hboard']
      exact matches_flip hwm rfl
    obtain ⟨hl1,hw1⟩ := record (x := x) (y := y) (c := c) hl hw rfl
    obtain ⟨hl2,hw2⟩ := record (x := x) (y := j) (c := d) hl1 hw1 rfl
    have ha' := early_next ha hp (congrArg Prod.fst hpos)
    have hs : Trip X Y f (n-2) (run s 2) z := h.skip (t := 1) hn (by omega)
    exact ih hs hpos' hdir' hm' hl2 (by rw [hboard']; exact hw2) ha' h2

/-- The local data needed at one fresh east record. The board equation
does not assume global translation, or even agreement any further west. -/
structure Window (s : State) (P : Nat) : Prop where
  clean : FreshEast s
  short : ∃ m, 2*m ≤ P ∧ (run s m).pos.1 = s.pos.1+1
  first : ∀ j, j < P → (run s j).pos.1 < s.pos.1+2
  finish : (run s P).pos.1 = s.pos.1+2
  side : ((run s P).pos.2-s.pos.2).natAbs ≤ 2
  agree : ∀ i j, -4 ≤ i → i < 0 →
    s.board (s.pos.1+i,s.pos.2+j) =
    (run s P).board (s.pos.1+(2+i),(run s P).pos.2+j)

/-- A successful symbolic search excludes every concrete window of the
specified duration or less, on any board. -/
theorem sound {cap : Nat} (hc : check cap cap [] fresh [] 0 0 true false = true)
    {s : State} {P : Nat} (h : Window s P) : 2*cap < P := by
  apply Classical.byContradiction
  intro hn
  have ht : Trip s.pos.1 s.pos.2 cap P s (run s P) := by
    refine ⟨by omega,h.first,rfl,h.finish,h.side,?_⟩
    simp [axisParity,weight,h.clean.1,Direction.horizontal]
  have hw : Waiting s.pos.1 s.pos.2 fresh s.board (run s P) :=
    fun i j hi hj _ => h.agree i j hi hj
  have ha : Early s.pos.1 cap cap s false := by
    obtain ⟨m,hm,hx⟩ := h.short
    exact Or.inr ⟨m,by omega,hx⟩
  exact check_sound (e := true) (x := 0) (y := 0) (l := []) ht (by simp) h.clean.1 (origin_fresh h.clean)
    (by intro a h; contradiction) hw ha hc

end LangtonsAnt.FrontClock.Double
