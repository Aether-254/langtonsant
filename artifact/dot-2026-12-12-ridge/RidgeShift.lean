import RidgeFlat

/-!
# Index arithmetic for a step across a rim

At a horizontal-arrival site the vertical neighbour occurs one tick
later; at a vertical-arrival site it occurs one tick earlier. Neighbours
have the opposite drift. This lets us sweep the rim in one spatial
direction without assuming either visit parity.
-/
namespace LangtonsAnt.Ridge.Tape

variable (L : Tape)

def drift (p : Point) : Int := hop false (L.axis p)

theorem drift_true {p : Point} (hh : L.axis p=true) : L.drift p=1 := by
  simp [drift,hh,hop]

theorem drift_false {p : Point} (hh : L.axis p=false) : L.drift p= -1 := by
  simp [drift,hh,hop]

theorem horizontal (p : Point) : hop true (L.axis p) = -L.drift p := by
  unfold drift
  cases L.axis p <;> rfl

theorem axis_right (x y : Int) : L.axis (x+1,y) = !L.axis (x,y) :=
  L.parity (x,y) true false

theorem axis_up (x y : Int) : L.axis (x,y+1) = !L.axis (x,y) :=
  L.parity (x,y) false false

theorem drift_right (x y : Int) : L.drift (x+1,y) = -L.drift (x,y) := by
  unfold drift
  rw [L.axis_right]
  cases L.axis (x,y) <;> rfl

theorem drift_down (x y : Int) : L.drift (x,y) = -L.drift (x,y+1) := by
  unfold drift
  rw [L.axis_up]
  cases L.axis (x,y) <;> rfl

theorem east {i x y : Int} (hp : L.At (x,y) i) (hw : (L.read i).west=false) :
    L.At (x+1,y) (i-L.drift (x,y)) ∧ (L.read (i-L.drift (x,y))).west=true := by
  have h := L.cross (h := true) (a := false) ⟨hp,hw⟩
  rw [L.horizontal,show i+ -L.drift (x,y)=i-L.drift (x,y) by omega] at h
  exact h

theorem west {i x y : Int} (hp : L.At (x+1,y) i) (hw : (L.read i).west=true) :
    L.At (x,y) (i-L.drift (x+1,y)) ∧ (L.read (i-L.drift (x+1,y))).west=false := by
  have h := L.cross (h := true) (a := true) ⟨hp,hw⟩
  rw [L.horizontal,show i+ -L.drift (x+1,y)=i-L.drift (x+1,y) by omega,
    show adj (x+1,y) true true=(x,y) by apply Prod.ext <;> simp [adj] <;> omega] at h
  exact h

theorem up {i x y : Int} (hp : L.At (x,y) i) (hs : (L.read i).south=false) :
    L.At (x,y+1) (i+L.drift (x,y)) ∧ (L.read (i+L.drift (x,y))).south=true :=
  L.cross (h := false) (a := false) ⟨hp,hs⟩

theorem down {i x y : Int} (hp : L.At (x,y+1) i) (hs : (L.read i).south=true) :
    L.At (x,y) (i+L.drift (x,y+1)) ∧ (L.read (i+L.drift (x,y+1))).south=false := by
  have h := L.cross (h := false) (a := true) ⟨hp,hs⟩
  rw [show adj (x,y+1) false true=(x,y) by apply Prod.ext <;> simp [adj] <;> omega] at h
  exact h

def Between (i j t : Int) : Prop := i ≤ t ∧ t ≤ j ∨ j ≤ t ∧ t ≤ i

structure Hook (p : Point) (i j : Int) : Prop where
  ordered : if L.axis p then L.Link p i j else L.Link p j i
  first : (L.read i).south=true
  last : (L.read j).west=true
  cap : ∀ t, Between i j t → (L.read t).pos.1 ≤ p.1

theorem endpoints {p : Point} {i j : Int} (hk : L.Hook p i j) :
    L.At p i ∧ L.At p j := by
  have ht := hk.ordered
  split at ht
  · exact ⟨ht.2.1,ht.2.2.1⟩
  · exact ⟨ht.2.2.1,ht.2.1⟩

theorem below_left {x y i j : Int} (hk : L.Hook (x,y+1) i j) :
    (L.read (i+L.drift (x,y+1))).west=true := by
  obtain ⟨hi,hj⟩ := L.endpoints hk
  obtain ⟨ha,_⟩ := L.down hi hk.first
  have hn : i+L.drift (x,y+1) ≠ j := by
    intro he
    rw [he] at ha
    have ht := congrArg Prod.snd (ha.symm.trans hj)
    simp at ht <;> omega
  have hs : Between i j (i+2*L.drift (x,y+1)) := by
    have hh := hk.ordered
    unfold Between
    split at hh
    · rename_i he
      have := L.drift_true he
      have := hh.1
      omega
    · rename_i he
      have hf : L.axis (x,y+1)=false := by simpa using he
      have := L.drift_false hf
      have := hh.1
      omega
  have ht := hk.cap _ hs
  cases hw : (L.read (i+L.drift (x,y+1))).west
  · have hh := (L.east ha hw).1
    rw [L.drift_down x y,show i+L.drift (x,y+1)- -L.drift (x,y+1) =
      i+2*L.drift (x,y+1) by omega] at hh
    unfold At at hh
    rw [hh] at ht
    simp at ht <;> omega
  · rfl

end LangtonsAnt.Ridge.Tape

/-!
# Carry the hook past the next lower edge

One southwest hook consumes one of the two south ports. The other
must turn east on the bottom row. If its arrival side is correct,
take just that turn. Otherwise the two visits of the hook itself
connect the required sides.
-/
namespace LangtonsAnt.Ridge.Tape

variable (L : Tape)

theorem hook_flat {p : Point} {i j : Int} (hk : L.Hook p i j) (hr : L.Restored p)
    (hw : L.Pair (L.Hit p true true)) (hs : L.Pair (L.Hit p false true)) :
    L.Flat p (L.axis p) := by
  have hp (h : Bool) : L.Pair (L.Hit p h true) := by cases h;exact hs;exact hw
  have ht := hk.ordered
  cases he : L.axis p
  · simp [he] at ht
    exact L.flat hr hp ht hk.last hk.first
  · simp [he] at ht
    exact L.flat hr hp ht hk.first hk.last

structure Carry (x y i j : Int) : Prop where
  left : L.At (x,y+1) i
  right : L.At (x,y+1) j
  head : (L.read i).west=false
  tail : (L.read j).south=true
  turn : (L.read (j+L.drift (x,y+1))).west=false
  order : if L.axis (x,y+1) then i ≤ j else j ≤ i
  cap : ∀ t, Between i j t → (L.read t).pos.1 ≤ x

theorem carry {x y i j : Int} (hk : L.Hook (x,y+1) i j) (hr : L.Restored (x,y+1))
    (hf : L.Flat (x,y+1) (L.axis (x,y+1))) (hb : L.Once (L.Hit (x,y) true true)) :
    ∃ a b, L.Carry x y a b := by
  obtain ⟨hi,hj⟩ := L.endpoints hk
  have hturn {t : Int} (ht : L.At (x,y+1) t) (hs : (L.read t).south=true)
      (hn : (L.read i).west≠(L.read t).west) :
      (L.read (t+L.drift (x,y+1))).west=false := by
    cases he : (L.read (t+L.drift (x,y+1))).west with
    | false => rfl
    | true =>
      have hm := hb.2 _ _ ⟨(L.down hi hk.first).1,L.below_left hk⟩ ⟨(L.down ht hs).1,he⟩
      exact False.elim (hn (congrArg Bead.west (L.period (L.unshift hm))))
  cases hw : (L.read i).west with
  | true =>
    obtain ⟨t,ht,he,hs⟩ := hf.mixed
    refine ⟨t,t,ht,ht,he,hs,hturn ht hs (by rw [hw,he];decide),by simp,?_⟩
    intro u hu
    have heq : u=t := by unfold Between at hu;omega
    unfold At at ht
    rw [heq,ht];exact Int.le_refl _
  | false =>
    have hh : (L.read i).tag ≠ (L.read j).tag := by
      have ht := hk.ordered
      split at ht
      · exact hr ht
      · exact Ne.symm (hr ht)
    have hs : (L.read j).south=true := by simpa [Bead.tag,hw,hk.first,hk.last] using hh
    refine ⟨i,j,hi,hj,hw,hs,hturn hj hs (by rw [hw,hk.last];decide),?_,hk.cap⟩
    have ht := hk.ordered
    cases he : L.axis (x,y+1) <;> simp [he] at ht ⊢ <;> exact Int.le_of_lt ht.1

structure Trip (x y j : Int) : Prop where
  lower : L.At (x,y) (j+L.drift (x,y+1))
  next : L.At (x+1,y) (j+2*L.drift (x,y+1))
  upper : L.At (x+1,y+1) (j+3*L.drift (x,y+1))
  south : (L.read (j+3*L.drift (x,y+1))).south=true

theorem trip {x y i j : Int} (hc : L.Carry x y i j)
    (hs : ∀ t, L.At (x+1,y) t → (L.read t).south=false) : L.Trip x y j := by
  have hb := (L.down hc.right hc.tail).1
  have hm := (L.east hb hc.turn).1
  rw [L.drift_down x y,show j+L.drift (x,y+1)- -L.drift (x,y+1) =
    j+2*L.drift (x,y+1) by omega] at hm
  have hu := L.up hm (hs _ hm)
  rw [L.drift_right,L.drift_down x y,show j+2*L.drift (x,y+1)+ - -L.drift (x,y+1) =
    j+3*L.drift (x,y+1) by omega] at hu
  exact ⟨hb,hm,hu.1,hu.2⟩

end LangtonsAnt.Ridge.Tape

/-!
# The hook moves along a straight wall
-/
namespace LangtonsAnt.Ridge.Tape

variable (L : Tape)

def Inside (i j t : Int) := i<t ∧ t<j ∨ j<t ∧ t<i

theorem hook_of {p : Point} {i j : Int} (hi : L.At p i) (hj : L.At p j)
    (ho : (L.axis p=true ∧ i<j) ∨ (L.axis p=false ∧ j<i))
    (hs : (L.read i).south=true) (hw : (L.read j).west=true)
    (hm : ∀ t, Inside i j t → ¬ L.At p t ∧ (L.read t).pos.1 ≤ p.1) : L.Hook p i j := by
  refine ⟨?_,hs,hw,?_⟩
  · rcases ho with ⟨hf,ht⟩|⟨hf,ht⟩
    · rw [ite_eq_left hf]
      exact ⟨ht,hi,hj,fun t ha hb => (hm t (Or.inl ⟨ha,hb⟩)).1⟩
    · rw [ite_eq_right (by rw [hf];decide : ¬ L.axis p=true)]
      exact ⟨ht,hj,hi,fun t ha hb => (hm t (Or.inr ⟨ha,hb⟩)).1⟩
  · intro t ht
    by_cases ha : t=i
    · unfold At at hi;rw [ha,hi];exact Int.le_refl _
    by_cases hb : t=j
    · unfold At at hj;rw [hb,hj];exact Int.le_refl _
    exact (hm t (by unfold Inside;unfold Between at ht;omega)).2

theorem advance {x y i j : Int} (hc : L.Carry x y i j) (ht : L.Trip x y j) :
    L.Hook (x+1,y+1) (j+3*L.drift (x,y+1)) (i-L.drift (x,y+1)) := by
  let d := L.drift (x,y+1)
  have hor : (d=1 ∧ i≤j) ∨ (d= -1 ∧ j≤i) := by
    have ho := hc.order
    cases he : L.axis (x,y+1)
    · exact Or.inr ⟨L.drift_false he,by simpa [he] using ho⟩
    · exact Or.inl ⟨L.drift_true he,by simpa [he] using ho⟩
  obtain ⟨he,hw⟩ := L.east hc.left hc.head
  refine L.hook_of ht.upper he ?_ ht.south hw ?_
  · rw [L.axis_right]
    cases hf : L.axis (x,y+1)
    · exact Or.inl ⟨rfl,by have hh : d= -1 := L.drift_false hf;change j+3*d<i-d;omega⟩
    · exact Or.inr ⟨rfl,by have hh : d=1 := L.drift_true hf;change i-d<j+3*d;omega⟩
  · intro t hh
    have hm : t=j+d ∨ t=j+2*d ∨ Between i j t := by
      change Inside (j+3*d) (i-d) t at hh
      unfold Inside at hh
      unfold Between
      omega
    rcases hm with hm|hm|hm
    · have hl : (L.read t).pos=(x,y) := by rw [hm];exact ht.lower
      unfold At;rw [hl];simp <;> omega
    · have hl : (L.read t).pos=(x+1,y) := by rw [hm];exact ht.next
      unfold At;rw [hl];simp <;> omega
    · have hl := hc.cap t hm
      refine ⟨fun hp => ?_,by change _ ≤ x+1;omega⟩
      unfold At at hp
      rw [hp] at hl
      simp at hl <;> omega

theorem terminal {x y i j : Int} (hf : L.Flat (x,y+1) (L.axis (x,y+1)))
    (hc : L.Carry x y i j) (ht : L.Trip x y j)
    (he : ∀ t, L.At (x+1,y+1) t → (L.read t).west=true) : False := by
  let d := L.drift (x,y+1)
  obtain ⟨hp,hw⟩ := L.west ht.upper (he _ ht.upper)
  rw [L.drift_right x (y+1),show j+3*L.drift (x,y+1) - -L.drift (x,y+1)=j+4*d by
    unfold d;omega] at hp hw
  have hu (t : Int) (h : Inside j (j+4*d) t) : ¬ L.At (x,y+1) t := by
    have hd : d=1 ∨ d= -1 := by
      cases hs : L.axis (x,y+1)
      · exact Or.inr (L.drift_false hs)
      · exact Or.inl (L.drift_true hs)
    have hm : t=j+d ∨ t=j+2*d ∨ t=j+3*d := by unfold Inside at h;omega
    intro ha
    unfold At at ha
    rcases hm with hm|hm|hm
    · have hq : (L.read t).pos=(x,y) := by rw [hm];exact ht.lower
      rw [hq] at ha;simp at ha <;> omega
    · have hq : (L.read t).pos=(x+1,y) := by rw [hm];exact ht.next
      rw [hq] at ha;simp at ha <;> omega
    · have hq : (L.read t).pos=(x+1,y+1) := by rw [hm];exact ht.upper
      rw [hq] at ha;simp at ha <;> omega
  cases hs : L.axis (x,y+1)
  · have hd : d= -1 := L.drift_false hs
    have hl : L.Link (x,y+1) (j+4*d) j :=
      ⟨by omega,hp,hc.right,fun t ha hb => hu t (Or.inr ⟨ha,hb⟩)⟩
    have hm := hf.follows hl
    simp [hs,Bead.port,hw,hc.tail] at hm
  · have hd : d=1 := L.drift_true hs
    have hl : L.Link (x,y+1) j (j+4*d) :=
      ⟨by omega,hc.right,hp,fun t ha hb => hu t (Or.inl ⟨ha,hb⟩)⟩
    have hm := hf.follows hl
    simp [hs,Bead.port,hw,hc.tail] at hm

end LangtonsAnt.Ridge.Tape
