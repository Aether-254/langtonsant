import SnowLoop

/-!
# The two seams of a loop erasure

At a repeat whose two departures have the same direction, the
two turn signs stay unchanged. If the departures are opposite,
both signs are reversed. These are the only two cases because
the checkerboard phase fixes the outgoing axis.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Path
variable {s : Path} {i n k m : Nat}

structure Knot (s : Path) (i n : Nat) : Prop where
  clear : s.Simple (i+(n+2))
  again : s.p (i+(n+2))=s.p i

theorem knot_or_simple (s : Path) (N : Nat) :
    s.Simple N ∨ ∃ i n m, N=i+(n+2)+1+m ∧ s.Knot i n := by
  induction N with
  | zero => exact .inl (fun _ _ _ hj => (Nat.not_lt_zero _ hj).elim)
  | succ N ih =>
    rcases ih with hs|⟨i,n,m,he,h⟩
    · by_cases hn : ∃ i, i<N ∧ s.p N=s.p i
      · obtain ⟨i,hi,he⟩ := hn
        have hg : i+1<N := by
          by_cases hh : N=i+1
          · rw [hh,s.walk] at he
            have hx := congrArg Prod.fst he
            have hy := congrArg Prod.snd he
            cases hd : s.d i <;> simp [hd,move] at hx hy <;> omega
          omega
        obtain ⟨n,hn⟩ : ∃ n, N=i+(n+2) := ⟨N-(i+2),by omega⟩
        subst N
        exact .inr ⟨i,n,0,rfl,hs,he⟩
      · refine .inl ?_
        intro i j hi hj he
        by_cases ht : j=N
        · subst j;exact hn ⟨i,hi,he.symm⟩
        exact hs i j hi (by omega) he
    · exact .inr ⟨i,n,m+1,by omega,h⟩

theorem checker (s : Path) (t : Nat) :
    phase (s.p t) (s.d t)=phase (s.p 0) (s.d 0) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [s.walk,phase_step _ _ _ (s.alternate t),ih]

theorem Knot.equiaxial (h : s.Knot i n) :
    axis (s.d i)=axis (s.d (i+(n+2))) := by
  have h₀ := s.checker i
  have h₁ := s.checker (i+(n+2))
  rw [h.again] at h₁
  have := axis_range (s.d i)
  have := axis_range (s.d (i+(n+2)))
  unfold phase at *
  omega

def swap (d e : Direction) (b : Bool) := if d=e then b else !b

theorem swap_ok (d e g : Direction) (b : Bool)
    (he : e=turn b d) (ha : axis e=axis g) :
    g=turn (swap e g b) d := by
  subst e
  cases b <;> cases d <;> cases g <;> simp [axis,turn,swap,Direction.right,Direction.left] at ha ⊢

theorem swap_symm (d e : Direction) (b : Bool) : swap d e b=swap e d b := by
  cases d <;> cases e <;> rfl

def freshBit (s : Path) (b₀ : Bool) : Path where
  p := s.p
  d := s.d
  b := fun i => if i=0 then b₀ else s.b i
  walk := s.walk
  bend := by intro i;rw [ite_eq_right (by omega : i+1≠0),s.bend]

def Knot.fix (_h : s.Knot i n) (b : Bool) := swap (s.d i) (s.d (i+(n+2))) b

def Knot.ring (h : s.Knot i n) := (s.suffix i).freshBit (h.fix (s.b (i+(n+2))))

theorem Knot.closure (h : s.Knot i n) : h.ring.Loop n := by
  constructor
  · intro k l hk hl
    exact h.clear (i+k) (i+l) (by omega) (by omega)
  · exact h.again
  · change s.d i=turn (swap (s.d i) (s.d (i+(n+2))) (s.b (i+(n+2)))) (s.d (i+(n+1)))
    rw [swap_symm]
    apply swap_ok _ _ _ _ _ h.equiaxial.symm
    rw [show i+(n+2)=i+(n+1)+1 by omega]
    exact s.bend _

def Knot.remain (h : s.Knot i n) : Path where
  p := fun k => if k<i then s.p k else s.p (k+(n+2))
  d := fun k => if k<i then s.d k else s.d (k+(n+2))
  b := fun k => if k<i then s.b k else if k=i then h.fix (s.b i) else s.b (k+(n+2))
  walk := by
    intro k
    by_cases ha : k+1<i
    · rw [ite_eq_left ha,ite_eq_left (by omega : k<i),ite_eq_left (by omega : k<i),s.walk]
    rw [ite_eq_right ha]
    by_cases hb : k+1=i
    · rw [hb,h.again,ite_eq_left (by omega : k<i),ite_eq_left (by omega : k<i),←hb,s.walk]
    rw [ite_eq_right (by omega : ¬k<i),ite_eq_right (by omega : ¬k<i),
      show k+1+(n+2)=k+(n+2)+1 by omega,s.walk]
  bend := by
    intro k
    by_cases ha : k+1<i
    · rw [ite_eq_left ha,ite_eq_left ha,ite_eq_left (by omega : k<i),s.bend]
    rw [ite_eq_right ha,ite_eq_right ha]
    by_cases hb : k+1=i
    · rw [ite_eq_left hb,ite_eq_left (by omega : k<i),hb]
      apply swap_ok _ _ _ _ _ h.equiaxial
      rw [←hb]
      exact s.bend _
    rw [ite_eq_right hb,ite_eq_right (by omega : ¬k<i),
      show k+1+(n+2)=k+(n+2)+1 by omega,s.bend]

#print axioms knot_or_simple
#print axioms Knot.equiaxial
#print axioms Knot.closure
#print axioms Knot.remain
end LangtonsAnt.Oblique.Clock.Snow.Winding.Path

/-!
# The signed seam correction, exactly

Both portions are half-open. The removed portion starts at i
and ends just before the first return j. The retained portion
supplies the query at j, which is moved to i.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Path
namespace Knot
variable {s : Path} {i n : Nat} (h : s.Knot i n)

theorem start {k : Nat} (hk : k<i) : h.remain.p k=s.p k ∧ h.remain.b k=s.b k := by
  simp [remain,hk]

theorem join_pos : h.remain.p i=s.p (i+(n+2)) := by simp [remain]

theorem join_bit : h.remain.b i=h.fix (s.b i) := by simp [remain]

theorem after {k : Nat} (hk : i<k) :
    h.remain.p k=s.p (k+(n+2)) ∧ h.remain.b k=s.b (k+(n+2)) := by
  simp [remain,Nat.not_lt.mpr (Nat.le_of_lt hk),Nat.ne_of_gt hk]

theorem covered (m k : Nat) (hk : k<i+1+m) :
    ∃ l, l<i+(n+2)+1+m ∧ h.remain.p k=s.p l := by
  by_cases he : k<i
  · exact ⟨k,by omega,(h.start he).1⟩
  refine ⟨k+(n+2),by omega,?_⟩
  simp [remain,he]

private theorem start_sum : h.remain.turns i=s.turns i :=
  total_same (fun _ hk => congrArg weight (h.start hk).2)

private theorem after_sum (m : Nat) :
    total m (fun k => weight (h.remain.b (i+1+k)))=
    total m (fun k => weight (s.b (i+(n+2)+1+k))) := by
  apply total_same
  intro k _
  rw [(h.after (by omega : i<i+1+k)).2,show i+1+k+(n+2)=i+(n+2)+1+k by omega]

theorem remove :
    s.turns (i+(n+2))+weight (h.fix (s.b (i+(n+2))))=
    s.turns i+weight (s.b i)+h.ring.turns (n+2) := by
  have ha : total (n+1) (fun k => weight (h.ring.b (k+1)))=
      total (n+1) (fun k => weight (s.b (i+(k+1)))) := by
    apply total_same
    intro k _
    simp [ring,freshBit,suffix]
  have hz : h.ring.b 0=h.fix (s.b (i+(n+2))) := rfl
  unfold turns
  rw [total_pair i (n+2),total_head,total_head (n+1) (fun k => weight (h.ring.b k)),ha,hz,Nat.add_zero]
  omega

def adjustment := weight (s.b i)+weight (s.b (i+(n+2)))-
  weight (h.fix (s.b i))-weight (h.fix (s.b (i+(n+2))))

theorem seams (m : Nat) :
    s.turns (i+(n+2)+1+m)=h.remain.turns (i+1+m)+h.ring.turns (n+2)+h.adjustment := by
  have add (c : Path) (j : Nat) :
      c.turns (j+1+m)=c.turns j+weight (c.b j)+total m (fun k => weight (c.b (j+1+k))) :=
    total_pair (j+1) m _
  rw [add,add h.remain,h.start_sum,h.after_sum,h.join_bit]
  unfold adjustment
  have := h.remove
  omega

theorem seam_cases : h.adjustment=0 ∨ h.adjustment=4 ∨ h.adjustment= -4 := by
  unfold adjustment fix swap
  cases s.b i <;> cases s.b (i+(n+2)) <;> split <;> decide

theorem seam_cost (m : Nat) :
    let d := s.turns (i+(n+2)+1+m)-h.remain.turns (i+1+m)
    d=0 ∨ d=4 ∨ d= -4 ∨ d=8 ∨ d= -8 := by
  have := h.seams m
  have := h.seam_cases
  have := h.closure.four
  dsimp only
  omega

#print axioms covered
#print axioms remove
#print axioms seams
#print axioms seam_cases
#print axioms seam_cost
end Knot
end LangtonsAnt.Oblique.Clock.Snow.Winding.Path
