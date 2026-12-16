import SnowCompassFinal

/-!
# A simple clockwise or anticlockwise loop has net turn +4 or −4

No plane separation theorem is required. Cut immediately after
a highest horizontal edge. The forward chords lie in the lower
half-plane, where no crossing is possible. The backward chords
lie in the upper half-plane, where crossings telescope by sign.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding

def west (p : Point) : Int := if p.1<0 then 1 else 0

theorem north_cross (p : Point) (d : Direction) (h : 0≤p.2)
    (ha : p≠(0,0)) (hb : move p d≠(0,0)) :
    cross p d=west p-west (move p d) := by
  obtain ⟨x,y⟩ := p
  cases d <;> simp [move,cross,west] at h ha hb ⊢
  all_goals (repeat' split) <;> omega

theorem south_cross (p : Point) (d : Direction) (h : p.2≤0) :
    cross p d=0 := by
  cases d <;> simp [cross,Int.not_lt.mpr h]

theorem total_pair (a b : Nat) (f : Nat → Int) :
    total (a+b) f=total a f+total b (fun i => f (a+i)) := by
  induction b with
  | zero => simp [total]
  | succ b ih =>
    rw [←Nat.add_assoc]
    change total (a+b) f+f (a+b)=total a f+(total b (fun i => f (a+i))+f (a+b))
    rw [ih,Int.add_assoc]

theorem total_same {f g : Nat → Int} {n : Nat} (h : ∀ i, i<n → f i=g i) :
    total n f=total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,ih (fun i hi => h i (by omega)),h n (by omega)]

namespace Path
variable (s : Path) {n : Nat}

structure Loop (n : Nat) : Prop where
  simple : s.Simple (n+2)
  closes : s.p (n+2)=s.p 0
  turns : s.d 0=turn (s.b 0) (s.d (n+1))

private theorem top_first (hi : ∀ i, i<n+2 → (s.p i).2≤(s.p 0).2) :
    total n (fun j => s.A 0 (j+1))=0 := by
  have aux (m : Nat) (hm : m≤n) : total m (fun j => s.A 0 (j+1))=0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hh := south_cross (s.chord 0 (m+1)) (s.d (m+1)) (by
        have := hi (m+1) (by omega)
        simp only [chord,gap]
        omega)
      rw [total,ih (by omega)]
      exact (Int.zero_add _).trans hh
  exact aux n (Nat.le_refl _)

private theorem top_last (h : s.Simple (n+2))
    (hi : ∀ i, i<n+2 → (s.p i).2≤(s.p (n+1)).2) :
    total n (fun j => s.B j (n+1))=west (s.chord 0 (n+1))-west (unit (s.d n)) := by
  have aux (m : Nat) (hm : m≤n) :
      total m (fun j => s.B j (n+1))=west (s.chord 0 (n+1))-west (s.chord m (n+1)) := by
    induction m with
    | zero => rw [total,Int.sub_self]
    | succ m ih =>
      have hh := north_cross (s.chord m (n+1)) (neg (s.d m)) (by
        have := hi m (by omega)
        simp only [chord,gap];omega)
        (s.nz h (by omega) (by omega)) (by rw [←s.left];exact s.nz h (by omega) (by omega))
      rw [←s.left] at hh
      rw [total,ih (by omega)]
      unfold B
      omega
  rw [aux n (Nat.le_refl _),s.adj]

theorem summit (h : s.Loop n)
    (hi : ∀ i, i<n+2 → (s.p i).2≤(s.p (n+1)).2)
    (he : (s.p (n+1)).2=(s.p 0).2) :
    s.turns (n+2)=4 ∨ s.turns (n+2)= -4 := by
  have hh := s.lift h.simple
  rw [s.top_first (n:=n) (fun i hi' => by have := hi i hi';omega),s.top_last h.simple hi] at hh
  have hc : s.chord 0 (n+1)=unit (neg (s.d (n+1))) := by
    have hl : move (s.p (n+1)) (s.d (n+1))=s.p 0 :=
      (s.walk (n+1)).symm.trans h.closes
    rw [chord,←hl,gap_left,(gap_zero _ _).mpr rfl]
    rfl
  rw [hc] at hh
  have hstep : (move (s.p (n+1)) (s.d (n+1))).2=(s.p (n+1)).2 := by
    rw [←s.walk,h.closes,he]
  have hfirst : (move (s.p 0) (s.d 0)).2≤(s.p 0).2 := by
    rw [←s.walk,←he]
    exact hi 1 (by omega)
  have hlast : (s.p n).2≤(move (s.p n) (s.d n)).2 := by
    rw [←s.walk]
    exact hi n (by omega)
  have ht := h.turns
  have hb := s.bend n
  have hc' : s.turns (n+2)=weight (s.b 0)+total n (fun i => weight (s.b (i+1)))+
      weight (s.b (n+1)) := by
    unfold turns
    rw [total,total_head]
  cases hc : s.d (n+1) <;> simp [hc,move] at hstep
  all_goals
    cases hf : s.b 0 <;> cases hl : s.b (n+1) <;> cases hn : s.d n <;>
      simp [hc,hf,hl,hn,turn,Direction.left,Direction.right] at ht hb
  all_goals
    simp [ht,hf,hl,hc,hn,move,west,label,neg,unit,weight] at hfirst hlast hh hc' <;> omega

#print axioms north_cross
#print axioms summit
end Path
end LangtonsAnt.Oblique.Clock.Snow.Winding

/-!
# Cutting at a highest edge

Repeat the cycle once and shift the time origin inside the first
copy. The extra copy supplies all wrap-around facts needed for
the seam. Only the original n+2 query positions are counted.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Path

def fold (n i : Nat) := if i<n+2 then i else i-(n+2)
variable {s : Path} {n q : Nat}

def Loop.twice (h : s.Loop n) : Path where
  p := fun i => s.p (fold n i)
  d := fun i => s.d (fold n i)
  b := fun i => s.b (fold n i)
  walk := by
    intro i
    by_cases he : i=n+1
    · subst i
      rw [show fold n (n+1+1)=0 by unfold fold;split <;> omega,
        show fold n (n+1)=n+1 by unfold fold;split <;> omega,←s.walk,h.closes]
    rw [show fold n (i+1)=fold n i+1 by unfold fold;split <;> split <;> omega,s.walk]
  bend := by
    intro i
    by_cases he : i=n+1
    · subst i
      rw [show fold n (n+1+1)=0 by unfold fold;split <;> omega,
        show fold n (n+1)=n+1 by unfold fold;split <;> omega,h.turns]
    rw [show fold n (i+1)=fold n i+1 by unfold fold;split <;> split <;> omega,s.bend]

def Loop.shift (h : s.Loop n) (q : Nat) := h.twice.suffix q

theorem Loop.bump (h : s.Loop n) (hq : q<n+2) : (h.shift q).Loop n := by
  have hz : fold n q=q := by unfold fold;split <;> omega
  have he : fold n (q+(n+2))=q := by unfold fold;split <;> omega
  constructor
  · intro i j hi hj eq
    change s.p (fold n (q+i))=s.p (fold n (q+j)) at eq
    have hi' : fold n (q+i)<n+2 := by unfold fold;split <;> omega
    have hj' : fold n (q+j)<n+2 := by unfold fold;split <;> omega
    have ho : fold n (q+i)<fold n (q+j) ∨ fold n (q+j)<fold n (q+i) := by
      unfold fold
      (repeat' split) <;> omega
    rcases ho with ho|ho
    · exact h.simple _ _ ho hj' eq
    · exact h.simple _ _ ho hi' eq.symm
  · change s.p (fold n (q+(n+2)))=s.p (fold n q)
    rw [he,hz]
  · change s.d (fold n q)=turn (s.b (fold n q)) (s.d (fold n (q+(n+1))))
    rw [hz]
    cases q with
    | zero =>
      rw [show fold n (0+(n+1))=n+1 by unfold fold;split <;> omega]
      exact h.turns
    | succ q =>
      rw [show fold n (q+1+(n+1))=q by unfold fold;split <;> omega]
      exact s.bend _

theorem Loop.preserve (h : s.Loop n) (hq : q<n+2) :
    (h.shift q).turns (n+2)=s.turns (n+2) := by
  let f := fun i => weight (s.b i)
  let m := n+2-q
  have hm : q+m=n+2 := Nat.add_sub_of_le (by omega)
  have ha : total m (fun i => f (fold n (q+i)))=total m (fun i => f (q+i)) := by
    apply total_same
    intro i hi
    rw [show fold n (q+i)=q+i by unfold fold;split <;> omega]
  have hb : total q (fun i => f (fold n (q+(m+i))))=total q f := by
    apply total_same
    intro i hi
    rw [show fold n (q+(m+i))=i by unfold fold;split <;> omega]
  have hl := total_pair m q (fun i => f (fold n (q+i)))
  have hr := total_pair q m f
  rw [show m+q=n+2 by omega,ha,hb] at hl
  rw [hm] at hr
  change total (n+2) (fun i => f (fold n (q+i)))=total (n+2) f
  rw [hl,hr,Int.add_comm]

theorem Loop.summit (h : s.Loop n) :
    ∃ q, q<n+2 ∧ (∀ i, i<n+2 → ((h.shift q).p i).2≤((h.shift q).p (n+1)).2) ∧
      ((h.shift q).p (n+1)).2=((h.shift q).p 0).2 := by
  obtain ⟨i,hi,hh⟩ := s.roof (n+1)
  have horiz (p : Point) (d : Direction) (ha : axis d=0) :
      (move p d).2=p.2 := by cases d <;> simp [axis,move] at ha ⊢
  have hb : ∃ q, q<n+2 ∧ (s.p (fold n q)).2=(s.p i).2 ∧
      (s.p (fold n (q+(n+1)))).2=(s.p i).2 := by
    by_cases ha : axis (s.d i)=0
    · have hu : (s.p (i+1)).2=(s.p i).2 := by rw [s.walk,horiz _ _ ha]
      by_cases he : i=n+1
      · subst i
        rw [h.closes] at hu
        exact ⟨0,by omega,by rw [show fold n 0=0 by unfold fold;split <;> omega,hu],by rw [show fold n (0+(n+1))=n+1 by unfold fold;split <;> omega]⟩
      exact ⟨i+1,by omega,by rw [show fold n (i+1)=i+1 by unfold fold;split <;> omega,hu],
        by rw [show fold n (i+1+(n+1))=i by unfold fold;split <;> omega]⟩
    refine ⟨i,by omega,by rw [show fold n i=i by unfold fold;split <;> omega],?_⟩
    cases i with
    | zero =>
      have h₀ := axis_turn (s.d (n+1)) (s.b 0)
      rw [←h.turns] at h₀
      have hd := axis_range (s.d 0)
      have hk := horiz (s.p (n+1)) (s.d (n+1)) (by omega)
      rw [←s.walk,h.closes] at hk
      rw [show fold n (0+(n+1))=n+1 by unfold fold;split <;> omega,hk]
    | succ i =>
      have hh' := s.alternate i
      have hd := axis_range (s.d (i+1))
      rw [show fold n (i+1+(n+1))=i by unfold fold;split <;> omega,s.walk i,horiz _ _ (by omega)]
  obtain ⟨q,hq,h₀,h₁⟩ := hb
  refine ⟨q,hq,?_,h₁.trans h₀.symm⟩
  intro j hj
  change (s.p (fold n (q+j))).2≤(s.p (fold n (q+(n+1)))).2
  rw [h₁]
  exact hh _ (by unfold fold;split <;> omega)

theorem Loop.four (h : s.Loop n) :
    s.turns (n+2)=4 ∨ s.turns (n+2)= -4 := by
  obtain ⟨q,hq,hi,he⟩ := h.summit
  have hh := (h.shift q).summit (h.bump hq) hi he
  rwa [h.preserve hq] at hh

#print axioms Loop.bump
#print axioms Loop.preserve
#print axioms Loop.summit
#print axioms Loop.four
end LangtonsAnt.Oblique.Clock.Snow.Winding.Path
