import RailRack
import HammingThree

/-!
# Classifying hits away from an anchor grid

Keep a single hit with a prescribed pose. In either coordinate, retain
the head coordinate and the coordinates of all its discrepancies.
Each omitted stripe of a later or earlier hit with this same pose and
any discrepancies has at least two of them. If the enlarged grid is
empty and every quadrant has a discrepancy, one axis must have two
such stripes on opposite sides of the head.
-/
namespace LangtonsAnt.Hamming.Rails
open BoardTrace

def rot (b : Bool) : Direction := if b then .east else .north

def ref (b : Bool) (c : Board) : Board := fun q => c (rotatePoint (inverseRotation (rot b)) q)

theorem first (b : Bool) (p : Point) : (rotatePoint (rot b) p).1=coord b p := by
  cases b <;> rfl

theorem spins {k : Nat} {u : State} {c : Board} (h : Ball c k u) (b : Bool) :
    Ball (ref b c) k (rotateState (rot b) u) := by
  obtain ⟨xs,hl,hc⟩ := h
  exact ⟨xs.map (rotatePoint (rot b)),by rwa [List.length_map],
    fun q hq => List.mem_map.mpr ⟨_,hc _ hq,inverse_rotatePoint _ _⟩⟩

def Crowded (p : Point) (c : Board) (u : State) :=
  ∀ r, ∃ q, Quadrant r p q ∧ u.board q ≠ c q

theorem spin_crowded {p : Point} {u : State} {c : Board} (h : Crowded p c u) (b : Bool) :
    Crowded (rotatePoint (rot b) p) (ref b c) (rotateState (rot b) u) := by
  intro r
  obtain ⟨q,hq,hc⟩ := h (rotateDir (rot b) r)
  refine ⟨rotatePoint (rot b) q,?_,?_⟩
  · cases b <;> cases r <;>
      simp [Quadrant,rot,rotatePoint,rotateDir,Direction.right] at hq ⊢ <;> exact hq
  · simpa only [rotateState,ref,rotatePoint_inverse] using hc

def Wide (p : Point) (c : Board) (X : List Int) (u : State) :=
  (∃ q, u.board q≠c q ∧ q.1∉X ∧ q.1<p.1) ∧
  (∃ q, u.board q≠c q ∧ q.1∉X ∧ p.1<q.1)

def Paired (c : Board) (X : List Int) (u : State) :=
  ∀ q, u.board q≠c q → q.1∉X →
    ∃ z : Point, z≠q ∧ z.1=q.1 ∧ u.board z≠c z

variable {s u : State} {p : Point} {d : Direction} {c : Board} {k i : Nat} {X Y : List Int}

def line (a : Anchor s c k) (b : Bool) :=
  coord b (run s a.time).pos :: a.marks.map (coord b)

theorem line_length (a : Anchor s c k) (b : Bool) : (line a b).length ≤ k+1 := by
  rw [line,List.length_cons,List.length_map]
  exact Nat.succ_le_succ a.size

theorem paired_line (a : Anchor s c k) (b : Bool) (he : (run s i).pos=(run s a.time).pos)
    (hx : line a b ⊆ X) :
    Paired (ref b c) X (rotateState (rot b) (run s i)) := by
  have hc (v : Point) (h : coord b v ∉ X) : (run s a.time).board v=c v := by
    apply Classical.byContradiction
    intro hn
    exact h (hx (List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨v,a.cover v hn,rfl⟩))))
  intro q hq hX
  let t := rotatePoint (inverseRotation (rot b)) q
  have ht : coord b t=q.1 := by rw [← first];simp only [t,inverse_rotatePoint]
  have hf : coord b t ∉ X := by rwa [ht]
  have ha : coord b (run s a.time).pos≠coord b t :=
    fun h => hf (h ▸ hx (List.mem_cons.mpr (Or.inl rfl)))
  have hh : (run s i).board t ≠ c t := hq
  obtain ⟨v,hv,hg,hd⟩ := stripe_pair_window s a.time i b t ha (by rw [he];exact ha)
    (by rw [hc t hf];exact Ne.symm hh)
  rw [hc v (by rw [hg];exact hf)] at hd
  refine ⟨rotatePoint (rot b) v,?_,by rw [first,hg,ht],?_⟩
  · intro h
    apply hv
    rw [← rotatePoint_inverse (rot b) v,h]
  · simpa only [ref,rotateState,rotatePoint_inverse] using Ne.symm hd

theorem split_axis (hc : Crowded p c u) (hx : p.1∈X) (hy : p.2∈Y)
    (hg : ∀ q ∈ Anchor.grid X Y, u.board q=c q) :
    Wide p c X u ∨ Wide (rotatePoint .east p) (ref true c) Y (rotateState .east u) := by
  have good (b : Bool) (Z : List Int) (hz : coord b p∈Z)
      (hn : ¬ Wide (rotatePoint (rot b) p) (ref b c) Z (rotateState (rot b) u)) :
      ∃ a : Bool, ∀ q, u.board q≠c q → Anchor.side a (coord b p) (coord b q) → coord b q∈Z := by
    by_cases hs : ∃ q, u.board q≠c q ∧ coord b q∉Z ∧ coord b q < coord b p
    · obtain ⟨q,hd,hq,hl⟩ := hs
      refine ⟨true,fun w hw he => Classical.byContradiction fun hf => hn ?_⟩
      have hne : coord b p ≠ coord b w := fun h => hf (h ▸ hz)
      change coord b p ≤ coord b w at he
      exact ⟨⟨rotatePoint (rot b) q,by simpa only [rotateState,ref,rotatePoint_inverse] using hd,
        by rwa [first],by rwa [first,first]⟩,
        ⟨rotatePoint (rot b) w,by simpa only [rotateState,ref,rotatePoint_inverse] using hw,
        by rwa [first],by rw [first,first];omega⟩⟩
    · refine ⟨false,fun q hd he => Classical.byContradiction fun hq => hs ⟨q,hd,hq,?_⟩⟩
      have hne : coord b p ≠ coord b q := fun h => hq (h ▸ hz)
      change coord b q ≤ coord b p at he
      omega
  apply Classical.byContradiction
  intro hn
  obtain ⟨x,hx'⟩ := good false X hx (fun h => hn (Or.inl h))
  obtain ⟨y,hy'⟩ := good true Y hy (fun h => hn (Or.inr h))
  have hr : ∃ r, ∀ q, Quadrant r p q →
      Anchor.side x p.1 q.1 ∧ Anchor.side y p.2 q.2 := by
    cases x <;> cases y
    · exact ⟨.south,by simp [Quadrant,rotatePoint,Anchor.side]⟩
    · exact ⟨.east,by simp [Quadrant,rotatePoint,Anchor.side,and_comm]⟩
    · exact ⟨.west,by simp [Quadrant,rotatePoint,Anchor.side,and_comm]⟩
    · exact ⟨.north,by simp [Quadrant,rotatePoint,Anchor.side]⟩
  obtain ⟨r,hr⟩ := hr
  obtain ⟨q,hq,hd⟩ := hc r
  exact hd (hg q (Anchor.grid_mem (hx' q hd (hr q hq).1) (hy' q hd (hr q hq).2)))

theorem spend (h : Ball c k u) (hw : Wide p c X u) (hp : Paired c X u) : 4≤k := by
  obtain ⟨⟨q,hq,hx,hl⟩,⟨z,hz,hy,hr⟩⟩ := hw
  exact pair_cost h false q z (by change q.1≠z.1;omega) hq hz (hp q hq hx) (hp z hz hy)

private theorem duo (hp : Paired c X u) {q : Point} (hd : u.board q≠c q) (hx : q.1∉X) :
    ∃ a b : Int, a<b ∧ u.board (q.1,a)≠c (q.1,a) ∧ u.board (q.1,b)≠c (q.1,b) := by
  obtain ⟨⟨x,y⟩,hne,he,hz⟩ := hp q hd hx
  cases q with
  | mk l r =>
    change x=l at he
    subst x
    have hy : y≠r := fun h => hne (by rw [h])
    rcases Int.lt_or_gt_of_ne hy with h|h
    · exact ⟨y,r,h,hz,hd⟩
    · exact ⟨r,y,h,hd,hz⟩

theorem shape (h : Ball c 4 u) (hs : u.pos=p) (hd : u.dir=d)
    (hw : Wide p c X u) (hp : Paired c X u) (hc : Crowded p c u) :
    ∃ A : Rack p, A.Fit c d u ∧ A.l ∉ X ∧ A.r ∉ X := by
  obtain ⟨⟨q,hq,hx,hl⟩,⟨z,hz,hy,hr⟩⟩ := hw
  obtain ⟨a,b,ha,ha₁,ha₂⟩ := duo hp hq hx
  obtain ⟨w,v,hv,hv₁,hv₂⟩ := duo hp hz hy
  have hf (t : Point) : u.board t≠c t ↔
      (t.1=q.1 ∧ (t.2=a ∨ t.2=b)) ∨ (t.1=z.1 ∧ (t.2=w ∨ t.2=v)) := by
    cases t with
    | mk x y =>
      change u.board (x,y)≠c (x,y) ↔ (x=q.1 ∧ (y=a ∨ y=b)) ∨ (x=z.1 ∧ (y=w ∨ y=v))
      constructor
      · intro ht
        apply Classical.byContradiction
        intro hn
        obtain ⟨xs,hk,hg⟩ := h
        have h₁ : [(x,y),(q.1,a),(q.1,b),(z.1,w),(z.1,v)].Nodup := by
          simp
          omega
        have h₂ : [(x,y),(q.1,a),(q.1,b),(z.1,w),(z.1,v)] ⊆ xs := by
          intro t hm
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
          rcases hm with rfl|rfl|rfl|rfl|rfl
          · exact hg _ ht
          · exact hg _ ha₁
          · exact hg _ ha₂
          · exact hg _ hv₁
          · exact hg _ hv₂
        have : 5≤xs.length := h₁.length_le_of_subset h₂
        omega
      · rintro (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩)
        · exact ha₁
        · exact ha₂
        · exact hv₁
        · exact hv₂
  have corners (r : Direction) :
      ∃ t, Quadrant r p t ∧
        ((t.1=q.1 ∧ (t.2=a ∨ t.2=b)) ∨ (t.1=z.1 ∧ (t.2=w ∨ t.2=v))) := by
    obtain ⟨t,ht,hm⟩ := hc r
    exact ⟨t,ht,(hf t).mp hm⟩
  have bound (r : Direction) := corners r
  have hl' : a≤p.2 ∧ p.2≤b := by
    obtain ⟨_,hu,hu'⟩ := bound .south
    obtain ⟨_,ht,ht'⟩ := bound .east
    simp only [Quadrant,rotatePoint] at hu ht
    omega
  have hr' : w≤p.2 ∧ p.2≤v := by
    obtain ⟨_,hu,hu'⟩ := bound .west
    obtain ⟨_,ht,ht'⟩ := bound .north
    simp only [Quadrant,rotatePoint] at hu ht
    omega
  exact ⟨⟨q.1,z.1,a,b,w,v,hl,hr,ha,hv,hl',hr'⟩,⟨hs,hd,hf⟩,hx,hy⟩

end LangtonsAnt.Hamming.Rails
