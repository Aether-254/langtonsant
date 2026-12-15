import RailEdge
import RailGate

/-!
# Isolated two-row ends

A wing has just one two-cell column outside the fixed line list on
its side of the head. Compare two such visits with the same pose,
side, lower height, and rank among those lines. At the inner column,
quadrant domination confines every visit to those same two heights,
regardless of what happens on the other side. The local column switch
then precludes any farther visit. Thus the outer coordinate is fixed.
-/
namespace LangtonsAnt.Hamming.Rails
open Ridge

def Wing (e : Bool) (p : Point) (F : List Int) (c : Board) (u : State) (x y : Int) :=
  signed e x < signed e p.1 ∧ x∉F ∧ Pair e c u x y (y+1) ∧
  ∀ q, u.board q≠c q → signed e q.1 < signed e p.1 → q.1≠x → q.1∈F

def rank (e : Bool) (F : List Int) (x : Int) :=
  (F.filter fun a => decide (signed e a≤signed e x)).length

theorem rank_le (e : Bool) (F : List Int) (x : Int) : rank e F x≤F.length :=
  List.length_filter_le _ _

theorem rank_step (e : Bool) (F : List Int) {x y : Int} (h : signed e x≤signed e y) :
    rank e F x ≤ rank e F y ∧
    (∀ t∈F, signed e x < signed e t → signed e t ≤ signed e y → rank e F x < rank e F y) := by
  induction F with
  | nil => exact ⟨Nat.le_refl _,fun _ ht => (List.not_mem_nil ht).elim⟩
  | cons a F ih =>
    have head (z : Int) :
        rank e (a::F) z = rank e F z + (if signed e a ≤ signed e z then 1 else 0) := by
      by_cases he : signed e a ≤ signed e z <;> simp [rank,he]
    rw [head,head]
    constructor
    · have := ih.1
      split <;> (try split) <;> omega
    · intro t ht hx hy
      rcases List.mem_cons.mp ht with rfl|ht
      · have := ih.1
        split <;> (try split) <;> omega
      · have := ih.2 t ht hx hy
        split <;> (try split) <;> omega

theorem block_east (R : Return) {x y z : Int} (hx : R.s.pos.1<x) (hz : x<z)
    (hc : R.Changed (x,y)) (hd : R.Changed (z,y))
    (hb : ∀ t, R.Changed t → x≤t.1 → y≤t.2 ∧ t.2≤y+1) : False := by
  have hl : StayOn R.s R.n x y := by
    intro i hi he
    rcases Nat.eq_or_lt_of_le hi with hg|hg
    · rw [hg,R.head] at he
      omega
    rw [← R.state_nat hg] at he ⊢
    obtain ⟨u,hu,hh⟩ := R.domination .north i
    obtain ⟨v,hv,hk⟩ := R.domination .west i
    simp only [Quadrant,rotatePoint] at hu hv
    have := hb u hh (by omega)
    have := hb v hk (by omega)
    unfold Band
    omega
  obtain ⟨i,h⟩ := R.visited hd
  have hp := (R.at_iff _ _).mp h
  exact hc (column_clear hl hx (by rw [R.head];exact hx)
    (Nat.le_of_lt (R.bounds i).2) (by change x < (R.state i).pos.1;rw [hp];exact hz))

theorem block (R : Return) {e : Bool} {x y z : Int}
    (hx : signed e x < signed e R.s.pos.1) (hz : signed e z < signed e x)
    (hc : ∀ i, i=y ∨ i=y+1 → R.Changed (x,i))
    (hd : ∀ i, i=y ∨ i=y+1 → R.Changed (z,i))
    (hb : ∀ t, R.Changed t → signed e t.1≤signed e x → y≤t.2 ∧ t.2≤y+1) : False := by
  cases e
  · simp [signed] at hx hz hb
    exact block_east R hx hz (hc _ (Or.inl rfl)) (hd _ (Or.inl rfl)) (fun t => hb t.1 t.2)
  · simp [signed] at hx hz hb
    apply block_east (spin R .south) (x:=-x) (z:=-z) (y:=-(y+1))
    · change -R.s.pos.1 < -x
      omega
    · omega
    · rw [spin_changed]
      simpa only [rotatePoint,inverseRotation,Int.neg_neg] using hc _ (Or.inr rfl)
    · rw [spin_changed]
      simpa only [rotatePoint,inverseRotation,Int.neg_neg] using hd _ (Or.inr rfl)
    intro t ht he
    rw [spin_changed] at ht
    simp only [rotatePoint,inverseRotation] at ht
    have := hb _ _ ht (by omega)
    omega

namespace Wing
variable {p : Point} {c : Board} {u s : State} {e : Bool} {F : List Int} {x y z : Int}
  {i j : Nat}

theorem marked (h : Wing e p F c u x y) {w : Int} (hw : w=y ∨ w=y+1) :
    u.board (x,w)≠c (x,w) := by
  rcases hw with rfl|rfl
  · exact h.2.2.1.2.1
  · exact h.2.2.1.2.2.1

theorem across_clear (h : Wing e p F c u x y) (hz : signed e z<signed e p.1)
    (hf : z∉F) (hne : z≠x) (w : Int) : u.board (z,w)=c (z,w) :=
  Classical.byContradiction fun he => hf (h.2.2.2 _ he hz hne)

theorem near_row (h : Wing e p F c u x y) {t : Point} (ht : u.board t≠c t)
    (hp : signed e t.1 < signed e p.1) (hr : rank e F t.1≤rank e F x) :
    y≤t.2 ∧ t.2≤y+1 := by
  rcases h.2.2.1.2.2.2 t ht with ⟨_,hy⟩|hg
  · omega
  · unfold Gap at hg
    have hn : t.1≠x := fun he => by rw [he] at hg;omega
    have hf := h.2.2.2 _ ht hp hn
    have he := (rank_step e F (x:=x) (y:=t.1) (by omega)).2 t.1 hf (by omega) (Int.le_refl _)
    omega

theorem obstruction (ha : Wing e p F c (run s i) x y)
    (hb : Wing e p F c (run s j) z y)
    (hp : (run s i).pos=p) (hp' : (run s j).pos=p)
    (hd : (run s i).dir=(run s j).dir) (hr : rank e F x=rank e F z)
    (hz : signed e z<signed e x) : False := by
  have hn : z≠x := fun h => by rw [h] at hz;omega
  obtain ⟨R,hm,h⟩ := compare_pose s c (hp.trans hp'.symm) hd
    ⟨_,marked ha (Or.inl rfl),across_clear hb ha.1 ha.2.1 hn.symm _⟩
  apply block R (e:=e) (x:=x) (y:=y) (z:=z) (by rw [hm,hp];exact ha.1) hz
  · intro w hw
    exact (h _).mpr (Or.inl ⟨marked ha hw,fun hc => hc (across_clear hb ha.1 ha.2.1 hn.symm _)⟩)
  · intro w hw
    exact (h _).mpr (Or.inr ⟨marked hb hw,fun hc => hc (across_clear ha hb.1 hb.2.1 hn _)⟩)
  intro t ht hs
  have he := Int.lt_of_le_of_lt hs ha.1
  have hh := (rank_step e F hs).1
  rcases (h _).mp ht with ⟨hc,_⟩|⟨hc,_⟩
  · exact near_row ha hc he hh
  · exact near_row hb hc he (by rwa [← hr])

theorem unique (ha : Wing e p F c (run s i) x y)
    (hb : Wing e p F c (run s j) z y)
    (hp : (run s i).pos=p) (hp' : (run s j).pos=p)
    (hd : (run s i).dir=(run s j).dir) (hr : rank e F x=rank e F z) : x=z := by
  rcases Int.lt_trichotomy (signed e x) (signed e z) with h|h|h
  · exact (obstruction hb ha hp' hp hd.symm hr.symm h).elim
  · cases e <;> simp [signed] at h <;> omega
  · exact (obstruction ha hb hp hp' hd hr h).elim

end Wing
end LangtonsAnt.Hamming.Rails
