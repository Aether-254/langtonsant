import RailMesh
import RailMasks

/-!
# Charging a bounded lower-radius family

Per axis a pair of tip lists costs six smaller balls. For wings,
two sides, at most sixteen labels and nine possible ranks suffice;
the fixed-pose uniqueness theorem supplies one fixed mark per class.
-/
namespace LangtonsAnt.Hamming.Rails

def EndMark (b : Bool) (c : Board) (u : State) :=
  ∃ e q, Tip e (ref b c) (rotateState (rot b) u) q

theorem end_marks (p d c s b) :
    ∃ qs : List Point, qs.length≤6 ∧ ∀ i, (run s i).pos=p → (run s i).dir=d →
      EndMark b c (run s i) → ∃ q∈qs, (run s i).board q≠c q := by
  obtain ⟨L,hL,hl⟩ := tips (rotatePoint (rot b) p) (rotateDir (rot b) d) (ref b c)
    (rotateState (rot b) s) true
  obtain ⟨U,hU,hu⟩ := tips (rotatePoint (rot b) p) (rotateDir (rot b) d) (ref b c)
    (rotateState (rot b) s) false
  refine ⟨(L++U).map (rotatePoint (inverseRotation (rot b))),?_,?_⟩
  · rw [List.length_map,List.length_append]
    omega
  rintro i hp hd ⟨e,t,ht⟩
  refine ⟨_,List.mem_map.mpr ⟨t,?_,rfl⟩,ht.1⟩
  rw [← rotate_run] at ht
  have hp' : (run (rotateState (rot b) s) i).pos=rotatePoint (rot b) p := by
    rw [rotate_run]
    exact congrArg (rotatePoint (rot b)) hp
  have hd' : (run (rotateState (rot b) s) i).dir=rotateDir (rot b) d := by
    rw [rotate_run]
    exact congrArg (rotateDir (rot b)) hd
  apply List.mem_append.mpr
  cases e
  · exact Or.inr (hu _ hp' hd' _ ht)
  · exact Or.inl (hl _ hp' hd' _ ht)

variable {k C : Nat} {s : State} {c : Board} {p : Point} {d : Direction}

def Bin (k : Nat) (p : Point) (d : Direction) (c : Board)
    (F : List Int) (b e : Bool) (y : Int) (r : Nat) (u : State) :=
  Hit p d c k u ∧ ∃ x, rank e F x=r ∧
    Wing e (rotatePoint (rot b) p) F (ref b c) (rotateState (rot b) u) x y

theorem bin_count (h : Uniform k C) (p d c F b e y r s n) :
    count (Bin (k+1) p d c F b e y r) s n ≤ C := by
  by_cases he : ∃ j, Bin (k+1) p d c F b e y r (run s j)
  · obtain ⟨j,hj,x,hx,ha⟩ := he
    let t := rotatePoint (inverseRotation (rot b)) (x,y)
    apply Nat.le_trans _ (h p d (flip c t) s n)
    apply count_le
    rintro i _ ⟨hi,z,hz,hb⟩
    have hq : z=x := by
      rw [← rotate_run] at ha hb
      apply Wing.unique hb ha _ _ _ (hz.trans hx.symm)
      · rw [rotate_run];exact congrArg (rotatePoint (rot b)) hi.1
      · rw [rotate_run];exact congrArg (rotatePoint (rot b)) hj.1
      · rw [rotate_run,rotate_run]
        exact congrArg (rotateDir (rot b)) (hi.2.1.trans hj.2.1.symm)
    subst z
    have hd : (run s i).board t≠c t := Wing.marked hb (Or.inl rfl)
    exact ⟨hi.1,hi.2.1,shrink hi.2.2 hd⟩
  · rw [count_none (fun j _ hm => he ⟨j,hm⟩)]
    exact Nat.zero_le _

def wings (k : Nat) (p : Point) (d : Direction) (c : Board)
    (F G : List Int) (b : Bool) (u : State) :=
  ∃ e∈[false,true], ∃ y∈labels b G, ∃ r∈List.range 9, Bin k p d c F b e y r u

theorem wing_count (h : Uniform k C) (p d c F) (G : List Int) (b s n) (hg : G.length≤8) :
    count (wings (k+1) p d c F G b) s n ≤ 2*(16*(9*C)) := by
  have hb (e : Bool) (y : Int) :
      count (fun u => ∃ r∈List.range 9, Bin (k+1) p d c F b e y r u) s n ≤ 9*C := by
    have := count_union (List.range 9) (Bin (k+1) p d c F b e y) (s:=s) (n:=n)
      (C:=C) (fun _ _ => bin_count h _ _ _ _ _ _ _ _ _ _)
    rwa [List.length_range] at this
  have hl : (labels b G).length≤16 := by
    rw [labels,List.length_append,List.length_map,List.length_map]
    omega
  unfold wings
  apply count_union [false,true]
  intro e _
  apply Nat.le_trans _ (Nat.mul_le_mul_right (9*C) hl)
  exact count_union (labels b G) (fun y u => ∃ r∈List.range 9, Bin (k+1) p d c F b e y r u)
    (fun y _ => hb e y)

def bill (C : Nat) := 6*C+2*(16*(9*C))

theorem cost_axis (h : Uniform k C) (hk : k+1≤7) (a : Anchor s c (k+1)) (p d b n) :
    count (fun u => Hit p d c (k+1) u ∧ Oriented a p b u) s n ≤ bill C := by
  obtain ⟨qs,hq,he⟩ := end_marks p d c s b
  have hg := charge h p d c qs s n
  have hx : (line a b).length≤8 := Nat.le_trans (line_length _ _) (by omega)
  have hy : (line a (!b)).length≤8 := Nat.le_trans (line_length _ _) (by omega)
  have hu := wing_count h p d c (line a b) _ b s n hy
  apply Nat.le_trans _ (union_le (Nat.le_trans hg (Nat.mul_le_mul_right C hq)) hu)
  apply count_le
  rintro i _ ⟨hi,ht|⟨e,x,y,hl,hw⟩⟩
  · obtain ⟨q,hq,hd⟩ := he i hi.1 hi.2.1 ht
    exact Or.inl ⟨q,hq,hi.1,hi.2.1,shrink hi.2.2 hd⟩
  · have hr : rank e (line a b) x < 9 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (rank_le _ _ _) hx) (by decide)
    exact Or.inr ⟨e,by cases e <;> simp,y,hl,_,List.mem_range.mpr hr,hi,x,rfl,hw⟩

theorem budget (h : Uniform k C) (hk : k+1≤7) :
    Costs (k+1) 28 (bill C+bill C) := by
  intro p d c s a hp hd
  obtain ⟨X,hx,hX⟩ := ready a hp hd hk false
  obtain ⟨Y,hy,hY⟩ := ready a hp hd hk true
  refine ⟨X,Y,hx,hy,fun u => (Hit p d c (k+1) u ∧ Oriented a p false u) ∨
    (Hit p d c (k+1) u ∧ Oriented a p true u),
    fun n => union_le (cost_axis h hk a p d false n) (cost_axis h hk a p d true n),?_⟩
  intro i hi hc hg
  exact (mesh hX hY hk hi hc hg).imp (fun h => ⟨hi,h⟩) (fun h => ⟨hi,h⟩)

theorem through_seven (h : Uniform k C) (hk : k+1≤7) :
    Uniform (k+1) (28*28*C+(4+(bill C+bill C))) :=
  relax h (budget h hk)

end LangtonsAnt.Hamming.Rails
