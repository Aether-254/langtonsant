import PigmentStripe

/-!
# A headless incoming-edge signature on three stripes

Two columns and one row, initially white but with arbitrary changes
elsewhere, identify both doubled midpoint coordinates. All unreported
points off these three lines are irrelevant; duplicates are harmless.
-/
namespace LangtonsAnt.Pigment.Seal
open BoardTrace
set_option maxHeartbeats 0
variable {s : State} {X Y : Int} {n : Nat} {ps : List Point}

def Lines (X Y : Int) (p : Point) : Prop := p.1=X-1 ∨ p.1=X ∨ p.2=Y

structure Fresh (s : State) (X Y : Int) : Prop where
  west : s.pos.1<X-1
  north : Y<s.pos.2
  white : ∀ p, Lines X Y p → s.board p=false

def Listed (b : Board) (X Y : Int) (ps : List Point) : Prop :=
  ∀ p, Lines X Y p → (b p=true ↔ p∈ps)

def stamp (X Y : Int) (ps : List Point) : Bool :=
  level (X-1) ps == 2 && level X ps == 0 &&
    level (-Y) (ps.map (rotatePoint .west)) == 1

theorem sparse_level (west : s.pos.1<X)
    (white : ∀ p : Point, p.1=X → s.board p=false)
    (shown : ∀ p : Point, p.1=X → ((run s n).board p=true ↔ p∈ps)) :
    level X ps=clip (middle (run s n)).1 X := by
  let qs := insertAll ps []
  let past := (List.range n).map (fun i => (run s i).pos)
  have nodup : (insertAll past qs).Nodup := nodup_insertAll (nodup_insertAll List.nodup_nil)
  have cover : Covers s.board (run s n).board (insertAll past qs) := by
    intro p ne
    apply mem_insertAll.mpr
    left
    by_cases h : ∃ i<n, (run s i).pos=p
    · obtain ⟨i,k,eq⟩ := h
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr k,eq⟩
    exact (ne (TraceHull.untouched s n p (fun i hi e => h ⟨i,hi,e⟩)).symm).elim
  have same (xs : List Point) :
      stripe false X s.board (run s n).board (insertAll xs qs)=raw X qs := by
    induction xs with
    | nil =>
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      have mem : p∈ps := by simpa [qs,insertAll,mem_insertAll] using hp
      by_cases e : p.1=X
      · simp [dye,change,white _ e,(shown _ e).mpr mem,coord]
      simp [dye,coord,delta,e]
    | cons p xs ih =>
      by_cases e : p∈insertAll xs qs
      · rw [insertAll,ite_eq_left e]
        exact ih
      rw [insertAll,ite_eq_right e]
      change dye false X s.board (run s n).board p +
        stripe false X s.board (run s n).board (insertAll xs qs)=_
      rw [ih]
      by_cases k : p.1=X
      · have no : p∉ps := fun m =>
          e (mem_insertAll.mpr (Or.inr (mem_insertAll.mpr (Or.inl m))))
        have blank : (run s n).board p=false := Bool.eq_false_iff.mpr
          (fun b => no ((shown p k).mp b))
        simp [dye,change,white p k,blank]
      simp [dye,coord,delta,k]
  have ledger := stripe_run false X s n nodup cover
  rw [same] at ledger
  have old := ray_before false X s west
  have e := ray_fold false X (run s n)
  change fold4 (ray false X (run s n))=clip (middle (run s n)).1 X at e
  change fold4 (-raw X qs)=_
  rw [←e]
  unfold fold4
  omega

theorem Fresh.sealed (old : Fresh s X Y) (l : Listed (run s n).board X Y ps) :
    stamp X Y ps=true ↔ middle (run s n)=(2*X-1,2*Y) := by
  have west := old.west
  have left := sparse_level (n:=n) west
    (fun p e => old.white p (Or.inl e)) (fun p e => l p (Or.inl e))
  have right := sparse_level (s:=s) (X:=X) (n:=n) (by omega)
    (fun p e => old.white p (Or.inr (Or.inl e))) (fun p e => l p (Or.inr (Or.inl e)))
  have base : (rotateState .west s).pos.1< -Y := by
    have u := old.north
    simp [rotateState,rotatePoint]
    omega
  have row : level (-Y) (ps.map (rotatePoint .west)) =
      clip (middle (run (rotateState .west s) n)).1 (-Y) := by
    apply sparse_level base
    · intro p e
      apply old.white
      simp [Lines,rotatePoint,inverseRotation]
      omega
    intro p e
    rw [rotate_run]
    have m := l (rotatePoint .east p) (by simp [Lines,rotatePoint];omega)
    change (run s n).board (rotatePoint .east p)=true ↔ _
    rw [m,List.mem_map]
    constructor
    · intro h
      exact ⟨rotatePoint .east p,h,inverse_rotatePoint .west p⟩
    rintro ⟨q,h,rfl⟩
    rwa [show rotatePoint .east (rotatePoint .west q)=q from rotatePoint_inverse .west q]
  rw [rotate_run] at row
  have rot (u : State) : (middle (rotateState .west u)).1= -(middle u).2 := by
    cases hd : u.dir <;>
      simp [middle,rotateState,rotateDir,rotatePoint,Direction.left,move,hd] <;> omega
  rw [rot] at row
  unfold stamp
  rw [left,right,row]
  simp only [Bool.and_eq_true,beq_iff_eq,Prod.ext_iff]
  unfold clip remainder
  omega

#print axioms sparse_level
#print axioms Fresh.sealed
end LangtonsAnt.Pigment.Seal
