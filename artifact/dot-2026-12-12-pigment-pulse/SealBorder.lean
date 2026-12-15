import FrameRim

/-!
# Outer frames of arbitrary positive thickness

A displayed list may contain duplicates and further true black
sites. Each omitted black cell must lie d coordinates behind
the displayed extremum in all four cardinal directions.
-/
namespace LangtonsAnt.Pigment.Seal
open Palette Frame
set_option maxHeartbeats 0
variable {s : State} {xs ps : List Point} {p : Point} {d : Nat}

def Shell (d : Nat) (b : Board) (ps : List Point) : Prop :=
  (∀ p∈ps, b p=true) ∧
    ∀ p, b p=true → p∉ps →
      ∀ r : Direction, ∃ q∈ps, (rotatePoint r p).1+(d:Int)≤(rotatePoint r q).1

def border (d : Nat) (xs : List Point) : List Point :=
  let x := rim .north xs
  let y := rim .east xs
  let z := rim .south xs
  let w := rim .west xs
  xs.filter fun p => decide (x<p.1+(d:Int) ∨ y<p.2+(d:Int) ∨ z< -p.1+(d:Int) ∨ w< -p.2+(d:Int))

theorem mem_border : p∈border d xs ↔ p∈xs ∧ ∃ r, rim r xs<(rotatePoint r p).1+(d:Int) := by
  simp only [border,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨h,a|a|a|a⟩
    · exact ⟨h,.north,a⟩
    · exact ⟨h,.east,a⟩
    · exact ⟨h,.south,a⟩
    exact ⟨h,.west,a⟩
  rintro ⟨h,r,e⟩
  refine ⟨h,?_⟩
  cases r <;> simp only [rotatePoint] at e <;> omega

theorem bordered {b : Board} (hd : 0<d) (h : Lists b xs) : Shell d b (border d xs) := by
  refine ⟨fun p hp => (h p).mpr (mem_border.mp hp).1,?_⟩
  intro p hp out r
  have mem := (h p).mp hp
  obtain ⟨q,hq,e⟩ := rim_attained r mem
  have le : (rotatePoint r p).1+(d:Int)≤rim r xs := by
    apply Int.le_of_not_gt
    intro a
    exact out (mem_border.mpr ⟨mem,r,a⟩)
  exact ⟨q,mem_border.mpr ⟨hq,r,by omega⟩,by omega⟩

theorem Shell.extent (h : Shell d s.board ps) (l : Lists s.board xs) :
    Pigment.extent ps=Pigment.extent xs := by
  apply Nat.le_antisymm
  · exact extent_mono (fun p hp => (l p).mp (h.1 p hp))
  apply radius_le
  intro p hp
  rcases List.mem_cons.mp hp with eq|mem
  · rw [eq];simp [proxy,norm]
  by_cases e : p∈ps
  · exact within e
  have bound (r : Direction) : (rotatePoint r p).1+(d:Int)≤Pigment.extent ps := by
    obtain ⟨u,hu,a⟩ := h.2 p ((l p).mpr mem) e r
    have z := within hu
    rw [←norm_rotate r u] at z
    unfold norm at z
    omega
  have a := bound .north
  have b := bound .east
  have c := bound .south
  have e := bound .west
  simp only [rotatePoint] at a b c e
  unfold norm
  omega


structure Side (d : Nat) (b : Board) (ps : List Point) : Prop where
  sub : ∀ p∈ps, b p=true
  hidden : ∀ p, b p=true → p∉ps → p.1≤peak ps-d ∧ -p.2≤Frame.depth ps-d

theorem Shell.side (h : Shell d s.board ps) (r : Direction) :
    Side d (rotateState r s).board (ps.map (rotatePoint r)) := by
  constructor
  · intro p hp
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
    change s.board (rotatePoint (inverseRotation r) (rotatePoint r u))=true
    rw [rotatePoint_inverse]
    exact h.1 _ hu
  intro p hp off
  let u := rotatePoint (inverseRotation r) p
  have e : s.board u=true := hp
  have eq : rotatePoint r u=p := by
    unfold u
    cases r <;> simp [rotatePoint,inverseRotation]
  have miss : u∉ps := fun k => off (List.mem_map.mpr ⟨u,k,eq⟩)
  obtain ⟨v,hv,a⟩ := h.2 u e miss r
  obtain ⟨w,hw,b⟩ := h.2 u e miss r.left
  have la := le_peak (p:=rotatePoint r v)
    (xs:=ps.map (rotatePoint r)) (List.mem_map.mpr ⟨v,hv,rfl⟩)
  have lb := le_depth (p:=rotatePoint r w)
    (xs:=ps.map (rotatePoint r)) (List.mem_map.mpr ⟨w,hw,rfl⟩)
  have rot (z : Point) : (rotatePoint r.left z).1= -(rotatePoint r z).2 := by
    cases r <;> simp [rotatePoint,Direction.left]
  rw [rot,rot] at b
  rw [eq] at a b
  omega

#print axioms bordered
#print axioms Shell.extent
#print axioms Shell.side
end LangtonsAnt.Pigment.Seal
