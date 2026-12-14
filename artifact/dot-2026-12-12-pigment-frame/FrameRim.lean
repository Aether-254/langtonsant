import PigmentBoard

/-!
# The eighteen outermost rows and columns

A frame may contain extra true black points and arbitrary duplicates.
Every omitted black point must have a displayed point at least 18
farther out in each of the four coordinate directions. The four
witnesses need not be the same point. This condition is translation
invariant and means exactly that all the black points in the frame
of thickness 18 of the black bounding rectangle have been retained.
-/
namespace LangtonsAnt.Pigment.Frame
open Palette
set_option maxHeartbeats 0
variable {s : State} {t : FiniteState} {xs ps : List Point} {p : Point}

def Displays (b : Board) (ps : List Point) : Prop :=
  (∀ p∈ps, b p=true) ∧
    ∀ p, b p=true → p∉ps →
      ∀ r : Direction, ∃ q∈ps, (rotatePoint r p).1+18≤(rotatePoint r q).1

def rim (r : Direction) (xs : List Point) : Int :=
  match xs with
  | [] => 0
  | p::l => tip ⟨l.map (rotatePoint r),rotatePoint r p,.north⟩

theorem le_rim (r : Direction) (h : p∈xs) : (rotatePoint r p).1≤rim r xs := by
  cases xs with
  | nil => contradiction
  | cons q l =>
    apply tip_le (s:=⟨l.map (rotatePoint r),rotatePoint r q,.north⟩)
    simp only [points,List.mem_cons,List.mem_map]
    rcases List.mem_cons.mp h with e|e
    · exact Or.inl (by rw [e])
    exact Or.inr ⟨p,e,rfl⟩

theorem rim_attained (r : Direction) (h : p∈xs) :
    ∃ q∈xs, (rotatePoint r q).1=rim r xs := by
  cases xs with
  | nil => contradiction
  | cons q l =>
    obtain ⟨u,mem,e⟩ := tip_attained ⟨l.map (rotatePoint r),rotatePoint r q,.north⟩
    rcases List.mem_cons.mp mem with f|f
    · subst u
      exact ⟨q,by simp,e⟩
    obtain ⟨v,g,rfl⟩ := List.mem_map.mp f
    exact ⟨v,List.mem_cons_of_mem _ g,e⟩

def crop (xs : List Point) : List Point :=
  let x := rim .north xs
  let y := rim .east xs
  let z := rim .south xs
  let w := rim .west xs
  xs.filter fun p => decide (x<p.1+18 ∨ y<p.2+18 ∨ z< -p.1+18 ∨ w< -p.2+18)

theorem mem_crop : p∈crop xs ↔ p∈xs ∧ ∃ r, rim r xs<(rotatePoint r p).1+18 := by
  simp only [crop,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨h,a|a|a|a⟩
    · exact ⟨h,.north,a⟩
    · exact ⟨h,.east,a⟩
    · exact ⟨h,.south,a⟩
    exact ⟨h,.west,a⟩
  rintro ⟨h,r,e⟩
  refine ⟨h,?_⟩
  cases r <;> simp only [rotatePoint] at e <;> omega

theorem cropped {b : Board} (h : Lists b xs) : Displays b (crop xs) := by
  refine ⟨fun p hp => (h p).mpr (mem_crop.mp hp).1,?_⟩
  intro p hp out r
  have mem := (h p).mp hp
  obtain ⟨q,hq,e⟩ := rim_attained r mem
  have le : (rotatePoint r p).1+18≤rim r xs := by
    apply Int.le_of_not_gt
    intro a
    exact out (mem_crop.mpr ⟨mem,r,a⟩)
  exact ⟨q,mem_crop.mpr ⟨hq,r,by omega⟩,by omega⟩

theorem Displays.extent (h : Displays s.board ps) (l : Lists s.board xs) :
    Pigment.extent ps=Pigment.extent xs := by
  apply Nat.le_antisymm
  · exact extent_mono (fun p hp => (l p).mp (h.1 p hp))
  apply radius_le
  intro p hp
  rcases List.mem_cons.mp hp with eq|mem
  · rw [eq];simp [proxy,norm]
  by_cases e : p∈ps
  · exact within e
  have bound (r : Direction) : (rotatePoint r p).1+18≤Pigment.extent ps := by
    obtain ⟨u,hu,a⟩ := h.2 p ((l p).mpr mem) e r
    have z := within hu
    rw [←norm_rotate r u] at z
    unfold norm at z
    omega
  have a := bound .north
  have b := bound .east
  have c := bound .south
  have d := bound .west
  simp only [rotatePoint] at a b c d
  unfold norm
  omega

/-- Maxima with an origin fallback, used only by the numeric test.
When it accepts, both are at least 23, so the fallback is inactive. -/
def peak (xs : List Point) : Int := tip (proxy xs)
def depth (xs : List Point) : Int := peak (xs.map (rotatePoint .west))

theorem le_peak (h : p∈xs) : p.1≤peak xs :=
  tip_le (s:=proxy xs) (List.mem_cons_of_mem _ h)

theorem le_depth (h : p∈xs) : -p.2≤depth xs :=
  le_peak (p:=rotatePoint .west p) (List.mem_map.mpr ⟨p,h,rfl⟩)

structure Corner (t : FiniteState) (ps : List Point) : Prop where
  sub : ps⊆t.black
  hidden : ∀ p∈t.black, p∉ps → p.1≤peak ps-18 ∧ -p.2≤depth ps-18

theorem Displays.corner (h : Displays t.toState.board ps) (r : Direction) :
    Corner (t.rotate r) (ps.map (rotatePoint r)) := by
  constructor
  · intro p hp
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
    have e : u∈t.black := by simpa [FiniteState.toState] using h.1 u hu
    exact List.mem_map.mpr ⟨u,e,rfl⟩
  intro p hp off
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  have e : t.toState.board u=true := by simp [FiniteState.toState,hu]
  have miss : u∉ps := fun k => off (List.mem_map.mpr ⟨u,k,rfl⟩)
  obtain ⟨v,hv,a⟩ := h.2 u e miss r
  obtain ⟨w,hw,b⟩ := h.2 u e miss r.left
  have la := le_peak (p:=rotatePoint r v)
    (xs:=ps.map (rotatePoint r)) (List.mem_map.mpr ⟨v,hv,rfl⟩)
  have lb := le_depth (p:=rotatePoint r w)
    (xs:=ps.map (rotatePoint r)) (List.mem_map.mpr ⟨w,hw,rfl⟩)
  have rot (z : Point) : (rotatePoint r.left z).1= -(rotatePoint r z).2 := by
    cases r <;> simp [rotatePoint,Direction.left]
  rw [rot,rot] at b
  omega

#print axioms cropped
#print axioms Displays.extent
#print axioms Displays.corner
end LangtonsAnt.Pigment.Frame
