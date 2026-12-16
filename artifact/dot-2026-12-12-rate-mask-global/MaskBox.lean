import MaskCopy

/-!
# Choosing the smallest seeded enclosure containing the origin and the retained ink
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks

open Span

def top (f : Point → Int) : List Point → Int
  | [] => 0
  | p::l => max (f p) (top f l)

def boxed (s : FiniteState) : View :=
  ⟨s.toState,-top (fun p => -p.1) s.black,top Prod.fst s.black,
    -top (fun p => -p.2) s.black,top Prod.snd s.black⟩

theorem top_le {f : Point → Int} {l : List Point} {b : Int} :
    top f l≤b ↔ 0≤b ∧ ∀ p∈l, f p≤b := by
  induction l with
  | nil => simp [top]
  | cons p l ih =>
    rw [top,Int.max_le,ih]
    constructor
    · rintro ⟨hp,hb,ht⟩
      refine ⟨hb,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hp
      exact ht z hz
    rintro ⟨hb,ht⟩
    exact ⟨ht p List.mem_cons_self,hb,fun z hz => ht z (List.mem_cons_of_mem _ hz)⟩

theorem boxed_legit (f : FiniteState) : (boxed f).Legit := by
  intro p hp
  have hm : p∈f.black := of_decide_eq_true hp
  have aux (g : Point → Int) : g p≤top g f.black :=
    (top_le.mp (Int.le_refl _)).2 p hm
  have h1 := aux (fun q => -q.1)
  have h2 := aux (fun q => -q.2)
  refine ⟨⟨?_,aux Prod.fst⟩,⟨?_,aux Prod.snd⟩⟩ <;> unfold boxed <;> dsimp only <;> omega

variable {v : View} {U : Nat} {f : FiniteState}

theorem ink_now (h : v.Legit) {p : Point} (hp : (run v.s U).board p=true) :
    (v.lo U≤p.1 ∧ p.1≤v.hi U) ∧ (v.yaw.lo U≤p.2 ∧ p.2≤v.yaw.hi U) := by
  have aux (a : View) (ha : a.Legit) (z : Point) (hz : (run a.s U).board z=true) :
      a.lo U≤z.1 ∧ z.1≤a.hi U :=
    support (s:=a.s) (a:=a.a) (b:=a.b) (fun q hq => (ha q hq).1) U z hz
  refine ⟨aux v h p hp,aux v.yaw (v.yaw_legit h) (rotatePoint .east p) ?_⟩
  change (run (rotateState .east v.s) U).board _=_
  rw [rotate_run]
  change (run v.s U).board (rotatePoint (inverseRotation .east) (rotatePoint .east p))=true
  rwa [rotatePoint_inverse]

theorem Copy.box (hc : Copy (run v.s U) f.toState) (hl : v.Legit) :
    v.lo U≤(boxed f).a+v.x U ∧ (boxed f).b+v.x U≤v.hi U ∧
    v.yaw.lo U≤(boxed f).c+v.yaw.x U ∧ (boxed f).d+v.yaw.x U≤v.yaw.hi U := by
  have hi (p : Point) (hp : p∈f.black) :
      (v.lo U≤v.x U+p.1 ∧ v.x U+p.1≤v.hi U) ∧
      (v.yaw.lo U≤v.yaw.x U+p.2 ∧ v.yaw.x U+p.2≤v.yaw.hi U) := by
    rw [View.yaw_x]
    exact ink_now hl (hc.ink p (decide_eq_true hp))
  have he := v.head_in U
  have hw := v.yaw.head_in U
  have h1 : top (fun p => -p.1) f.black≤v.x U-v.lo U :=
    top_le.mpr ⟨by omega,fun p hp => by have := hi p hp;omega⟩
  have h2 : top Prod.fst f.black≤v.hi U-v.x U :=
    top_le.mpr ⟨by omega,fun p hp => by have := hi p hp;omega⟩
  have h3 : top (fun p => -p.2) f.black≤v.yaw.x U-v.yaw.lo U :=
    top_le.mpr ⟨by omega,fun p hp => by have := hi p hp;omega⟩
  have h4 : top Prod.snd f.black≤v.yaw.hi U-v.yaw.x U :=
    top_le.mpr ⟨by omega,fun p hp => by have := hi p hp;omega⟩
  simp only [boxed]
  omega

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.top_le
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.boxed_legit
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.ink_now
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Copy.box
