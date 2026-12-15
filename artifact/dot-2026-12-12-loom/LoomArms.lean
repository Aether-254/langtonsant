import LoomGate

/-!
# Nested separation on both adjacent pairs
-/
namespace LangtonsAnt.Pigment.Loom
open Quill Quilt Orchid
set_option maxHeartbeats 1500000
variable {xs ys zs : List Bool} {b c : Bool}

theorem snoc_iff (e : xs.length=ys.length) :
    Fits (xs++[b]) (ys++[c]) ↔ Fits xs ys ∧ (b=true → c=true) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [Fits]
    | cons => contradiction
  | cons u xs ih =>
    cases ys with
    | nil => contradiction
    | cons v ys =>
      rw [List.cons_append,List.cons_append,Fits,Fits,ih (by simpa using e),and_assoc]

theorem from_right {P : List Bool → List Bool → Prop}
    (base : P [] []) (step : ∀ x y : List Bool, ∀ b c : Bool,
      x.length=y.length → P x y → P (x++[b]) (y++[c]))
    (e : xs.length=ys.length) : P xs ys := by
  have h (u v : List Bool) (l : u.length=v.length) : P u.reverse v.reverse := by
    induction u generalizing v with
    | nil => cases v <;> first | exact base | contradiction
    | cons s u ih =>
      cases v with
      | nil => contradiction
      | cons t v =>
        rw [List.reverse_cons,List.reverse_cons]
        have r : u.length=v.length := by simpa using l
        exact step _ _ s t (by simp [r]) (ih _ r)
  simpa using h xs.reverse ys.reverse (by simp [e])

theorem ground (x y : Int) (h : Fits xs ys) :
    Segment (x,y) .east (lowPair xs ys) (x,y+2) .west (RightZone x y) := by
  induction xs generalizing ys x with
  | nil =>
    cases ys with
    | nil => exact eastern _ _
    | cons => contradiction
  | cons b xs ih =>
    cases ys with
    | nil => contradiction
    | cons c ys =>
      rw [Fits] at h
      rw [low_nest]
      have t := inverse (x+4) (y+2) c
      rw [show x+4-4=x by omega] at t
      have inner := ih (x+4) h.2
      have v : Segment (x+4,y) .east (lowPair xs ys++reply c) (x,y+2) .west
          (fun p => RightZone (x+4) y p ∨ Middle (x+4) (y+2) c p) := by
        apply inner.link t
        · cases c <;> simp [RightZone,Middle] <;> intros <;> omega
        · exact fun _ r => .inl r
        exact fun _ r => .inr r
      apply (bottom x y b).link v
      · intro p a q
        have u := h.1
        cases b <;> cases c <;> simp [Base,RightZone,Middle] at a q u <;> omega
      · exact fun _ a => a.1
      unfold RightZone Middle;intros;omega

theorem roof_step (x y : Int) (h : b=true → c=true)
    (v : Segment (x-4,y) .west (topPair ys zs) (x-4,y+2) .east (LeftZone (x-4) y)) :
    Segment (x,y) .west (topPair (ys++[b]) (zs++[c])) (x,y+2) .east
      (LeftZone x y) := by
  have t := last (x-4) (y+2) c
  rw [show x-4+4=x by omega] at t
  have u : Segment (x-4,y) .west (topPair ys zs++crest c) (x,y+2) .east
      (fun p => LeftZone (x-4) y p ∨ Top (x-4) (y+2) c p) := by
    apply v.link t
    · unfold LeftZone Top;intros;omega
    · exact fun _ r => .inl r
    exact fun _ r => .inr r
  rw [top_nest]
  apply (inverse x y b).link u
  · intro p a q
    cases b <;> cases c <;> simp [LeftZone,Middle,Top] at a q h <;> omega
  · cases b <;> simp [Middle,LeftZone] <;> intros <;> omega
  unfold LeftZone Top;intros;omega

theorem roof (x y : Int) (h : Fits ys zs) :
    Segment (x,y) .west (topPair ys zs) (x,y+2) .east (LeftZone x y) := by
  refine from_right (P:=fun s t => ∀ x, Fits s t →
    Segment (x,y) .west (topPair s t) (x,y+2) .east (LeftZone x y)) ?_ ?_ (matched h) x h
  · intro a _
    have v := western a y
    have f : topPair [] []=across := by simp [topPair,middle,high]
    rw [f]
    exact ⟨v.simple,v.endPose,fun p m => (v.inside p m).1⟩
  intro s t u v e ih a k
  rw [snoc_iff e] at k
  exact roof_step a y k.2 (ih _ k.1)

#print axioms snoc_iff
#print axioms from_right
#print axioms ground
#print axioms roof
end LangtonsAnt.Pigment.Loom
