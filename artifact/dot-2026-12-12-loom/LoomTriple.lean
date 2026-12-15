import LoomSimple
import LoomCross
import CalyxSquare
import OrchidSimple

/-!
# Characterization of three-arm read words by coordinatewise order
-/
namespace LangtonsAnt.Pigment.Loom
open Quill Quilt Orchid Calyx
set_option maxHeartbeats 1200000
variable {xs ys zs : List Bool}

theorem low_forbidden (h : Quilt.Fits xs ys) : ¬Real (lowPair (true::xs) (false::ys)) := by
  intro z
  have e : Real (([false,true,true,false,true]++(false::(bottomLoop xs ys++[false])))++
      [false,true]) := by
    simpa only [low_nest,head,reply,Quill.tile,bottomLoop,Bool.not_false,Bool.not_true,
      List.append_assoc,List.nil_append,List.cons_append] using z
  have v := no_circle (split_real (split_real e).1).2
  rw [circle,List.dropLast_concat,low_return h] at v
  simp at v

theorem high_forbidden (h : Quilt.Fits ys zs) : ¬Real (topPair (ys++[true]) (zs++[false])) := by
  intro z
  have e : Real (([false,true,true,false,false]++(true::(topLoop ys zs++[true])))++
      [true,false]) := by
    simpa only [top_nest,reply,crest,Quill.tile,topLoop,Bool.not_false,Bool.not_true,
      List.append_assoc,List.nil_append,List.cons_append] using z
  have v := no_circle (split_real (split_real e).1).2
  rw [circle,List.dropLast_concat,high_return h] at v
  simp at v

theorem lower_order (e : xs.length=ys.length) (h : Real (lowPair xs ys)) :
    Quilt.Fits xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | trivial | contradiction
  | cons b xs ih =>
    cases ys with
    | nil => contradiction
    | cons c ys =>
      have a := h
      rw [low_nest] at a
      have u := ih (by simpa using e) (split_real (split_real a).2).1
      rw [Quilt.Fits]
      refine ⟨?_,u⟩
      intro k
      subst b
      cases c
      · exact (low_forbidden u h).elim
      rfl

theorem upper_order (e : ys.length=zs.length) (h : Real (topPair ys zs)) :
    Quilt.Fits ys zs := by
  refine from_right (P:=fun x y => Real (topPair x y) → Quilt.Fits x y)
    (fun _ => trivial) ?_ e h
  intro x y b c r ih k
  have a := k
  rw [top_nest] at a
  have u := ih (split_real (split_real a).2).1
  rw [snoc_iff r]
  refine ⟨u,?_⟩
  intro f
  subst b
  cases c
  · exact (high_forbidden u k).elim
  rfl

theorem order (a : xs.length=ys.length) (b : ys.length=zs.length) :
    Real (triple xs ys zs) ↔ Quilt.Fits xs ys ∧ Quilt.Fits ys zs := by
  constructor
  · intro h
    have t : Real ((left xs++up)++topPair ys zs) := by
      simpa only [triple,topPair,lowPair,List.append_assoc] using h
    exact ⟨lower_order a (split_real h).1,upper_order b (split_real t).2⟩
  exact fun h => legal (clear h.1 h.2)

theorem price (a : Quilt.Fits xs ys) (b : Quilt.Fits ys zs) :
    Prism.span (triple xs ys zs)=24*xs.length+32 ∧
      Prism.dark (triple xs ys zs)=12*xs.length+16 := by
  have t := simple (clear a b)
  obtain ⟨l,c⟩ := full_size (matched a) (matched b)
  rwa [l,c] at t

theorem accepted (xs : List Bool) : Real (triple xs xs xs) :=
  (order rfl rfl).mpr ⟨refl _,refl _⟩

#print axioms low_forbidden
#print axioms high_forbidden
#print axioms lower_order
#print axioms upper_order
#print axioms order
#print axioms price
#print axioms accepted
end LangtonsAnt.Pigment.Loom
