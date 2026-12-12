import WideFastBottom

namespace LangtonsAnt.RankPorts.ChartWork
open Packed

structure Spec where
  options : Cursor → Branches
  jump : Cursor → Lane × Lane → Option Cursor
  admit : Cursor → Bool

def Spec.check (q : Spec) (next : Cursor→Bool) (c : Cursor) (z : Lane × Lane) : Bool :=
  match q.jump c z with
  | none => true
  | some d => q.admit d && next d

def Spec.verify (q : Spec) : Nat → Cursor → Bool
  | 0, _ => false
  | n+1,c => (q.options c).all (q.check (q.verify n) c)

def chart (t : Atlas) : Spec :=
  ⟨WideChart.options,fun c z =>
    (Bulk.guardedClose (raw (two z.1 z.2))).map (WideChart.topQuery.advance c z),
    fun b => marked t true b.depth b.even b.oddCost (shape b.front)⟩

def bottom (t : Atlas) : Spec :=
  ⟨WideFastBottom.options t,fun c z =>
    (Bulk.guardedClose (raw (two z.1 z.2))).map (WideFastBottom.bottom.advance c z),
    fun _ => true⟩

theorem chart_eq (t : Atlas) (n : Nat) (c : Cursor) :
    (chart t).verify n c=WideChart.verify t n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Spec.verify,WideChart.verify]
    refine List.all_congr rfl ?_
    intro z
    cases he : Bulk.guardedClose (raw (two z.1 z.2)) with
    | none => simp [Spec.check,chart,WideChart.check,he]
    | some m =>
      simp only [Spec.check,chart,WideChart.check,he,Option.map_some]
      let k := WideChart.topQuery.advance c z m
      change (marked t true k.depth k.even k.oddCost (shape k.front) &&
        (chart t).verify n k) = (marked t true k.depth k.even k.oddCost (shape k.front) &&
        WideChart.verify t n k)
      rw [ih]

theorem bottom_eq (t : Atlas) (n : Nat) (c : Cursor) :
    (bottom t).verify n c=WideFastBottom.verify t n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Spec.verify,WideFastBottom.verify]
    refine List.all_congr rfl ?_
    intro z
    cases he : Bulk.guardedClose (raw (two z.1 z.2)) with
    | none => simp [Spec.check,bottom,WideFastBottom.check,he]
    | some m =>
      simp only [Spec.check,bottom,WideFastBottom.check,he,Option.map_some]
      change (bottom t).verify n (WideFastBottom.bottom.advance c z m) =
        WideFastBottom.verify t n (WideFastBottom.bottom.advance c z m)
      exact ih _

structure Work where
  q : Spec
  fuel : Nat
  cursor : Cursor
  xs : Branches

def Work.good (g : Work) : Prop :=
  g.xs.all (g.q.check (g.q.verify g.fuel) g.cursor)=true

instance (g : Work) : Decidable g.good :=
  inferInstanceAs (Decidable (_=true))

def Work.root (q : Spec) (fuel : Nat) (c : Cursor := start) : Work :=
  ⟨q,fuel,c,q.options c⟩

def Work.take (g : Work) (n : Nat) : Work := {g with xs := g.xs.take n}
def Work.drop (g : Work) (n : Nat) : Work := {g with xs := g.xs.drop n}

def Work.next (g : Work) : Cursor :=
  (g.q.jump g.cursor (pick g.xs 0 ([],[]))).getD g.cursor

def Work.step (g : Work) : Work := Work.root g.q (g.fuel-1) g.next

def Work.singleOK (g : Work) : Bool := g.xs.length == 1 && g.q.admit g.next

theorem Work.join {g : Work} (n : Nat) (hl : (g.take n).good) (hr : (g.drop n).good) : g.good :=
  divide n hl hr

theorem Work.accept {q : Spec} {c : Cursor} {fuel : Nat}
    (h : (Work.root q fuel c).good) : q.verify (fuel+1) c=true := h

theorem Work.dive {g : Work} (hf : 0<g.fuel)
    (hs : g.singleOK=true) (hy : g.step.good) : g.good := by
  obtain ⟨hsize,has⟩ := Bool.and_eq_true_iff.mp hs
  have he := accept hy
  have he' : g.fuel-1+1=g.fuel := by omega
  change g.q.verify (g.fuel-1+1) g.next=true at he
  rw [he'] at he
  cases g with
  | mk q f c xs =>
    obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp (eq_of_beq hsize)
    change (Spec.check q (q.verify f) c z && true)=true
    change q.admit ((q.jump c z).getD c)=true at has
    change q.verify f ((q.jump c z).getD c)=true at he
    simp only [Bool.and_true,Spec.check]
    cases hq : q.jump c z with
    | none => rfl
    | some v =>
      simp only [hq,Option.getD_some] at has he
      change (q.admit v && q.verify f v)=true
      simp only [has,he,Bool.and_self]

#print axioms chart_eq
#print axioms bottom_eq
#print axioms Work.dive

end LangtonsAnt.RankPorts.ChartWork
