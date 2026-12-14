import TwinBudget
import ChartWork

/-!
# Paired-wall rejection with a fixed local horizon

A search is parameterised by the side, number of cuts and putative
upper bound on the charge. This does not bound the physical period.
-/
namespace LangtonsAnt.RankPorts.TwinWall
open Packed ChartWork

structure Probe where
  side : Bool
  depth : Nat
  cap : Nat

namespace Probe
variable (q : Probe)

abbrev query := WideSight.Query.mk q.side true

def room (c : Cursor) := q.cap - (c.even + c.oddCost) - gap (c.depth+1) q.depth

def pool (c : Cursor) (b : Bool) :=
  choose c.front (odd c.depth) (q.room c) b

def allow (c : Cursor) (x y : Nat) : Bool :=
  let j := c.charge x y
  0 < j && j ≤ q.room c && (c.depth != 0 || x ≤ y) &&
    c.even + c.oddCost + j +
      reserve (c.depth+1) q.depth (nextShape c.front x y (odd c.depth)) ≤ q.cap

def options (c : Cursor) : Branches :=
  let rs := buckets (q.pool c true)
  (buckets (q.pool c false)).flatMap fun a =>
    rs.flatMap fun b =>
      if q.allow c a.1 b.1 then a.2.flatMap (fun x => b.2.map (x, ·)) else []

theorem mem_options {c : Cursor} {a b : Lane} (ha : a ∈ q.pool c false)
    (hb : b ∈ q.pool c true) (hu : q.allow c a.length b.length=true) :
    (a,b) ∈ q.options c := by
  obtain ⟨x,hx,ex,ax⟩ := WideChart.bucket_mem ha
  obtain ⟨y,hy,ey,by'⟩ := WideChart.bucket_mem hb
  apply List.mem_flatMap.mpr
  refine ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,?_⟩⟩
  simp only [ex,ey,hu,↓reduceIte]
  exact List.mem_flatMap.mpr ⟨a,ax,List.mem_map_of_mem by'⟩

def spec : Spec :=
  ⟨q.options,fun c z =>
    (Bulk.guardedClose (raw (two z.1 z.2))).map (q.query.advance c z), fun _ => true⟩

def work := Work.root q.spec (q.depth-1)

end Probe

def upper : Probe := ⟨true,9,31⟩
def lower : Probe := ⟨false,9,36⟩
def upperWork := upper.work
def lowerWork := lower.work

end LangtonsAnt.RankPorts.TwinWall
