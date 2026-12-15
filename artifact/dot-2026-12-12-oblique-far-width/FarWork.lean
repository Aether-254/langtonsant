import DelayScan

/-! Separate proof targets let the kernel workload be resumed between
small modules. The code generator supplies only a split tree. -/
namespace LangtonsAnt.RankPorts.Far
open Packed

structure Work where
  q : Delay.Query
  fuel : Nat
  cursor : Delay.Cursor
  xs : List Lane

def Work.good (g : Work) : Prop :=
  g.xs.all (g.q.check (g.q.verify g.fuel) g.cursor)=true

instance (g : Work) : Decidable g.good :=
  inferInstanceAs (Decidable (_=true))

def Work.root (q : Delay.Query) (fuel : Nat) (c : Delay.Cursor) : Work :=
  ⟨q,fuel,c,q.options fuel c⟩

def Work.take (g : Work) (n : Nat) : Work :=
  {g with xs := g.xs.take n}
def Work.drop (g : Work) (n : Nat) : Work :=
  {g with xs := g.xs.drop n}

def Work.step (g : Work) : Work :=
  Work.root g.q (g.fuel-1) (Delay.onlyNext g.q g.cursor g.xs)

theorem Work.join {g : Work} (n : Nat) (hl : (g.take n).good) (hr : (g.drop n).good) : g.good :=
  Delay.divide n hl hr

theorem Work.accept {q : Delay.Query} {c : Delay.Cursor} {fuel : Nat}
    (h : (Work.root q fuel c).good) : q.verify (fuel+1) c=true := h

theorem Work.dive {g : Work} (hf : 0<g.fuel)
    (hs : g.xs.length=1) (hy : g.step.good) : g.good := by
  have he := accept hy
  have he' : g.fuel-1+1=g.fuel := by omega
  change g.q.verify (g.fuel-1+1) (Delay.onlyNext g.q g.cursor g.xs)=true at he
  rw [he'] at he
  exact Delay.descend hs he

def southTopWork := Work.root ⟨134,true,true,3⟩ 15 (Delay.start 40)
def southBottomWork := Work.root ⟨134,false,true,3⟩ 17 (Delay.start 32)
def northBottomWork := Work.root ⟨134,false,false,3⟩ 17 (Delay.start 36)

end LangtonsAnt.RankPorts.Far
