import TriadCodes

/-! Separate proof targets let the kernel workload be resumed between
small modules. The code generator supplies only a split tree. -/
namespace LangtonsAnt.RankPorts.Triad
open Packed

structure Work where
  q : Query
  fuel : Nat
  cursor : Cursor
  xs : Branches

def Work.good (g : Work) : Prop :=
  g.xs.all (g.q.check (g.q.verify g.fuel) g.cursor)=true

instance (g : Work) : Decidable g.good :=
  inferInstanceAs (Decidable (_=true))

def Work.root (q : Query) (fuel : Nat) (c : Cursor := start) : Work :=
  ⟨q,fuel,c,q.options c⟩

def Work.take (g : Work) (n : Nat) : Work :=
  {g with xs := g.xs.take n}
def Work.drop (g : Work) (n : Nat) : Work :=
  {g with xs := g.xs.drop n}

def Work.step (g : Work) : Work :=
  Work.root g.q (g.fuel-1) (onlyNext g.q g.cursor g.xs)

theorem Work.join {g : Work} (n : Nat) (hl : (g.take n).good) (hr : (g.drop n).good) : g.good :=
  divide n hl hr

theorem Work.accept {q : Query} {c : Cursor} {fuel : Nat}
    (h : (Work.root q fuel c).good) : q.verify (fuel+1) c=true := h

theorem Work.dive {g : Work} (hf : 0<g.fuel)
    (hs : singleOK g.q g.cursor g.xs=true) (hy : g.step.good) : g.good := by
  have he := accept hy
  have he' : g.fuel-1+1=g.fuel := by omega
  change g.q.verify (g.fuel-1+1) (onlyNext g.q g.cursor g.xs)=true at he
  rw [he'] at he
  exact descend hs he

def topWork := Work.root ⟨chart,true⟩ 6
def bottomWork := Work.root ⟨chart,false⟩ 12

end LangtonsAnt.RankPorts.Triad
