import Crest138Near

namespace LangtonsAnt.RankPorts.Vault.Short138.Full14
open Packed
open Triad (Branch Branches)

structure Work where
  fuel : Nat
  cursor : Triad.Cursor
  xs : Branches

def Work.good (g : Work) : Prop :=
  g.xs.all (check (verify g.fuel) g.cursor)=true

instance (g : Work) : Decidable g.good :=
  inferInstanceAs (Decidable (_=true))

def Work.root (fuel : Nat) (c : Triad.Cursor := Triad.start) : Work :=
  ⟨fuel,c,options c⟩

def Work.take (g : Work) (n : Nat) : Work := {g with xs := g.xs.take n}
def Work.drop (g : Work) (n : Nat) : Work := {g with xs := g.xs.drop n}

def Work.step (g : Work) : Work :=
  let b := jump g.cursor (pick g.xs 0 ([],[],[]))
  Work.root (g.fuel-1) (b.getD Triad.start)

theorem Work.join {g : Work} (n : Nat) (hl : (g.take n).good) (hr : (g.drop n).good) : g.good :=
  Triad.divide n hl hr

theorem Work.accept {c : Triad.Cursor} {fuel : Nat}
    (h : (Work.root fuel c).good) : verify (fuel+1) c=true := h

theorem Work.dive {g : Work} (hf : 0<g.fuel) (hs : g.xs.length=1) (hy : g.step.good) : g.good := by
  obtain ⟨fuel,c,xs⟩ := g
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp hs
  change 0<fuel at hf
  change (check (verify fuel) c z && true) = true
  rw [Bool.and_true,check]
  cases hz : jump c z with
  | none => rfl
  | some b =>
    change (Work.root (fuel-1) ((jump c z).getD Triad.start)).good at hy
    have he : (Work.root (fuel-1) b).good := by
      simpa only [hz,Option.getD_some] using hy
    simpa only [show fuel-1+1=fuel by omega] using Work.accept he

def width14Work : Work := Work.root 11

#print axioms Work.dive
end LangtonsAnt.RankPorts.Vault.Short138.Full14
