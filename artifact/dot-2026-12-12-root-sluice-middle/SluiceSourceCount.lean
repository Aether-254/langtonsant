import SluiceSources
import SluiceDiscount

/-!
# Counting distinct source-only rows

Use the black-black entrance to the ORCHID bridges. At odd
width 2k+1 with k>0 discard the final bit of each script. At
even width 2k+2 the script itself is the key: append one fresh
bit to justify openness. Each construction pays B(k).
-/

namespace LangtonsAnt.BlackCountBound.Sluice.TwoWay
open Bridge (gate trail)
open Pigment.Orchid (count language)

variable {k W : Nat} {x : List Bool}

theorem gate_size (k : Nat) : (gate true k).length=count true k := by
  rw [gate,List.length_map,Pigment.Orchid.size]

theorem full (hx : x∈gate true k) :
    x∈half (2*k+2) true ∧ shade (start x)=true := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have hg := (Pigment.Orchid.balance hy).2 false
  obtain ⟨p,d,hp⟩ := Bridge.collar (b:=true) hg
  have hl := (Pigment.Orchid.valid hy).1
  have ht : trail true (y++[false])=(trail true y)++[false] := rfl
  rw [ht] at hp
  have hh := Bridge.carrier (W:=2*k+2) (by omega)
    (by simp [trail,hl]) rfl hp
  rw [List.dropLast_concat] at hh
  exact ⟨hh,by rw [start_shape hh];rfl⟩

theorem cropped (hk : 0<k) (hx : x∈gate true k) :
    x.dropLast∈half (2*k+1) true ∧ shade (start x.dropLast)=true := by
  obtain ⟨hl,hb,_,p,d,hs⟩ := Bridge.toll hk hx
  have hh := Bridge.carrier (W:=2*k+1) (by omega) hl hb hs
  refine ⟨hh,?_⟩
  rw [start_shape hh]
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have hn : y≠[] := by
    have := (Pigment.Orchid.valid hy).1
    intro h;rw [h,List.length_nil] at this;omega
  rw [trail,List.dropLast_cons_cons,List.dropLast_cons_of_ne_nil hn]
  rfl

theorem pruned (hk : 0<k) : ((gate true k).map List.dropLast).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (Bridge.gate_unique true k)
  intro x y hx hy hn he
  obtain ⟨_,ha,hb,_⟩ := Bridge.toll hk hx
  obtain ⟨_,hd,hf,_⟩ := Bridge.toll hk hy
  exact hn (Bridge.restore (by intro hh;subst x;contradiction)
    (by intro hh;subst y;contradiction)
    (hb.trans ((congrArg (Bridge.price k) he).trans hf.symm)) he)

theorem odd (hk : 0<k) : count true k ≤ (margin (2*k+1)).length := by
  have ht := many (W:=2*k+1) (by omega) (pruned hk)
    (by intro x hx;obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx;exact cropped hk hy)
  rwa [List.length_map,gate_size] at ht

theorem even (k : Nat) : count true k ≤ (margin (2*k+2)).length := by
  rw [←gate_size]
  exact many (by omega) (Bridge.gate_unique _ _) (fun _ h => full h)

theorem first : 1 ≤ (margin 1).length := by
  have hh := Bridge.carrier (x:=[true,false]) (Nat.zero_lt_succ 0) rfl rfl
    (p:=(-1,0)) (d:=.south) (by decide)
  exact List.length_pos_of_mem (source (Nat.zero_lt_succ 0) hh (by rw [start_shape hh];rfl))

theorem guarantee (hW : 0<W) : count true ((W-1)/2) ≤ (margin W).length := by
  by_cases h : W=1
  · rw [h,show (1-1)/2=0 by rfl,(Pigment.Orchid.small _).1]
    exact first
  obtain ⟨k,hk,he⟩ : ∃ k, (W-1)/2=k ∧ (W=2*k+1 ∨ W=2*k+2) :=
    ⟨(W-1)/2,rfl,by omega⟩
  rw [hk]
  rcases he with rfl|rfl
  · exact odd (by omega)
  · exact even _

end LangtonsAnt.BlackCountBound.Sluice.TwoWay
