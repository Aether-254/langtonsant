import FarPadding

/-! # The retimed frontier is a model of the same local scanner -/
namespace LangtonsAnt.RankPorts.Far
open Delay (Buffer shift near dist)
namespace Padded

variable {w : Word} {v : Window w} {s : Bool} {H : Nat} (u : Padded v s H)

def f (d : Nat) := u.pad (v.layerAt s d)

def strip (d : Nat) := (v.strip s d).map (Event.retime (u.f d))

def front (d : Nat) : Buffer Int :=
  ⟨(v.front s d).short.map (u.f d), (v.front s d).long.map (u.f d),
   (v.front s d).one.map (u.f (d+1)), (v.front s d).two.map (u.f (d+2))⟩

theorem front_zero : u.front 0 = Delay.empty := by rw [front, v.front_zero]; rfl

theorem front_in (d : Nat) :
    (u.front d).incoming (Window.horiz w.q d) = port true true (u.strip d) := by
  rw [strip,port_retime,← v.front_in]
  simp only [front,Delay.Buffer.incoming]
  cases Window.horiz w.q d <;> rfl

theorem front_out (d : Nat) :
    (u.front d).outgoing (Window.horiz w.q d) = port true false (u.strip d) := by
  rw [strip,port_retime,← v.front_out]
  simp only [front,Delay.Buffer.outgoing]
  cases Window.horiz w.q d <;> rfl

theorem strip_small {d : Nat} {e : Event Int} (he : e ∈ v.strip s d) :
    Small (u.f d e.time) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  obtain ⟨hi,ht⟩ := w.ids_iff.mp hi
  rw [f,← ht]
  exact u.small hi

theorem legal (d : Nat) (hw : 36 ≤ v.span) (hd : d < 18) :
    Alternating (odd d) (u.strip d) ∧ Gapped (u.strip d) ∧
      ∀ e ∈ u.strip d, Small e.time := by
  obtain ⟨ha,hg,_⟩ := v.legal s d
  refine ⟨?_,?_,?_⟩
  · rw [alternating_iff] at ha ⊢
    intro k hk
    simp only [strip,List.getElem_map,Event.retime]
    exact ha k (by simpa [strip] using hk)
  · rw [Gapped,strip,List.pairwise_map]
    refine hg.imp_of_mem ?_
    intro e f he hf h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    obtain ⟨hi,hti⟩ := w.ids_iff.mp hi
    obtain ⟨hj,htj⟩ := w.ids_iff.mp hj
    exact u.mono hw hd hi hj hti htj h
  · intro e he
    obtain ⟨e',he',rfl⟩ := List.mem_map.mp he
    exact u.strip_small he'

theorem long_small (d : Nat) : ∀ t ∈ (u.front d).long, Small t := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  exact u.strip_small (List.mem_filter.mp he).1

theorem one_small (d : Nat) : ∀ t ∈ (u.front d).one, Small t := by
  rw [front,v.front_one]
  exact u.long_small (d+1)

theorem two_small (d : Nat) : ∀ t ∈ (u.front d).two, Small t := by
  rw [front,v.front_two]
  exact u.long_small (d+2)

private theorem through {d : Nat} (hd : d+3 < v.span) (k h a : Bool) :
    ((port false a (v.strip s d)).map (· + shift w.P s k h)).map
      (u.pad (near s (v.layerAt s d) k)) =
    ((port false a (v.strip s d)).map (u.f d)).map (· + shift H s k h) := by
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
  obtain ⟨hi,ht⟩ := w.ids_iff.mp hi
  rw [f,← ht]
  exact u.moved hd hi ht k h

theorem front_step {d : Nat} (hd : d+3 < v.span) :
    u.front (d+1) = Delay.transfer H s (Window.horiz w.q d) (u.strip d) (u.front d) := by
  have h₁ : u.f (d+1) = u.pad (near s (v.layerAt s d) true) := by rw [f,v.layer_step]; rfl
  have h₃ : u.f (d+1+2) = u.pad (near s (v.layerAt s d) false) := by
    rw [f,v.layer_step,v.layer_step,v.layer_step]
    congr 1
    simp [near,dist]
    omega
  rw [front,v.front_step,front,strip]
  simp only [Delay.transfer,port_retime]
  congr 1
  · rw [h₁]
    exact u.through hd true _ _
  · rw [h₃]
    exact u.through hd false _ _

theorem strip_long (d : Nat) :
    (u.front d).long.length + v.charge s d = (u.strip d).length := by
  simpa only [front,strip,List.length_map] using v.strip_long s d

theorem strip_short (d : Nat) :
    (u.front d).short.length + (u.front (d+1)).short.length = (u.strip d).length := by
  simpa only [front,strip,List.length_map] using v.strip_short s d

end Padded
end LangtonsAnt.RankPorts.Far
