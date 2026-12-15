import DockTransfer
import GraftLimit

/-!
# Quantified extension and minimum-price consequences of any template
-/
namespace LangtonsAnt.Pigment.Dock
open Ledger Palette Graft Strata Chronicle
set_option maxHeartbeats 850000
variable {f g u : FiniteState} {C D K N M R t : Nat} {r : Direction} {Y : Int} {x : Stream}

structure Extension (f g : FiniteState) (N R C : Nat) : Prop where
  cells : ∃ ps : List Point, g.black=f.black++ps ∧ ps.length=C ∧ ps.Nodup ∧
    ∀ p∈ps, p∉f.black ∧ R<norm p ∧ ∃ k≥N, (run g.toState k).pos=p
  cost : g.black.length=f.black.length+C
  unique : f.black.Nodup → g.black.Nodup
  same : Match f g N
  road : EventuallyStandard g.toState

theorem Template.ext (a : Template u) (old : radius f≤K) (z : Exit f.toState K t r Y)
    (n : N≤t) (b : R≤K) : Extension f (attach f u K r Y) N R u.black.length := by
  have p := a.keep z
  refine ⟨⟨patch u K r Y,rfl,patch_size ..,a.patch_unique ..,?_⟩,
    attach_size ..,fun d => a.attached_unique old d _ _,⟨rfl,rfl,shorten p.reads n⟩,
    a.road old z⟩
  intro x h
  refine ⟨a.fresh old h,Nat.lt_of_le_of_lt b (a.exterior h),?_⟩
  obtain ⟨q,v,rfl⟩ := List.mem_map.mp h
  obtain ⟨k,e⟩ := a.active q v
  exact ⟨t+k,by omega,by rw [(a.pose old z k).1,e]⟩

theorem Template.distant (a : Template u) (f : FiniteState) (N R : Nat) :
    ∃ g, Extension f g N R u.black.length := by
  obtain ⟨t,l,r,Y,p⟩ := Graft.prepared f N R
  exact ⟨_,a.ext p.enough p.original (by omega) (by unfold radiusFor;omega)⟩

theorem Extension.covers (p : Extension f g N R C) (prior : Covered f M) (a : M≤N) :
    ∃ n, Covered g n := by
  obtain ⟨ps,e,_,_,v⟩ := p.cells
  apply together
  intro q h
  rw [e] at h
  rcases List.mem_append.mp h with w|w
  · obtain ⟨k,l,x⟩ := prior q w
    exact ⟨k,(p.same.pose (by omega : k≤N)).1.trans x⟩
  obtain ⟨k,_,r⟩ := (v q w).2.2
  exact ⟨k,r⟩

theorem Extension.minimal (p : Extension f g N R C) (prior : Covered f M) (a : M≤N)
    (base : frame f) (d : f.black.Nodup) :
    Good (Minimal (f.black.length+C)) (trace g) := by
  obtain ⟨n,b⟩ := p.covers prior a
  have z : frame g := ⟨p.same.pos.trans base.1,p.same.dir.trans base.2⟩
  rw [←p.cost]
  exact ⟨visible_min z (p.unique d) b,standard_trace.mpr p.road⟩

theorem Template.price (a : Template u) (h : Local x N C) :
    ∃ y, Good (Minimal (C+u.black.length)) y ∧ Near y x N := by
  obtain ⟨y,m,q⟩ := neighboring h
  obtain ⟨f,b,d,e,rfl,j,p⟩ := min_present m
  obtain ⟨g,r⟩ := a.distant f (N+j) 0
  rw [←e]
  exact ⟨_,r.minimal p (by omega) b d,
    Near.trans (y:=trace f) (shorten r.same.reads (by omega)) q⟩

theorem Template.any_price (a : Template u) (h : Physical x)
    (l : Strata.price x N+u.black.length≤D) :
    ∃ y, Good (Minimal D) y ∧ Near y x N := by
  have v := a.price (words (N:=N) (C:=D-u.black.length) h (by omega))
  rwa [Nat.sub_add_cancel (by omega : u.black.length≤D)] at v

theorem Template.accumulation (a : Template u) (p : Cap C x) (l : C+u.black.length≤D)
    (b : C<D) : derive (Good (Minimal D)) x := by
  intro n
  have h : Physical x := by
    obtain ⟨f,_,e⟩ := p
    exact ⟨f.toState,e⟩
  have c := (by_prefix.mp p n).realize.2.1
  obtain ⟨y,q,v⟩ := a.any_price (N:=n) (D:=D) h (by omega)
  exact ⟨y,q,v,fun e => q.1.2 C b (e.symm ▸ p)⟩

#print axioms Template.ext
#print axioms Template.distant
#print axioms Extension.covers
#print axioms Extension.minimal
#print axioms Template.price
#print axioms Template.any_price
#print axioms Template.accumulation
end LangtonsAnt.Pigment.Dock
