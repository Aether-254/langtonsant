import DockModel

/-!
# Attaching a template to a record exit

In the rotated exit coordinates, launch the template at (K+1,Y).
Only the initial black points in the template are appended.
-/
namespace LangtonsAnt.Pigment.Dock
open Ledger Palette Graft
set_option maxHeartbeats 800000
variable {f u : FiniteState} {K t : Nat} {r : Direction} {Y : Int} {p q : Point}

def hub (K : Nat) (Y : Int) : Point := ((K:Int)+1,Y)

def send (K : Nat) (r : Direction) (Y : Int) (p : Point) : Point :=
  rotatePoint (inverseRotation r) (addPoint (hub K Y) p)

def patch (u : FiniteState) (K : Nat) (r : Direction) (Y : Int) :=
  u.black.map (send K r Y)

def attach (f u : FiniteState) (K : Nat) (r : Direction) (Y : Int) : FiniteState :=
  {f with black:=f.black++patch u K r Y}

theorem forward (K : Nat) (r : Direction) (Y : Int) (p : Point) :
    rotatePoint r (send K r Y p)=addPoint (hub K Y) p := inverse_rotatePoint r _

theorem recover (e : send K r Y p=send K r Y q) : p=q := by
  have v := congrArg (rotatePoint r) e
  rw [forward,forward] at v
  simpa using congrArg (fun a => subPoint a (hub K Y)) v

theorem present : send K r Y p∈patch u K r Y ↔ p∈u.black := by
  constructor
  · intro m
    obtain ⟨q,b,e⟩ := List.mem_map.mp m
    exact recover e ▸ b
  exact fun m => List.mem_map.mpr ⟨_,m,rfl⟩

theorem far (K : Nat) (r : Direction) (Y : Int) (m : 0≤p.1) :
    K<norm (send K r Y p) := by
  rw [←norm_rotate r,forward]
  simp only [norm,addPoint,hub]
  omega

theorem patch_size (u : FiniteState) (K : Nat) (r : Direction) (Y : Int) :
    (patch u K r Y).length=u.black.length := List.length_map _

theorem attach_size (f u : FiniteState) (K : Nat) (r : Direction) (Y : Int) :
    (attach f u K r Y).black.length=f.black.length+u.black.length := by
  rw [attach,List.length_append,patch_size]

theorem Template.patch_unique (a : Template u) (K : Nat) (r : Direction) (Y : Int) :
    (patch u K r Y).Nodup := by
  apply a.unique.map
  exact fun _ _ n e => n (recover e)

theorem Template.exterior (a : Template u) (h : p∈patch u K r Y) :
    K<norm p := by
  obtain ⟨q,b,rfl⟩ := List.mem_map.mp h
  exact far K r Y (a.ink b)

theorem Template.fresh (a : Template u) (old : radius f≤K)
    (h : p∈patch u K r Y) : p∉f.black :=
  fun b => Nat.not_lt_of_ge (in_box old b) (a.exterior h)

theorem Template.attached_unique (a : Template u) (old : radius f≤K) (d : f.black.Nodup)
    (r : Direction) (Y : Int) : (attach f u K r Y).black.Nodup := by
  refine List.nodup_append.mpr ⟨d,a.patch_unique ..,?_⟩
  exact fun _ b _ h e => a.fresh old h (e ▸ b)

theorem Template.interior (a : Template u) (r : Direction) (Y : Int) (f : FiniteState)
    (m : norm p≤K) : (attach f u K r Y).toState.board p=f.toState.board p := by
  apply decide_eq_decide.mpr
  rw [attach,List.mem_append]
  exact or_iff_left_of_imp fun b => (Nat.not_lt_of_ge m (a.exterior b)).elim

theorem Template.keep (a : Template u) (z : Exit f.toState K t r Y) :
    Match f (attach f u K r Y) t := by
  refine ⟨rfl,rfl,?_⟩
  apply (Fuse.cylinder (s:=(attach f u K r Y).toState) (t:=f.toState) rfl rfl).mpr
  exact fun i h => a.interior r Y f (z.past i h)

theorem Template.start (a : Template u) (old : radius f≤K) (z : Exit f.toState K t r Y)
    (m : 0≤p.1) :
    (run (attach f u K r Y).toState t).board (send K r Y p)=u.toState.board p := by
  have c := z.copied (a.keep z)
  have step : (K:Int)<(rotatePoint r (send K r Y p)).1 := by
    rw [forward];simp only [hub,addPoint];omega
  rw [board_unchanged_of_avoids _ _ _ (c.clear step)]
  apply decide_eq_decide.mpr
  rw [attach,List.mem_append,present]
  have b : send K r Y p∉f.black := fun j => Nat.not_lt_of_ge (in_box old j) (far K r Y m)
  simp [b]

#print axioms recover
#print axioms present
#print axioms far
#print axioms attach_size
#print axioms Template.patch_unique
#print axioms Template.exterior
#print axioms Template.attached_unique
#print axioms Template.keep
#print axioms Template.start
end LangtonsAnt.Pigment.Dock
