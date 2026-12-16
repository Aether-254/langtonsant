import QuayPose

/-!
# A maximal stationary part of the added support

Require these same finitely many points in realizations agreeing
for arbitrarily long prefixes. Maximality is in size, not a
choice of a single limiting full board. Each stationary new point
must have been invisible throughout the original trajectory.
-/
namespace LangtonsAnt.Pigment.Quay
open Strata Ledger
set_option maxHeartbeats 810000
variable {f g : FiniteState} {ps : List Point} {p : Point} {c n : Nat}

def stock (f : FiniteState) (ps : List Point) : FiniteState :=
  {f with black:=f.black++ps}

structure Fits (f : FiniteState) (c : Nat) (ps : List Point) (n : Nat)
    (g : FiniteState) : Prop where
  live : Live g
  num : g.black.length=c
  same : Match f g n
  road : EventuallyStandard g.toState
  contains : f.black++ps⊆g.black

structure Permanent (f : FiniteState) (c : Nat) (ps : List Point) : Prop where
  distinct : (f.black++ps).Nodup
  choose : ∀ n, ∃ g, Fits f c ps n g

structure Maximal (f : FiniteState) (c : Nat) (ps : List Point) extends Permanent f c ps where
  stop : ∀ p, p∉f.black++ps → ¬Permanent f c (p::ps)

theorem begin_empty (h : Live f) (b : Tide.crest (trace f)≤c) : Permanent f c [] := by
  have u := (Tide.limit h.min).mpr b
  rw [←(Buoy.closures c).1] at u
  obtain ⟨j,w⟩ := h.read
  refine ⟨by simpa using h.unique,?_⟩
  intro n
  obtain ⟨x,d,a⟩ := u (n+j)
  obtain ⟨g,l,e,r,p,v⟩ := realize d.1 f
  rw [←r] at a d
  have m : Match f g (n+j) := ⟨p,v,a⟩
  refine ⟨g,l,e,⟨p,v,shorten m.reads (by omega)⟩,standard_trace.mp d.2,?_⟩
  rw [List.append_nil]
  exact includes m (w.mono (by omega))

theorem Permanent.bound (h : Permanent f c ps) : f.black.length+ps.length≤c := by
  obtain ⟨g,u⟩ := h.choose 0
  have t := h.distinct.length_le_of_subset u.contains
  rwa [List.length_append,u.num] at t

theorem Permanent.new (h : Permanent f c ps) (b : p∈ps) : p∉f.black :=
  fun a => (List.nodup_append.mp h.distinct).2.2 _ a _ b rfl

theorem Permanent.hidden (h : Permanent f c ps) (b : p∈ps) :
    Reserve.Unseen f.toState p := by
  intro i e
  obtain ⟨g,u⟩ := h.choose (i+1)
  have a := sees u.same i (Nat.lt_succ_self _)
  rw [e] at a
  exact h.new b (a.mp (u.contains (List.mem_append_right _ b)))

theorem Permanent.original (h : Permanent f c ps) : trace (stock f ps)=trace f := by
  apply (Reserve.agrees (g:=stock f ps) (f:=f) rfl rfl).mpr
  intro i
  rw [stock,List.mem_append]
  exact or_iff_left_of_imp fun u => (h.hidden u i rfl).elim

theorem extra (d : (f.black++ps).Nodup) (e : p∉f.black++ps) :
    (f.black++p::ps).Nodup := by
  obtain ⟨x,y,z⟩ := List.nodup_append.mp d
  have a : p∉ps := fun u => e (List.mem_append_right _ u)
  refine List.nodup_append.mpr ⟨x,List.nodup_cons.mpr ⟨a,y⟩,?_⟩
  intro q m r v w
  rcases List.mem_cons.mp v with rfl|b
  · exact e (List.mem_append_left _ (w ▸ m))
  exact z _ m _ b w

theorem maximal (t : Permanent f c []) : ∃ ps, Maximal f c ps := by
  let slack (k : Nat) := ∃ ps, Permanent f c ps ∧ ps.length+k=c
  obtain ⟨k,⟨ps,h,v⟩,l⟩ := exists_first_nat slack ⟨c,[],t,by simp⟩
  refine ⟨ps,h,?_⟩
  intro p _ a
  have b := a.bound
  rw [List.length_cons] at b
  exact l (k-1) (by omega) ⟨p::ps,a,by rw [List.length_cons];omega⟩

#print axioms begin_empty
#print axioms Permanent.bound
#print axioms Permanent.hidden
#print axioms Permanent.original
#print axioms maximal
end LangtonsAnt.Pigment.Quay
