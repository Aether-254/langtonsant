import FrameRim

/-!
# Orientation probes from partial lists

A point in the unreported region cannot affect the find operation:
its own abscissa is ineligible, and both stripes used to evaluate
any other eligible point are unchanged. This holds with duplicates
and with arbitrarily many omitted points.
-/
namespace LangtonsAnt.Pigment.Frame
open Palette BoardTrace
set_option maxHeartbeats 0
variable {s t : FiniteState} {xs ps : List Point} {p : Point} {R n : Nat}

theorem probe_cons (h : p.1≤(R:Int)) : probe R (p::ps)=probe R ps := by
  by_cases e : p∈insertAll ps []
  · simp only [probe,insertAll,ite_eq_left e]
  let qs := insertAll ps []
  let v := fun X => fold4 (-raw X qs)
  let w := fun X => fold4 (-raw X (p::qs))
  have same (X : Int) (hx : (R:Int)<X) : w X=v X := by
    have ne : p.1≠X := by omega
    simp [v,w,raw,delta,ne]
  have pred : probeAt R w=probeAt R v := by
    funext u
    by_cases hu : (R:Int)<u.1
    · simp only [probeAt,same _ hu,same (u.1+1) (by omega)]
    simp [probeAt,hu]
  have skip : ¬probeAt R v p := by
    simp [probeAt]
    omega
  simp only [probe,insertAll,ite_eq_right e]
  change (match (p::qs).find? (probeAt R w) with
    | none => none
    | some u => some (2*u.1-1+w u.1)) =
    (match qs.find? (probeAt R v) with
    | none => none
    | some u => some (2*u.1-1+v u.1))
  rw [pred,List.find?_cons_of_neg skip]
  cases he : qs.find? (probeAt R v) with
  | none => rfl
  | some u =>
    have k := List.find?_some he
    unfold probeAt at k
    simp only [same _ (of_decide_eq_true k).1]

theorem probe_append (h : ∀ p∈xs, p.1≤(R:Int)) :
    probe R (xs++ps)=probe R ps := by
  induction xs with
  | nil => rfl
  | cons u l ih =>
    rw [List.cons_append,probe_cons (h _ (by simp))]
    exact ih (fun p hp => h _ (List.mem_cons_of_mem _ hp))

theorem probe_partial (rel : run s.toState n=t.toState) (old : radius s≤R)
    (sub : ps⊆t.black) (hidden : ∀ p∈t.black, p∉ps → p.1≤(R:Int)) :
    probe R ps =
      if 2*((R:Int)+1)≤(middle t.toState).1 then some (middle t.toState).1 else none := by
  let ys := t.black.filter (fun p => decide (p∉ps))
  have listed : Lists t.toState.board (ys++ps) := by
    intro p
    simp only [ys,FiniteState.toState,List.mem_append,List.mem_filter,decide_eq_true_eq]
    by_cases e : p∈ps
    · exact ⟨fun _ => Or.inr e,fun _ => sub e⟩
    exact ⟨fun a => Or.inl ⟨a,e⟩,fun a => a.elim And.left (fun z => (e z).elim)⟩
  obtain ⟨u,eq,h⟩ := listed.as_state
  have k := probe_eq (rel.trans eq.symm) old
  rw [eq,h,probe_append] at k
  · exact k
  intro p hp
  obtain ⟨m,w⟩ := List.mem_filter.mp hp
  exact hidden p m (of_decide_eq_true w)

def east (ps : List Point) : Nat := (peak ps-18).toNat
def south (ps : List Point) : Nat := (depth ps-18).toNat

theorem Corner.east_probe (h : Corner t ps) (rel : run s.toState n=t.toState)
    (old : radius s≤east ps) :
    probe (east ps) ps =
      if 2*((east ps:Int)+1)≤(middle t.toState).1 then some (middle t.toState).1 else none := by
  apply probe_partial rel old h.sub
  intro p hp miss
  have k := (h.hidden p hp miss).1
  unfold east
  omega

theorem Corner.south_probe (h : Corner t ps) (rel : run s.toState n=t.toState)
    (old : radius s≤south ps) :
    probe (south ps) (ps.map (rotatePoint .west)) =
      if 2*((south ps:Int)+1)≤ -(middle t.toState).2 then some (-(middle t.toState).2)
      else none := by
  rw [←midpoint_west]
  apply probe_partial (rotate_later rel .west) (by rw [radius_rotate];exact old)
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact List.mem_map.mpr ⟨v,h.sub hv,rfl⟩
  intro p hp miss
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  have k := (h.hidden u hu (fun g => miss (List.mem_map.mpr ⟨u,g,rfl⟩))).2
  simp only [rotatePoint,south]
  omega

#print axioms probe_partial
#print axioms Corner.east_probe
#print axioms Corner.south_probe
end LangtonsAnt.Pigment.Frame
