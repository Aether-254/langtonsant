import FuseTrace

/-!
# Minimal information and minimal initial ink at a given phase

All claims concern the specified infinite read stream from time zero
and the specified pose. They are not minimum-size tests for eventual
standardness. Lists may contain duplicates and arbitrary extra ink
off the future query set.
-/
namespace LangtonsAnt.Pigment.Fuse
open Dial
set_option maxHeartbeats 0
variable {i : Fin 104} {ps : List Point} {b : Board} {p : Point}

def black (ps : List Point) : Board := fun p => decide (p∈ps)

def Base (i : Fin 104) : Board := black (mask i)

theorem base_reads (i : Fin 104) : Reads i (Base i) := by
  apply reads_iff.mpr
  exact fun _ _ => ⟨of_decide_eq_true,decide_eq_true⟩

theorem base_color (a : Zone i.val p) : Base i p=(face i).board p :=
  copies_iff.mp (reads_iff.mp (base_reads i)) p a

theorem base_finite (i : Fin 104) : FiniteSupport (Base i) :=
  ⟨mask i,fun _ m => of_decide_eq_true m⟩

theorem match_list :
    Reads i (black ps) ↔ mask i ⊆ ps ∧ ∀ p∈ps, Zone i.val p → p∈mask i := by
  rw [reads_iff]
  constructor
  · intro h
    constructor
    · intro p m
      exact of_decide_eq_true ((h p (mem_mask.mp m).1).mpr m)
    exact fun p m a => (h p a).mp (decide_eq_true m)
  rintro ⟨need,extra⟩ p a
  exact ⟨fun m => extra p (of_decide_eq_true m) a,fun m => decide_eq_true (need m)⟩

theorem min_ink (hit : Reads i (black ps)) : (mask i).length≤ps.length :=
  (rewind_nodup (104-i.val)).length_le_of_subset (match_list.mp hit).1

theorem rigid (hit : Reads i (black ps)) (cap : ps.length≤(mask i).length) :
    black ps=Base i := by
  have sub := (match_list.mp hit).1
  have back : ps ⊆ mask i := by
    intro p m
    apply Classical.byContradiction
    intro e
    have nd : (p::mask i).Nodup := List.nodup_cons.mpr ⟨e,rewind_nodup _⟩
    have incl : p::mask i ⊆ ps := by
      intro q t
      rcases List.mem_cons.mp t with rfl|u
      · exact m
      exact sub u
    have g := nd.length_le_of_subset incl
    rw [List.length_cons] at g
    omega
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [black,Base,decide_eq_true_eq]
  exact ⟨fun m => back m,fun m => sub m⟩

def Sufficient (i : Fin 104) (W : Point → Prop) : Prop :=
  ∀ b : Board, FiniteSupport b → (∀ p, W p → b p=Base i p) → Reads i b

theorem sufficient_iff {W : Point → Prop} :
    Sufficient i W ↔ ∀ p, Zone i.val p → W p := by
  constructor
  · intro h p a
    apply Classical.byContradiction
    intro off
    have g : Reads i (flip (Base i) p) := by
      apply h _ (finiteSupport_flip (base_finite i) p)
      exact fun q w => flip_other _ (fun e => off (e ▸ w))
    have eq := copies_iff.mp (reads_iff.mp g) p a
    rw [flip_same,←base_color a] at eq
    cases e : Base i p <;> rw [e] at eq <;> contradiction
  intro h b _ g
  exact reads_iff.mpr (copies_iff.mpr fun p a => (g p (h p a)).trans (base_color a))

theorem from_one_more {p : Point} (a : Zone i.val p) (m : p∉mask i) :
    ∃ k<deadline i p, readColor (Dial.candidate i (black (p::mask i))) k≠Seal.hue (i.val+k) := by
  apply exposed a
  rw [←base_color a]
  simp [Base,black,m]

#print axioms base_reads
#print axioms match_list
#print axioms min_ink
#print axioms rigid
#print axioms sufficient_iff
#print axioms from_one_more
end LangtonsAnt.Pigment.Fuse
