import FuseContact

/-!
# Exact read cylinders at a fixed pose

For a finite horizon the matching initial boards are exactly those
agreeing at the sites queried in that horizon. Specializing to a
canonical phase yields both the infinite read cylinder and a finite
deadline for exposing a wrong bit at any specified queried site.
-/
namespace LangtonsAnt.Pigment.Fuse
open Fourteen Seal Dial
set_option maxHeartbeats 0
variable {s t : State} {n : Nat} {i : Fin 104} {p : Point} {b : Board}

def Same (s t : State) (n : Nat) : Prop :=
  ∀ k<n, readColor s k=readColor t k

theorem route (x : s.pos=t.pos) (d : s.dir=t.dir) (r : Same s t n) :
    (run s n).pos=(run t n).pos ∧ (run s n).dir=(run t n).dir ∧
    ∀ p, ((run s n).board p=(run t n).board p ↔ s.board p=t.board p) := by
  induction n with
  | zero => exact ⟨x,d,fun _ => Iff.rfl⟩
  | succ k ih =>
    obtain ⟨q,e,z⟩ := ih (fun j h => r j (by omega))
    have bit := r k (by omega)
    unfold readColor at bit
    simp only [run_succ,step]
    refine ⟨by rw [bit,q,e],by rw [bit,e],?_⟩
    intro p
    rw [q,←z p]
    by_cases a : p=(run t k).pos
    · rw [a,flip_same,flip_same]
      simp
    rw [flip_other _ a,flip_other _ a]

theorem cylinder (x : s.pos=t.pos) (d : s.dir=t.dir) :
    Same s t n ↔ ∀ k<n, s.board (run t k).pos=t.board (run t k).pos := by
  induction n with
  | zero => simp [Same]
  | succ k ih =>
    have prior (h : Same s t k) : readColor s k=readColor t k ↔
        s.board (run t k).pos=t.board (run t k).pos := by
      obtain ⟨a,_,c⟩ := route x d h
      unfold readColor
      rw [a,c]
    constructor
    · intro h j l
      have q : Same s t k := fun i u => h i (by omega)
      by_cases e : j=k
      · rw [e];exact (prior q).mp (h k (by omega))
      exact ih.mp q j (by omega)
    intro h j l
    have q := ih.mpr (fun i u => h i (by omega))
    by_cases e : j=k
    · rw [e];exact (prior q).mpr (h k (by omega))
    exact q j (by omega)

def Copies (i : Fin 104) (b : Board) : Prop :=
  ∀ p, Zone i.val p → (b p=true ↔ p∈mask i)

def Reads (i : Fin 104) (b : Board) : Prop :=
  ∀ k, readColor (Dial.candidate i b) k=hue (i.val+k)

theorem copies_iff :
    Copies i b ↔ ∀ p, Zone i.val p → b p=(face i).board p := by
  unfold Copies
  simp only [mem_mask]
  constructor
  · intro h p a
    exact Bool.eq_iff_iff.mpr ((h p a).trans (and_iff_right a))
  intro g p a
  rw [g p a,and_iff_right a]

theorem phase_prefix :
    (∀ k<n, readColor (Dial.candidate i b) k=hue (i.val+k)) ↔
      ∀ k<n, b (run (face i) k).pos=(face i).board (run (face i) k).pos := by
  have ec (k : Nat) : readColor (face i) k=hue (i.val+k) := by
    unfold readColor
    rw [face,←run_add]
    exact root_track.reads _
  have h := cylinder (s:=Dial.candidate i b) (t:=face i) (n:=n)
    (face_pose i).1.symm (face_pose i).2.1.symm
  simp only [Same,ec] at h
  exact h

theorem reads_iff : Reads i b ↔ Copies i b := by
  rw [copies_iff]
  constructor
  · intro h p a
    obtain ⟨k,rfl⟩ := zone_iff.mp a
    exact (phase_prefix (i:=i) (b:=b) (n:=k+1)).mp (fun j _ => h j) k (by omega)
  intro h k
  exact (phase_prefix (i:=i) (b:=b) (n:=k+1)).mpr
    (fun j _ => h _ (zone_visited i j)) k (by omega)

theorem exposed (a : Zone i.val p) (wrong : b p≠(face i).board p) :
    ∃ k<deadline i p, readColor (Dial.candidate i b) k≠hue (i.val+k) := by
  obtain ⟨k,l,e⟩ := zone_contact a
  apply Classical.byContradiction
  intro no
  have none : ∀ j<deadline i p, readColor (Dial.candidate i b) j=hue (i.val+j) := by
    intro j u
    exact Classical.byContradiction (fun ne => no ⟨j,u,ne⟩)
  have h := (phase_prefix (i:=i) (b:=b) (n:=deadline i p)).mp none k l
  rw [e] at h
  exact wrong h

#print axioms route
#print axioms cylinder
#print axioms phase_prefix
#print axioms reads_iff
#print axioms exposed
end LangtonsAnt.Pigment.Fuse
