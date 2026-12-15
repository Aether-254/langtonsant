import BilateralFacing
import LaunchSlots

/-!
# The exact standard-phase footprint in centered coordinates

Each phase has a finite mandatory black mask and an infinite union of
read rays. After placing the mask at the initial pose, agreement on
these rays is both necessary and sufficient for all future colors.
-/
namespace LangtonsAnt.Bilateral
open TimeReversal Onset Onset.Cost

def facing (i : Nat) : Direction :=
  match ((0xe464ecc4e6eecc44c4e6e6c4c44e66c4e64eec64ee64ec664eec >>> (2*i)) % 4 : Nat) with
  | 0 => .north
  | 1 => .east
  | 2 => .south
  | _ => .west

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem facing_check : ∀ i : Fin 104, (run guide i.val).dir=facing i.val := by decide +kernel

def orient (i : Nat) (d : Direction) := rotateDir d (inverseRotation (facing i))

def project (i : Nat) (d : Direction) (p : Point) :=
  rotatePoint (orient i d) (subPoint p (dial i))

def original (i : Nat) (d : Direction) (p : Point) :=
  addPoint (dial i) (rotatePoint (inverseRotation (orient i d)) p)

theorem project_original (i : Nat) (d : Direction) (p : Point) :
    project i d (original i d p)=p := by
  rw [project,original,subPoint_addPoint,inverse_rotatePoint]

theorem original_project (i : Nat) (d : Direction) (p : Point) :
    original i d (project i d p)=p := by
  rw [original,project,rotatePoint_inverse,addPoint_subPoint]

theorem orient_correct (i : Nat) (d : Direction) : rotateDir (orient i d) (facing i)=d := by
  unfold orient
  cases d <;> cases facing i <;> rfl

theorem project_origin (i : Nat) (d : Direction) : original i d (0,0)=dial i := by
  rw [original,rotatePoint_zero,addPoint_zero]

def film (i : Nat) (d : Direction) := (mask i).map (project i d)

def live (i : Nat) (d : Direction) (p : Point) := Active i (original i d p)

instance (i : Nat) (d : Direction) (p : Point) : Decidable (live i d p) :=
  decidable_of_iff (RayHit i (original i d p)) (ray_iff _ _)

theorem film_mem (i : Nat) (d : Direction) (p : Point) :
    p ∈ film i d ↔ original i d p ∈ mask i := by
  rw [film,List.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    rwa [original_project]
  · exact fun h => ⟨_,h,project_original i d p⟩

theorem film_nodup (i : Nat) (d : Direction) : (film i d).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (show (mask i).Nodup from unroll_clean _)
  intro p q hne h
  apply hne
  simpa only [original_project] using congrArg (original i d) h

variable {s : State} {i j : Nat} {d : Direction}

theorem film_active (hi : i<104) {p : Point} (h : p ∈ film i d) : live i d p :=
  ((mask_exact hi _).mp ((film_mem _ _ _).mp h)).1

theorem center_live (hi : i<104) (d : Direction) : live i d (0,0) := by
  refine ⟨0,?_⟩
  rw [Nat.add_zero,dial_eq hi,project_origin]

theorem at_guide (hi : i<104) (hp : s.pos=(run guide i).pos)
    (hd : s.dir=(run guide i).dir) :
    Cycle s i ↔ ∀ p, Active i p → (s.board p=true ↔ p ∈ mask i) := by
  have hc : Cycle (run guide i) i := by
    intro k
    rw [read_after]
    exact highwaySeed_exact_reads _
  constructor
  · intro h p ha
    have he := fun k => (h.same_pose hc hp hd k).1
    obtain ⟨k,hk⟩ := ha
    rw [run_add] at hk
    have hb : s.board p=(run guide i).board p := by
      refine reflect_bit (f:=id) (fun h => h) he p k ?_
      change (run s k).board p=(run (run guide i) k).board p
      rw [← hk]
      have h' := (h k).trans (hc k).symm
      unfold readColor at h'
      rwa [he k] at h'
    rw [hb,mask_exact hi]
    exact ⟨fun h' => ⟨⟨k,by rwa [run_add]⟩,h'⟩,And.right⟩
  · intro h
    have hl : ∀ k, Lock i (run s k) (run (run guide i) k) := by
      intro k
      induction k with
      | zero =>
        refine ⟨hp,hd,?_⟩
        intro p ha
        apply Bool.eq_iff_iff.mpr
        change (s.board p=true ↔ (run guide i).board p=true)
        rw [h p ha,mask_exact hi,and_iff_right ha]
      | succ k ih => exact advance ih ⟨k,by rw [run_add]⟩
    intro k
    rw [← hc k]
    unfold readColor
    rw [(hl k).pos]
    exact (hl k).bits _ ⟨k,by rw [run_add]⟩

theorem centered (hi : i<104) (hp : s.pos=(0,0)) (hd : s.dir=d) :
    Cycle s i ↔ ∀ p, live i d p → (s.board p=true ↔ p ∈ film i d) := by
  let r := pose (inverseRotation (orient i d)) (dial i) s
  have hx : r.pos=(run guide i).pos := by
    change addPoint (dial i) (rotatePoint (inverseRotation (orient i d)) s.pos)=_
    rw [hp,rotatePoint_zero,addPoint_zero,dial_eq hi]
  have hy : r.dir=(run guide i).dir := by
    change rotateDir (inverseRotation (orient i d)) s.dir=_
    have e : rotateDir (inverseRotation (orient i d)) d=facing i := by
      exact (congrArg (rotateDir (inverseRotation (orient i d))) (orient_correct i d).symm).trans
        (rotateDir_inverse _ _)
    rw [hd,e]
    exact (facing_check ⟨i,hi⟩).symm
  have he : Cycle s i ↔ Cycle r i := by
    simp only [Cycle,r,pose,translate_readColor,rotate_readColor]
  have hb : ∀ p, r.board p=s.board (project i d p) := by
    intro p
    simp only [r,pose,translate,rotateState,project]
    cases orient i d <;> rfl
  rw [he,at_guide hi hx hy]
  constructor
  · intro h p ha
    have t := h _ ha
    rwa [hb,project_original,← film_mem] at t
  · intro h p ha
    have hm : live i d (project i d p) := by rwa [live,original_project]
    rw [hb,h _ hm,film_mem,original_project]

end LangtonsAnt.Bilateral
