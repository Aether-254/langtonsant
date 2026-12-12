import NotchPrefix
import LowHalo

/-!
# Transfer the finite corner experiment to a cofinal cluster
-/
namespace LangtonsAnt.LowBlack.Caps
open VirginCorner Notch Hamming

private theorem quadrant_local (d r : Direction) (p u z : Point)
    (h : Quadrant (rotateDir r (inverseRotation d)) u z) :
    Quadrant r (localPoint d p u) (localPoint d p z) := by
  cases d <;> cases r <;>
    simp [Quadrant,localPoint,subPoint,rotatePoint,inverseRotation,rotateDir,
      Direction.left,Direction.right] at h ⊢ <;> omega

def radius (R : Nat) (p : Point) := p.1.natAbs+p.2.natAbs+R+8

theorem spread_of_halo {s : State} {k R n : Nat} {c : Cluster s k} {d : Direction} {p : Point}
    (hr : Small R (localPoint d p c.pos)) (hh : c.Halo n (radius R p)) :
    Spread R (localState d p (back (run s n))) := by
  intro r
  obtain ⟨z,hz,hn,hq⟩ := hh (rotateDir r (inverseRotation d))
  have ho := quadrant_local d r p _ _ hq
  have hs := (small_rotate r).mpr hr
  refine ⟨localPoint d p z,?_,?_,?_⟩
  · rw [local_black];exact hz.1
  · intro he
    change Small _ (rotatePoint (inverseRotation d) (subPoint z p)) at he
    rw [small_rotate] at he
    apply hn
    apply mem_square <;> simp only [radius,Small,subPoint] at he ⊢ <;> omega
  · unfold Quadrant at ho
    unfold Small at hs
    omega

theorem sparse_of_cluster {s : State} {k R n : Nat} {c : Cluster s k} {d : Direction}
    {p : Point} (hn : c.sel n) (hk : k ≤ c.marks.length+12)
    (hm : ∀ z ∈ c.marks, Small R (localPoint d p z))
    (xs : List Point) (hd : xs.Nodup)
    (hx : ∀ z ∈ xs, ¬ Small R z ∧ (localState d p (back (run s n))).board z = true) :
    xs.length ≤ 12 := by
  have hu : (xs.map (place d p)).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply (List.nodup_iff_pairwise_ne.mp hd).map (place d p)
    intro a b hn he
    exact hn (by simpa only [localPoint_place] using congrArg (localPoint d p) he)
  have hh := Cluster.extra_size hn hu (by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    refine ⟨(hx _ ha).2,fun he => (hx _ ha).1 ?_⟩
    simpa only [localPoint_place] using hm _ he)
  rw [List.length_map] at hh;omega

private theorem before_dir {u v : State} {i j : Nat} (hc : BlackContact u v i)
    (hj : j ≤ i) : (run v j).dir = (run u j).dir := by
  let mask := fun p => u.board p ^^ v.board p
  have he : perturb mask u = v := by
    have hb : (fun p => u.board p ^^ mask p) = v.board := by
      funext p
      unfold mask
      cases u.board p <;> cases v.board p <;> rfl
    unfold perturb
    rw [hb,← hc.pos,← hc.dir]
  have ht := run_perturb_avoids mask u j (by
    intro a ha
    simp [mask,hc.before a (by omega)])
  rw [he] at ht
  rw [ht]
  rfl

def Aligned (u : State) (d : Direction) (p : Point) (T : Nat) :=
  ∀ j, (run u (T+j)).pos = place d p (run blank (12080+j)).pos ∧
    (run u (T+j)).dir = rotateDir d (run blank (12080+j)).dir

theorem Aligned.contact {u v : State} {d : Direction} {p : Point} {T L : Nat}
    (h : Aligned u d p T) (hc : BlackContact u v (T+L)) :
    Prefix (localState d p v) T L ∧ (localState d p v).board (run blank (12080+L)).pos = true := by
  constructor
  · intro j hj
    have hp := track hc.pos hc.dir (T+j) (fun a ha => hc.before a (by omega))
    have hd := before_dir hc (j := T+j) (by omega)
    rw [localState_run]
    simp only [localState,hp,hd,(h j).1,(h j).2,localPoint_place,rotateDir_inverse,and_self]
  · have ht := hc.black
    rw [(h L).1] at ht
    exact ht

end LangtonsAnt.LowBlack.Caps

