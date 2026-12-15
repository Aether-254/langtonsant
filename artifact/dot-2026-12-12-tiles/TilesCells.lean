import TilesPort

/-!
# One initial black marker per selected tile

The locations depend on previous choices. No update of the initial
board occurs during playback; the list below is computed beforehand.
The list, viewed as an unordered set, is injective at fixed word length.
-/
namespace LangtonsAnt.Pigment.Tiles
set_option maxHeartbeats 0
variable {xs ys : List Bool} {b : Bool} {p v : Point}

def cells : List Bool → List Point
  | [] => []
  | b::xs =>
    let ps := (cells xs).map (addPoint (jump b))
    if b then port::ps else ps

theorem size (xs : List Bool) : (cells xs).length=xs.count true := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [cells,ih]

theorem mapped {ps : List Point} :
    p ∈ ps.map (addPoint v) ↔ subPoint p v ∈ ps := by
  constructor
  · intro h
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp h
    rwa [subPoint_addPoint]
  intro h
  exact List.mem_map.mpr ⟨_,h,addPoint_subPoint _ _⟩

theorem member : p∈cells (b::xs) ↔
    b=true ∧ p=port ∨ subPoint p (jump b)∈cells xs := by
  cases b <;> simp [cells,mapped]

theorem far (h : p∈cells xs) : p.1≤-4 ∧ p.2≤-4 := by
  induction xs generalizing p with
  | nil => simp [cells] at h
  | cons b xs ih =>
    rcases member.mp h with ⟨_,rfl⟩|r
    · exact ⟨Int.le_refl _,Int.le_refl _⟩
    have a := ih r
    cases b <;> simp [subPoint,jump] at a <;> omega

theorem tail (h : subPoint p (jump b)∈cells xs) :
    weight p≤weight (jump b)-8 ∧ p.1≤-6 := by
  have a := far h
  cases b <;> simp [weight,subPoint,jump] at a ⊢ <;> omega

theorem fresh : subPoint port (jump b)∉cells xs := by
  intro h
  have a := (tail h).2
  change (-4 : Int)≤-6 at a
  omega

theorem unique_map {ps : List Point} (d : ps.Nodup) (v : Point) :
    (ps.map (addPoint v)).Nodup := by
  apply d.map
  intro p q a e
  exact a (by simpa using congrArg (fun s => subPoint s v) e)

theorem distinct (xs : List Bool) : (cells xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons b xs ih =>
    cases b
    · exact unique_map ih _
    exact List.nodup_cons.mpr ⟨fun h => fresh (mapped.mp h),unique_map ih _⟩

theorem head : port∈cells (b::xs) ↔ b=true := by
  rw [member]
  exact ⟨fun h => h.elim And.left (fun h => (fresh h).elim),fun h => Or.inl ⟨h,rfl⟩⟩

theorem strip (m : p∈cells xs) (e : ∀ q, q∈cells (b::xs) ↔ q∈cells (b::ys)) :
    p∈cells ys := by
  have h := (e (addPoint (jump b) p)).mp (member.mpr (Or.inr (by simp [m])))
  rcases member.mp h with ⟨_,u⟩|r
  · have a := (far m).1
    cases b <;> simp [addPoint,jump,port] at u <;> omega
  rwa [subPoint_addPoint] at r

theorem decode (l : xs.length=ys.length) (e : ∀ p, p∈cells xs ↔ p∈cells ys) :
    xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons b xs ih =>
    cases ys with
    | nil => simp at l
    | cons c ys =>
      have a : b=c := Bool.eq_iff_iff.mpr (head.symm.trans ((e _).trans head))
      subst c
      rw [ih (show xs.length=ys.length by simpa using l)
        (fun p => ⟨fun h => strip h e,fun h => strip h (fun q => (e q).symm)⟩)]

#print axioms size
#print axioms distinct
#print axioms decode
end LangtonsAnt.Pigment.Tiles
