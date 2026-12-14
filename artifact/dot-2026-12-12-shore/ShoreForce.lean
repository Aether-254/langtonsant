import ShoreLone

/-! # Pressure from a nearly concentrated row -/
namespace LangtonsAnt.OddTransit.Shore
open TwoCellDiagonal RankPorts RankPorts.Pressure RankPorts.TwinWall
open Light (neighbor)

private theorem little {l : List Nat} (hn : l.Nodup)
    (hu : ∀ i ∈ l, ∀ j ∈ l, i=j) : l.length ≤ 1 := by
  cases l with
  | nil => decide
  | cons i r =>
    cases r with
    | nil => exact Nat.le_refl _
    | cons j tail =>
      have he := hu i List.mem_cons_self j (by simp)
      subst j
      simp at hn

private theorem upper (w : Word) {t : Int} (q : Ray.Roster w.P w.read t) (ha : q.align=false)
    (s a : Bool) :
    (w.pins s t a (!(lane (wordPos w.read q.up)))).length ≤ 1 := by
  rw [lane_count,List.countP_eq_length_filter]
  refine little ((List.nodup_range.filter _).filter _) ?_
  intro i hi j hj
  obtain ⟨mi,ci⟩ := List.mem_filter.mp hi
  obtain ⟨mj,cj⟩ := List.mem_filter.mp hj
  have ei := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ci).2
  have ej := beq_iff_eq.mp (Bool.and_eq_true_iff.mp cj).2
  exact q.lone w.ok w.drift ha mi mj (by rw [ei];simp) (by rw [ej];simp)

private def Thin (x : Shape) :=
  (x.i ≤ 1 ∧ x.v ≤ 1) ∨ (x.u ≤ 1 ∧ x.j ≤ 1)

private theorem next_thin (w : Word) {t : Int} (q : Ray.Roster w.P w.read t) (ha : q.align=false)
    (s : Bool) : Thin (face w (!s) (t+sign s)) := by
  rw [transfer_face]
  have h₀ := upper w q ha s false
  have h₁ := upper w q ha s true
  rw [show parity t=false by simp [parity,q.odd]]
  cases h : lane (wordPos w.read q.up) <;>
    simp [Thin,Peek.shift,face,shape,h] at h₀ h₁ ⊢ <;> omega

private theorem force {x y : Shape} (hx : Peek.valid x)
    (h : compatible true x y=true) (hp : Thin x) : 3*Peek.total x ≤ Peek.total y+10 := by
  obtain ⟨q,_,_,_,_,_,_⟩ := pairs h hx
  unfold Thin at hp
  unfold Peek.valid at hx
  unfold Peek.total at *
  simp only [Peek.bit,↓reduceIte] at *
  omega

private theorem pressure (w : Word) {t : Int} (q : Ray.Roster w.P w.read t) (ha : q.align=false)
    (s : Bool) :
    3*count w.P w.read t s ≤ count w.P w.read (neighbor t s) (!s)+10 := by
  have hx := face_valid w (!s) (t+sign s)
  have hm := match_faces w (!s) (t+sign s)
  have he : parity (t+sign s)=true := by
    have := q.odd
    cases s <;> simp [parity,sign] <;> omega
  rw [he,Bool.not_not] at hm
  have hn := force hx hm (next_thin w q ha s)
  rw [face_total,face_total,transfer_count] at hn
  rw [show neighbor t s = t+sign s+sign s by cases s <;> simp [neighbor,sign] <;> omega,
    transfer_count]
  exact hn

variable {P : Nat} {r : Nat → Bool} {t : Int}

/-- When the two transit visits occupy the same lane, there is at
    most one other phase in the opposite lane. The loss against full
    concentration costs at most eight additional crossings. -/
theorem force_far (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (q : Ray.Roster P r t) (ha : q.align=false) (s : Bool) :
    3*count P r t s ≤ count P r (neighbor t s) (!s)+10 := by
  obtain ⟨w,rfl,rfl,_⟩ := TwinWall.choose h hd s 0 (by
    have := layerWidth_ge_two_of_layer_zero h (by rw [hd];rfl)
    omega)
  exact pressure w q ha s

theorem crowded (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (q : Ray.Roster P r t) (ha : q.align=false) (s : Bool)
    (hm : q.matched s=2) (he : (q.extra s).length=2) :
    5 ≤ count P r (neighbor t s) (!s) := by
  have := force_far h hd q ha s
  rw [q.charge,hm,he] at this
  omega

theorem crowded_full (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (q : Ray.Roster P r t) (ha : q.align=false) (s : Bool)
    (hm : q.matched s=2) (he : (q.extra s).length=0) :
    10 ≤ Wall.visits P r (neighbor t s) := by
  have hp := (odd_pressure h hd q.odd (q.concentrated hd ha he)).2.2.2
  rw [q.charge,hm,he] at hp
  omega

end LangtonsAnt.OddTransit.Shore
