import ShoreLone

/-!
# Parity of a two-lane face

White bounces have equal input and output sides. On either face, the
first-lane input and output counts have odd sum exactly when the two
transits lie in opposite lanes. Through a row of even index one of
these counts swaps lanes and the other does not.
-/
namespace LangtonsAnt.OddTransit.Harbor
open TwoCellDiagonal RankPorts RankPorts.Pressure RankPorts.Peek
open Ray (Roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}

private theorem shape_color (q : Roster P r t) :
    ∃ xs, (layerPhases P r t).Perm (q.up :: q.down :: xs) ∧
      ∀ i ∈ xs, alpha r i = beta r i := by
  have ne : q.down ≠ q.up := by
    intro h
    have := q.down_beta
    rw [h,q.up_beta] at this
    contradiction
  have hp := (List.perm_cons_erase q.up_mem).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne ne).mpr q.down_mem)).cons q.up)
  have hn := hp.nodup_iff.mp (show (layerPhases P r t).Nodup from List.nodup_range.filter _)
  simp only [List.nodup_cons,List.mem_cons,not_or] at hn
  refine ⟨_,hp,?_⟩
  intro i hi
  have hmem := hp.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))
  have hc : r i=false := by
    cases he : r i with
    | false => rfl
    | true =>
      rcases q.dark _ hmem he with rfl|rfl
      · exact (hn.1.2 hi).elim
      · exact (hn.2.1 hi).elim
  have hh := (inDir_horizontal_iff r i).mpr ((mem_layerPhases.mp hmem).2.symm ▸ q.odd)
  cases he : inDir r i <;>
    simp [alpha,beta,he,outDir,hc,turn,Direction.right,Direction.horizontal] at hh ⊢

theorem alignment (q : Roster P r t) (hd : wordDrift P r = (2,-2)) :
    q.align = (lane (wordPos r q.up) != lane (wordPos r q.down)) := by
  simp only [Roster.align,Light.lane,Light.right,hd,lane]
  by_cases hu : (wordPos r q.up).1%2=1 <;>
    by_cases hv : (wordPos r q.down).1%2=1 <;> simp [hu,hv] <;> omega

variable (w : TwinWall.Word)
def mark (x : Shape) := (x.i+x.u)%2

theorem first_lane (q : Roster w.P w.read t) (s : Bool) :
    mark (face w s t) = bit q.align := by
  obtain ⟨xs,hp,hx⟩ := shape_color q
  have he := List.countP_congr (l:=xs)
    (p:=fun i => alpha w.read i == s && lane (wordPos w.read i) == false)
    (q:=fun i => beta w.read i == s && lane (wordPos w.read i) == false)
    (by intro i hi;rw [hx i hi])
  simp only [mark,face,shape,lane_count,List.Perm.countP_eq _ hp,List.countP_cons,
    q.up_alpha,q.down_alpha,q.up_beta,q.down_beta,alignment q w.drift,↓reduceIte,
    Bool.false_eq_true,he]
  cases s <;> cases lane (wordPos w.read q.up) <;> cases lane (wordPos w.read q.down) <;>
    simp [bit] <;> omega

theorem through (s : Bool) (t : Int) :
    mark (face w s t) = mark (face w (!s) t) := by
  have h := (Bool.and_eq_true_iff.mp (match_faces w s t)).1
  simp only [laneOK,Bool.and_eq_true,beq_iff_eq] at h
  unfold mark
  omega

theorem parity_step (s : Bool) (t : Int) :
    mark (face w (!s) (t+sign s)) =
      (mark (face w s t) + count w.P w.read t s)%2 := by
  rw [transfer_face,← face_total]
  have hv := face_valid w s t
  unfold valid at hv
  cases parity t <;> simp [mark,shift,Peek.total] <;> omega

def tag (q : Roster P r t) (s : Bool) :=
  ((q.extra s).length + q.matched s + bit q.align)%2

/-- Both directed sides of a two-lane seam have the same parity,
    including the transit alignment bit. -/
theorem parity_seam (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (L : Roster P r t) (H : Roster P r (t+2)) : tag L true = tag H false := by
  obtain ⟨w,rfl,rfl,_⟩ := TwinWall.choose h hd true 0 (by
    have := layerWidth_ge_two_of_layer_zero h (by rw [hd];rfl)
    omega)
  have hl := parity_step w true t
  have hh := parity_step w false (t+2)
  have he := through w false (t+1)
  rw [first_lane w L,L.charge] at hl
  rw [first_lane w H,H.charge] at hh
  simp only [Bool.not_true,sign,Bool.not_false,↓reduceIte,Bool.false_eq_true,
    show t+2+(-1)=t+1 by omega] at hl hh he
  unfold tag
  omega

end LangtonsAnt.OddTransit.Harbor
