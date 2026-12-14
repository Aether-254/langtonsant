import SparkMeter

/-!
# Soundness of the five-slot tests

The middle condition compares ordered scores, not the phase indices
of the chosen period. An alignment equality is checked only by
horizontal congruence; it does not impose an extra time order.
-/
namespace LangtonsAnt.OddTransit.Spark.Meter
open Node
variable (M : Meter) {l r : List Node} {al : Bool}

def Aligned : Prop :=
  if M.z then M.k ∣ M.x C+1-M.x U else M.k ∣ M.x D+1-M.x V

theorem aligned_iff (ha : ∀ e ∈ edges l r, M.step e.1 e.2) :
    M.due (alignedDelta M.z l r) ↔ M.Aligned := by
  unfold alignedDelta Aligned
  split
  · exact M.due_iff (M.project ha (i:=U) (by simp [node,path,start]))
      (M.project ha (i:=C) (by simp [node,path,finish])) 1
  · exact M.due_iff (M.project ha (i:=V) (by simp [node,path,finish]))
      (M.project ha (i:=D) (by simp [node,path,start])) 1

theorem double (ha : ∀ e ∈ edges l r, M.step e.1 e.2)
    (hd : ∀ d ∈ fees M.z l r, M.paid d)
    {x y q : Node × Node} (hx : x ∈ edges l r) (hy : y ∈ edges l r) (hq : q ∈ edges l r)
    (hp : M.before x.1 q.1) (hp' : M.before q.1 y.1) :
    feasible (debt M.z l r x.1 q.1 :: debt M.z l r q.1 y.1 :: fees M.z l r) = true := by
  apply M.feasible_of_paid
  intro d hm
  rcases List.mem_cons.mp hm with rfl|hm
  · exact M.paid_of_before (M.project ha (node_of_edge hx)) (M.project ha (node_of_edge hq)) hp
  rcases List.mem_cons.mp hm with rfl|hm
  · exact M.paid_of_before (M.project ha (node_of_edge hq)) (M.project ha (node_of_edge hy)) hp'
  · exact hd _ hm

theorem accept (hw : l++r ⊆ whites) (hal : M.Aligned ↔ al=true)
    (ha : ∀ e ∈ edges l r, M.step e.1 e.2)
    (hp : ∀ n ∈ l++r, n ≠ zeta → M.before n (mate n))
    (he : ∀ e ∈ edges l r, lit M.z e = false →
      ∃ w ∈ edges l r, lit M.z w = true ∧ M.before w.1 e.1)
    (hm : ∀ x ∈ edges l r, ∀ y ∈ edges l r, lit M.z x = true → lit M.z y = true →
      x.1 ≠ y.1 → M.k ∣ M.x y.1-M.x x.1 →
      ∃ q ∈ edges l r, lit M.z q = false ∧
        ((M.before x.1 q.1 ∧ M.before q.1 y.1) ∨
         (M.before y.1 q.1 ∧ M.before q.1 x.1))) :
    admit M.z al l r = true := by
  have hd : ∀ d ∈ fees M.z l r, M.paid d := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hi,hn⟩ := List.mem_filter.mp hi
    have ne : i ≠ zeta := by simpa using hn
    exact M.paid_of_before (M.project ha (node_of_white hi))
      (M.project ha (node_mate (hw hi) ne _ _)) (hp i hi ne)
  have hh := (M.aligned_iff ha).trans hal
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨M.compatible_of_due hd hh,List.all_eq_true.mpr ?_⟩,List.all_eq_true.mpr ?_⟩
  · intro e h
    cases h₁ : lit M.z e with
    | true => simp
    | false =>
      obtain ⟨w,wh,cl,pr⟩ := he e h h₁
      refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨w,wh,Bool.and_eq_true_iff.mpr ⟨cl,?_⟩⟩))
      apply M.compatible_of_due _ hh
      intro d hm
      rcases List.mem_cons.mp hm with rfl|hm
      · exact M.paid_of_before (M.project ha (node_of_edge wh)) (M.project ha (node_of_edge h)) pr
      · exact hd _ hm
  · intro x hx
    cases ex : lit M.z x with
    | false => rfl
    | true =>
      refine Bool.or_eq_true_iff.mpr (.inr (List.all_eq_true.mpr ?_))
      intro y hy
      cases ey : lit M.z y with
      | false => rfl
      | true =>
        refine Bool.or_eq_true_iff.mpr (.inr ?_)
        by_cases en : x.1=y.1
        · simp [middleOK,en]
        cases ef : forced (fees M.z l r) (debt M.z l r x.1 y.1) with
        | false => simp [middleOK,ef]
        | true =>
          have hl := (M.due_zero (M.project ha (node_of_edge hx))
            (M.project ha (node_of_edge hy))).mp (M.forced_due hd ef)
          obtain ⟨q,hq,cc,hb⟩ := hm x hx y hy ex ey en hl
          refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨q,hq,
            Bool.and_eq_true_iff.mpr ⟨by simp [cc],?_⟩⟩))
          rcases hb with ⟨a,b⟩|⟨a,b⟩
          · exact Bool.or_eq_true_iff.mpr (.inl (M.double ha hd hx hy hq a b))
          · exact Bool.or_eq_true_iff.mpr (.inr (M.double ha hd hy hx hq a b))

end LangtonsAnt.OddTransit.Spark.Meter
