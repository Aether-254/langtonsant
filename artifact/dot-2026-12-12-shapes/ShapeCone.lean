import ShapeChords

/-! Exact decision for weighted comparable diameter. The cone test
checks both orders because its raw predicate is one-sided. -/

namespace LangtonsAnt.Oblique.Test

variable {s : State} {r W : Nat}

def halfCheck (r W : Nat) (p : Point) :=
  decide (0 ≤ p.1 → 0 ≤ p.2 → cost r p ≤ W)

def cone (r W : Nat) : Shape where
  pair p := halfCheck r W p && halfCheck r W (negPoint p)
  allowed v := decide ((0 < v.1 ∧ v.2 < 0) ∨ (v.1 < 0 ∧ 0 < v.2))
  symmetric p := by
    have he : negPoint (negPoint p) = p := by
      apply Prod.ext <;> simp [negPoint]
    rw [he,Bool.and_comm]
  far z v k hx hy hv _ := by
    have he := of_decide_eq_true hv
    apply Bool.and_eq_true_iff.mpr
    rcases he with ⟨hm,hn⟩ | ⟨hm,hn⟩
    · have ha := offset_pos hx hm
      have hb := offset_neg hy hn
      exact ⟨decide_eq_true (fun _ h => (Int.not_le_of_gt hb h).elim),
        decide_eq_true (fun h _ => by change 0 ≤ -(z.1 + (k:Int)*v.1) at h; omega)⟩
    · have ha := offset_neg hx hm
      have hb := offset_pos hy hn
      exact ⟨decide_eq_true (fun h _ => (Int.not_le_of_gt ha h).elim),
        decide_eq_true (fun _ h => by change 0 ≤ -(z.2 + (k:Int)*v.2) at h; omega)⟩

theorem halfCheck_iff (r W : Nat) (p q : Point) :
    halfCheck r W (subPoint q p) = true ↔ (NE p q → cost r q ≤ cost r p + W) := by
  simp only [halfCheck,decide_eq_true_eq,NE,subPoint,cost,Int.mul_sub]
  omega

theorem fits_cone : Fits (cone r W) s ↔ Cone s r W := by
  constructor
  · intro h p q hp hq
    obtain ⟨i,rfl⟩ := hp
    obtain ⟨j,rfl⟩ := hq
    exact (halfCheck_iff _ _ _ _).mp (Bool.and_eq_true_iff.mp (h i j)).1
  · intro h i j
    apply Bool.and_eq_true_iff.mpr
    constructor
    · exact (halfCheck_iff _ _ _ _).mpr (h _ _ (seen_at s i) (seen_at s j))
    · rw [← delta_swap s j i]
      exact (halfCheck_iff _ _ _ _).mpr (h _ _ (seen_at s j) (seen_at s i))

theorem pump_cone (r W : Nat) : canPump (cone r W) (periodCap r W) := by
  intro s hf h
  obtain ⟨t,P,m,n,hp,ho,hd,hb,hh,_⟩ := (fits_cone.mp h).effective hf
  exact ⟨t,P,(m,n),hp,Nat.le_trans hb (Nat.mul_le_mul_right _ hd),hh,decide_eq_true ho⟩

theorem cone_classify_iff (r W : Nat) :
    classify (cone r W) (periodCap r W) = true ↔
    ∀ s : State, FiniteSupport s.board → (∃ T, Cone (run s T) r W) → EventuallyStandard s := by
  simp only [classify_suffix_iff (pump_cone r W), fits_cone]

theorem cone_exists_iff (r W : Nat) :
    inhabited (cone r W) (periodCap r W) = true ↔
    ∃ s : State, FiniteSupport s.board ∧ Cone s r W := by
  simp only [inhabited_iff (pump_cone r W), fits_cone]

end LangtonsAnt.Oblique.Test
