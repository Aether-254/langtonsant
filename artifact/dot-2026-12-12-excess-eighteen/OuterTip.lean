import OuterForbidden

/-! ## Four distinct surviving marks near either exposed tip -/
namespace LangtonsAnt.LowBlack.OuterCap

def Complete : Prop :=
  ∀ (b : Bool) (a : Int), (a = 0 ∨ a = 1) → ∀ x < 7, ∃ codes, Checked b a x codes

private theorem initial {b : Bool} {p : Point} (hp : small p) (he : atTip b p) :
    ∃ x < 7, p = first b x := by
  unfold small at hp
  cases b
  · refine ⟨p.2.toNat,by omega,?_⟩
    simp only [atTip,first,Bool.false_eq_true,ite_false] at he ⊢
    apply Prod.ext <;> simp only <;> omega
  · refine ⟨(-p.1).toNat,by omega,?_⟩
    simp only [atTip,first,ite_true] at he ⊢
    apply Prod.ext <;> simp only <;> omega

private theorem address {p : Point} (hp : small p) : ∃ x < 49, p = other x := by
  unfold small at hp
  refine ⟨(-p.1).toNat+7*p.2.toNat,by omega,?_⟩
  apply Prod.ext <;> simp only [other] <;> omega

private theorem eliminate (hv : Accepted) (hc : Complete) {s : State} {n : Nat}
    {b : Bool} {p q r : Point} (h : Triple s n b p q r)
    (hp : small p) (he : atTip b p) (hq : small q) (hr : small r) : False := by
  obtain ⟨x,hx,rfl⟩ := initial hp he
  obtain ⟨y,hy,rfl⟩ := address hq
  obtain ⟨z,hz,rfl⟩ := address hr
  obtain ⟨c,ht⟩ := hc b (axisParity s) (by unfold axisParity;omega) x hx
  unfold Checked at ht
  have ha := List.all_eq_true.mp ht y (List.mem_range.mpr hy)
  exact forbidden hv h (w := choice c y z) (List.all_eq_true.mp ha z (List.mem_range.mpr hz))

theorem four (hv : Accepted) (hc : Complete) {s : State} {n : Nat} {b : Bool}
    (hs : ¬ scope b s.pos) (ht : ¬ scope b (run s n).pos)
    (hi : ∀ x, scope b x → s.board x = false)
    (hm : ∀ x, scope b x → (run s n).board x = true → small x)
    {p : Point} (hp : scope b p) (hb : (run s n).board p = true) (he : atTip b p) :
    ∃ xs : List Point, xs.Nodup ∧ xs.length = 4 ∧
      ∀ x ∈ xs, scope b x ∧ (run s n).board x = true := by
  let good := fun x => scope b x ∧ (run s n).board x = true
  have hp' : good p := ⟨hp,hb⟩
  have more (q r : Point) (hq : good q) (hr : good r) :
      ∃ x, good x ∧ x ≠ p ∧ x ≠ q ∧ x ≠ r := by
    apply Classical.byContradiction
    intro hn
    apply eliminate hv hc (s := s) (n := n) _ (hm p hp hb) he (hm q hq.1 hq.2) (hm r hr.1 hr.2)
    refine ⟨hs,ht,hi,fun x hx => ?_⟩
    constructor
    · intro hx'
      apply Classical.byContradiction
      intro hh
      exact hn ⟨x,⟨hx,hx'⟩,fun u => hh (.inl u),fun u => hh (.inr (.inl u)),
        fun u => hh (.inr (.inr u))⟩
    · rintro (rfl|rfl|rfl)
      · exact hb
      · exact hq.2
      · exact hr.2
  obtain ⟨q,hq,hqp,_⟩ := more p p hp' hp'
  obtain ⟨r,hr,hrp,hrq,_⟩ := more q q hq hq
  obtain ⟨z,hz,hzp,hzq,hzr⟩ := more q r hq hr
  refine ⟨[z,r,q,p],by simp [hzr,hzq,hzp,hrq,hrp,hqp],rfl,?_⟩
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hz
  · exact hr
  · exact hq
  · exact hp'

end LangtonsAnt.LowBlack.OuterCap
