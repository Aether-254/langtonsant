import NotchSquareExcess

/-!
# An ordered two-contact obstruction at a cap of fourteen

Provided all singletons are standard, every nonempty persistent core at
this cap consists of a pair. In the reversed pose, its first mark lies on
the blank trace; the second must lie strictly later on the trace perturbed
by the first. The nonstandard case cannot be discarded merely by comparing
to either singleton.
-/
namespace LangtonsAnt.LowBlack
namespace Cluster

variable {s : State} (c : Cluster s 14)

private theorem first_hit (hn : ¬ EventuallyStandard (back c.core)) :
    ∃ i, FirstContact c.core.board (whiteAt (back c.core).pos (back c.core).dir) i := by
  let p := (back c.core).pos
  let d := (back c.core).dir
  rcases firstContact_or_never c.core.board (whiteAt p d) with h | h
  · exact h
  apply False.elim ∘ hn
  have he : perturb c.core.board (whiteAt p d) = back c.core := by
    simp [perturb,whiteAt,p,d,back]
  rw [← he]
  refine ⟨12080,rotatePoint d (-2,-2),?_,perturb_standard_of_avoids (whiteAt_standard p d) h⟩
  cases d <;> unfold DiagonalDrift <;> decide

theorem fourteen_contacts_of_single (hf : FiniteSupport s.board)
    (h : ∀ p d q, EventuallyStandard (one p d q)) :
    c.marks = [] ∨ ∃ a b i j, a ≠ b ∧ (c.marks = [a,b] ∨ c.marks = [b,a]) ∧
      i < j ∧ FirstContact c.core.board (whiteAt (back c.core).pos (back c.core).dir) i ∧
      (run (whiteAt (back c.core).pos (back c.core).dir) i).pos = a ∧
      FirstContact (fun x => decide (x = b)) (one (back c.core).pos (back c.core).dir a) j ∧
      ¬ EventuallyStandard (back c.core) := by
  rcases c.fourteen_pair_of_single hf h with he | ⟨x,y,hm,hxy,hn⟩
  · exact Or.inl he
  right
  obtain ⟨i,hi⟩ := c.first_hit hn
  let p := (back c.core).pos
  let d := (back c.core).dir
  let u := whiteAt p d
  let a := (run u i).pos
  have ha : a ∈ c.marks := of_decide_eq_true hi.1
  obtain ⟨b,hab,hs⟩ : ∃ b, a ≠ b ∧ (c.marks = [a,b] ∨ c.marks = [b,a]) := by
    rw [hm,List.mem_cons,List.mem_singleton] at ha
    rcases ha with h' | h'
    · exact ⟨y,by rwa [h'], .inl (by rwa [h'])⟩
    · exact ⟨x,by rw [h'];exact Ne.symm hxy, .inr (by rwa [h'])⟩
  let v := one p d a
  let mask : Board := fun z => decide (z = b)
  have he : perturb mask v = back c.core := by
    have hb : (fun z => v.board z ^^ mask z) = c.core.board := by
      funext z
      by_cases hz : z = a
      · subst z;rcases hs with hh | hh <;> simp [core,one,v,mask,hh,hab]
      · rcases hs with hh | hh <;> simp [core,one,v,mask,hh,hz]
    unfold perturb
    rw [hb]
    rfl
  rcases firstContact_or_never mask v with ⟨j,hj⟩ | hnever
  · refine ⟨a,b,i,j,hab,hs,?_,hi,rfl,hj,hn⟩
    apply Nat.lt_of_not_ge
    intro hj'
    have hs' (t : Nat) (ht : t < i) : (run u t).pos ∉ c.marks := by
      intro ht'
      have htrue : c.core.board (run u t).pos = true := decide_eq_true ht'
      exact Bool.false_ne_true ((hi.2 t ht).symm.trans htrue)
    have ht : (run v j).pos = (run u j).pos := by
      apply track (u := u) (v := v) rfl rfl
      intro t ht
      change decide ((run u t).pos = a) = false
      exact decide_eq_false fun ha' => hs' t (by omega) (ha' ▸ ha)
    have hb : (run v j).pos = b := of_decide_eq_true hj.1
    rw [ht] at hb
    rcases Nat.eq_or_lt_of_le hj' with h' | h'
    · subst j;exact hab hb
    · apply hs' j h'
      rw [hb]
      rcases hs with hh | hh <;> simp [hh]
  · apply False.elim ∘ hn
    obtain ⟨T,w,hd,hw⟩ := h p d a
    rw [← he]
    exact ⟨T,w,hd,perturb_standard_of_avoids hw hnever⟩

end Cluster
end LangtonsAnt.LowBlack
