import ShoreScene
import ShoreGridChecked

/-! # Two unlike matched counts cannot face a crowded common-lane core -/
namespace LangtonsAnt.OddTransit.Shore
open Comet Comet.Node Ray TwoCellDiagonal
variable {P : Nat} {r : Nat → Bool} {t : Int}

private theorem blocked (hd : wordDrift P r = (2,-2))
    (A : Scene P r t) (hz : A.z=orient) {l u : List Node} (g : A.flow.Draw l u)
    {major alt : Bool} (hc : A.Common major)
    (hw : ∀ i, i∈l++u ↔ i∈pool major alt) : False := by
  have hs : scan (allow major) (pool major alt) [] (pool major alt).length=true := by
    have he : (pool major alt).length = 5 := by cases major <;> cases alt <;> rfl
    rw [he]
    exact checked major alt
  refine impossible hs hw (by cases major <;> cases alt <;> decide) g.nodup ?_
  have hup : ∀ e ∈ arcs (path false l), A.link e.1 e.2 :=
    fun e he => g.sound (List.mem_append_left _ he)
  have hdown : ∀ e ∈ arcs (path true u), A.link e.1 e.2 :=
    fun e he => g.sound (List.mem_append_right _ he)
  have hk : 2 ≤ (wordDrift P r).1 := by rw [hd];exact Int.le_refl _
  have ha : (admit A.z false l u || admit A.z true l u)=true := by
    apply Bool.or_eq_true_iff.mpr
    by_cases h : (A.meter hk).Aligned
    · exact .inr (A.accept hk g (by simp [h]))
    · exact .inl (A.accept hk g (by simp [h]))
  rw [allow,←hz]
  simp only [A.square_path hd _ hup,A.square_path hd _ hdown,
    A.parity_path hd hc _ hup,A.parity_path hd hc _ hdown,ha,Bool.true_and]

variable (L : Roster P r t) (H : Roster P r (t+2))

theorem upper_blocked (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hl : (L.extra true).length=1) (hh : (H.extra false).length=1)
    (hm : L.matched true=1) (hn : H.matched false=2) (ha : H.align=false) : False := by
  obtain ⟨A,lo,hi,hz,_⟩ := oriented L H h hd hl hh
  obtain ⟨l,u,g⟩ := A.flow.draw
  obtain ⟨_,hw⟩ := ceiling_pool L H A lo hi g hm hn
  exact blocked hd A hz g (A.common_upper hd H hi ha) hw

theorem lower_blocked (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hl : (L.extra true).length=1) (hh : (H.extra false).length=1)
    (hm : L.matched true=2) (hn : H.matched false=1) (ha : L.align=false) : False := by
  obtain ⟨A,lo,hi,hz,_⟩ := oriented L H h hd hl hh
  obtain ⟨l,u,g⟩ := A.flow.draw
  obtain ⟨_,hw⟩ := floor_pool L H A lo hi g hm hn
  exact blocked hd A hz g (A.common_lower hd L lo ha) hw

theorem singleton_paths (hd : wordDrift P r = (2,-2)) (A : Scene P r t)
    (lo : A.lo=L.toCore) (hi : A.hi=H.toCore) (hz : A.z=orient)
    (hm : L.matched true=0) (hn : H.matched false=0)
    {l u : List Node} (g : A.flow.Draw l u) :
    (l=[zeta] ∧ u=[eta]) ∨ (l=[eta] ∧ u=[zeta]) := by
  obtain ⟨ha,hb⟩ := (L.neither true).mp hm
  obtain ⟨hc,hf⟩ := (H.neither false).mp hn
  have hw (i : Node) : i∈l++u ↔ i∈[zeta,eta] := by
    rw [live L H A lo hi g]
    simp [ha,hb,hc,hf]
  have hs : l.length=1 ∧ u.length=1 := by
    apply Classical.byContradiction
    intro hh
    refine impossible (q:=[zeta,eta]) (f:=loose) loose_check hw (by decide) g.nodup ?_
    have hup : ∀ e ∈ arcs (path false l), A.link e.1 e.2 :=
      fun e he => g.sound (List.mem_append_left _ he)
    have hdown : ∀ e ∈ arcs (path true u), A.link e.1 e.2 :=
      fun e he => g.sound (List.mem_append_right _ he)
    rw [loose,←hz,A.square_path hd _ hup,A.square_path hd _ hdown,
      Bool.true_and,Bool.true_and,decide_eq_true_eq]
    omega
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hs.1
  obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp hs.2
  have hi := hw zeta
  have hj := hw eta
  simp at hi hj ⊢
  grind

end LangtonsAnt.OddTransit.Shore
