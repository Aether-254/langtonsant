import AdaptiveCheck

/-!
# Compactness of the class of patches with at most m entries

Regard each patch as a second binary board. The bound on the number
of true sites is closed under agreement on every finite test list.
Entries absent from the limiting patch may have escaped to infinity.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive
noncomputable section

def MarkLimit (P : Nat → List Point) (A : List Point) : Prop :=
  ∀ W : List Point, ∃ N, ∀ k≥N, ∀ z∈W, z∈A ↔ z∈P k

private theorem realize_marks (b : Board) (m : Nat)
    (h : ∀ A : List Point, A.Nodup → (∀ z∈A, b z=true) → A.length≤m) :
    ∃ A : List Point, A.length≤m ∧ A.Nodup ∧ ∀ z, z∈A ↔ b z=true := by
  have grow (r : Nat) (A : List Point) (hA : A.Nodup)
      (hb : ∀ z∈A, b z=true) (he : m≤A.length+r) :
      ∃ B : List Point, B.length≤m ∧ B.Nodup ∧ ∀ z, z∈B ↔ b z=true := by
    induction r generalizing A with
    | zero =>
      refine ⟨A,h A hA hb,hA,fun z => ⟨hb z,fun hz => ?_⟩⟩
      apply Classical.byContradiction
      intro hn
      have hn' : (z::A).Nodup := List.nodup_cons.mpr ⟨hn,hA⟩
      have ht := h _ hn' (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact hz
        · exact hb x hx)
      rw [List.length_cons] at ht
      omega
    | succ r ih =>
      by_cases hm : ∀ z, b z=true → z∈A
      · exact ⟨A,h A hA hb,hA,fun z => ⟨hb z,hm z⟩⟩
      simp only [Classical.not_forall] at hm
      obtain ⟨z,hz,hn⟩ := hm
      refine ih (z::A) (List.nodup_cons.mpr ⟨hn,hA⟩) ?_ (by rw [List.length_cons];omega)
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hz
      · exact hb x hx
  exact grow m [] (by simp) (by simp) (by simp)

theorem compact_marks {m : Nat} (P : Nat → List Point) (hp : ∀ i, (P i).length≤m) :
    ∃ (A : List Point) (a : Nat → Nat), A.length≤m ∧ A.Nodup ∧
      (∀ i, i≤a i) ∧ (∀ i, a i<a (i+1)) ∧ MarkLimit (P ∘ a) A := by
  let S : Nat → State := fun i => ⟨fun z => decide (z∈P i),O,.north⟩
  obtain ⟨t,a,_,ha,he,ht⟩ := compact S (p:=O) (fun _ => rfl)
  have hs (A : List Point) (hn : A.Nodup) (hb : ∀ z∈A, t.board z=true) : A.length≤m := by
    obtain ⟨N,hN⟩ := ht A
    apply Nat.le_trans _ (hp (a N))
    apply hn.length_le_of_subset
    intro z hz
    have hc := (hN N (Nat.le_refl _)).2.2 z hz
    exact of_decide_eq_true (hc.symm.trans (hb z hz))
  obtain ⟨A,hl,hn,hq⟩ := realize_marks t.board m hs
  refine ⟨A,a,hl,hn,ha,he,?_⟩
  intro W
  obtain ⟨N,hN⟩ := ht W
  refine ⟨N,?_⟩
  intro k hk z hz
  rw [hq,(hN k hk).2.2 z hz]
  change decide (z∈P (a k))=true ↔ z∈P (a k)
  simp

end
end LangtonsAnt.RangePower.Root.Adaptive
