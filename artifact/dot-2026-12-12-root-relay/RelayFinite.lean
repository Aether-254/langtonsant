import RelayCluster

/-!
# An explicit finite list of the shapes

The list is independent of the observed transcript and the time
horizon. Different attachment orders can generate redundant entries.
The board test for a deficit still quantifies over arbitrary boards.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive.Relay

instance nearDec (p q : Point) (d : Nat) : Decidable (Near p q d) := by
  unfold Near
  infer_instance

def stencil (p : Point) (d : Nat) : List Point :=
  let R := (d+1)/2
  let xs := List.range (2*R+1)
  (xs.flatMap (fun (i : Nat) => xs.map (fun (j : Nat) => (p.1+↑i-↑R,p.2+↑j-↑R)))).filter
    (fun q => decide (Near p q d))

def grow (p : Point) (d : Nat) : Nat → List (List Point)
  | 0 => [[p]]
  | m+1 => (grow p d m).flatMap (fun B => B.flatMap (fun y =>
      ((stencil y d).filter (fun x => decide (x∉B))).map (fun x => x::B)))

variable {A : List Point} {p q : Point} {m a b d K : Nat}

theorem stencil_iff : q∈stencil p d ↔ Near p q d := by
  unfold stencil
  simp only [List.mem_filter,decide_eq_true_eq,List.mem_flatMap,List.mem_map,
    List.mem_range,Prod.ext_iff]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  have hu := h.box
  have hv := h.symm.box
  exact ⟨(q.1-p.1+↑((d+1)/2)).toNat,by omega,
    (q.2-p.2+↑((d+1)/2)).toNat,by omega,by omega,by omega⟩

theorem grow_iff : A∈grow p d m ↔ Growth p d A ∧ A.length=m+1 := by
  induction m generalizing A with
  | zero =>
    rw [grow,List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨.start,rfl⟩
    · rintro ⟨hg,hl⟩
      cases hg with
      | start => rfl
      | step h _ _ _ =>
        have := List.length_pos_of_mem h.seed
        rw [List.length_cons] at hl
        omega
  | succ m ih =>
    simp only [grow,List.mem_flatMap,List.mem_map,List.mem_filter,decide_eq_true_eq,stencil_iff,ih]
    constructor
    · rintro ⟨B,⟨hg,hl⟩,y,hy,x,⟨he,hf⟩,rfl⟩
      exact ⟨.step hg hf hy he,by rw [List.length_cons,hl]⟩
    · rintro ⟨hg,hl⟩
      cases hg with
      | start => simp at hl
      | @step B x y hg hf hy he =>
        rw [List.length_cons] at hl
        exact ⟨B,⟨hg,by omega⟩,y,hy,x,⟨he,hf⟩,rfl⟩

theorem shapes_iff (hv : Valid m a b K) (hb : 0<b) :
    Uniform (m+1) a b ↔
      ∀ t, Canonical t → ∀ A∈grow O (cutoff b K) m, Deficit A t a b := by
  rw [growth_iff hv hb]
  constructor
  · intro h t hc A ha
    rw [grow_iff,←hc.1] at ha
    exact h _ hc _ ha.1 ha.2
  · intro h t hc A hg hl
    apply h t hc A
    rw [grow_iff,←hc.1]
    exact ⟨hg,hl⟩

end LangtonsAnt.RangePower.Root.Adaptive.Relay
