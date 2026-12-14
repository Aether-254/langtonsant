import RayFees

/-!
# A single unmatched white cannot be the only white on its side
# when both matched whites on the opposite side enter the seam

This is a second, much smaller, query on the five-slot checker.
There are only three potentially active white labels.
-/
namespace LangtonsAnt.OddTransit.Ray.Minimal
open Spark Spark.Node
variable {P : Nat} {r : Nat → Bool} {t : Int}

def small (z : Bool) := if z then [a,b,zeta] else [c,d,zeta]

def cleared (z : Bool) (l : List Node) : Bool :=
  decide (zeta ∉ l) ||
    (List.range (l.length+1)).all fun i => !admit z true (l.take i) (l.drop i)

def visits3 (z : Bool) (l : List Node) : Nat → Bool
  | 0 => cleared z l
  | n+1 => cleared z l && (small z).all fun i =>
      decide (i ∈ l) || visits3 z (l ++ [i]) n

theorem valid (z : Bool) : visits3 z [] 3 = true := by
  cases z <;> decide +kernel

private theorem three_covers {z : Bool} {p q : List Node} {n : Nat}
    (hs : visits3 z p n = true) (hw : q ⊆ small z) (hn : (p++q).Nodup)
    (hl : q.length ≤ n) : cleared z (p++q) = true := by
  induction n generalizing p q with
  | zero =>
    have hq : q = [] := by cases q <;> simp_all
    rw [hq, List.append_nil]
    exact hs
  | succ n ih =>
    rw [visits3,Bool.and_eq_true] at hs
    cases q with
    | nil => simpa using hs.1
    | cons x q =>
      have hxs := List.all_eq_true.mp hs.2 x (hw (by simp))
      have hx : x ∉ p := by
        intro h
        exact (List.nodup_append.mp hn).2.2 x h x (by simp) rfl
      simp [hx] at hxs
      have hq : q ⊆ small z := fun i hi => hw (List.mem_cons_of_mem _ hi)
      simpa using ih hxs hq (by simpa using hn) (by simp at hl;omega)


theorem impossible {z : Bool} {l r : List Node}
    (hw : l++r ⊆ small z) (hn : (l++r).Nodup) (he : zeta ∈ l++r)
    (ha : admit z true l r = true) : False := by
  have hl : (l++r).length ≤ 3 := by
    have := hn.length_le_of_subset hw
    cases z <;> exact this
  have hv := three_covers (p:=[]) (valid z) hw (by simpa using hn) hl
  simp only [List.nil_append,cleared,he,not_true_eq_false,decide_false,Bool.false_or] at hv
  have hb := List.all_eq_true.mp hv l.length (List.mem_range.mpr (by simp;omega))
  simp [ha] at hb

theorem upper (A : Scene P r t) (hk : 2 ≤ (wordDrift P r).1) (ha : A.z=true)
    (hl : Light.lane P r A.lo.up = Light.right P r (Light.lane P r A.lo.down))
    (h₁ : beta r A.hi.wu ≠ false) (h₂ : beta r A.hi.wd ≠ false) : False := by
  have hal : (A.meter hk).Aligned ↔ true=true := by
    simp only [Meter.Aligned,Scene.meter,ha,↓reduceIte,Scene.phase]
    rw [offset_iff]
    simp [hl]
  obtain ⟨l,u,g⟩ := A.flow.draw
  have he := (A.occurs g (x:=zeta) (by decide)).mpr A.active
  have ec : c ∉ l++u := fun hc =>
    h₂ (by simpa [Scene.source,Scene.phase,high] using (A.occurs g (x:=c) (by decide)).mp hc)
  have ed : d ∉ l++u := fun hd =>
    h₁ (by simpa [Scene.source,Scene.phase,high] using (A.occurs g (x:=d) (by decide)).mp hd)
  apply impossible _ g.nodup he (A.accept hk g hal)
  intro i hi
  have hm := g.white hi
  simp [whites] at hm
  simp [small,ha]
  grind

theorem lower (A : Scene P r t) (hk : 2 ≤ (wordDrift P r).1) (ha : A.z=false)
    (hl : Light.lane P r A.hi.up = Light.right P r (Light.lane P r A.hi.down))
    (h₁ : beta r A.lo.wu ≠ true) (h₂ : beta r A.lo.wd ≠ true) : False := by
  have hal : (A.meter hk).Aligned ↔ true=true := by
    simp only [Meter.Aligned,Scene.meter,ha,Bool.false_eq_true,↓reduceIte,Scene.phase]
    rw [offset_iff]
    simp [hl]
  obtain ⟨l,u,g⟩ := A.flow.draw
  have he := (A.occurs g (x:=zeta) (by decide)).mpr A.active
  have ea : a ∉ l++u := fun hc =>
    h₁ (by simpa [Scene.source,Scene.phase,high] using (A.occurs g (x:=a) (by decide)).mp hc)
  have eb : b ∉ l++u := fun hd =>
    h₂ (by simpa [Scene.source,Scene.phase,high] using (A.occurs g (x:=b) (by decide)).mp hd)
  apply impossible _ g.nodup he (A.accept hk g hal)
  intro i hi
  have hm := g.white hi
  simp [whites] at hm
  simp [small,ha]
  grind

end LangtonsAnt.OddTransit.Ray.Minimal
