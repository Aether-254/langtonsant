import RayMinimal

/-!
# Charging a seam with at most one unmatched white
-/
namespace LangtonsAnt.OddTransit.Ray
open TwoCellDiagonal Wall
open Spark (Scene Meter offset_iff result)
open Spark.Node
variable {P : Nat} {r : Nat → Bool} {t : Int}

theorem empty (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (L : Roster P r t) (H : Roster P r (t+2))
    (hL : L.extra true = []) (hH : H.extra false = []) :
    26 ≤ L.price true + H.price false := by
  let A : Light.Seam P r t := ⟨h,hz,L.odd,L.face hL,H.face hH⟩
  have h₁ : L.align=false := decide_eq_false (A.offset hk)
  have h₂ : H.align=false := decide_eq_false (A.offset_high hk)
  have hd := Spark.sends_down h hz hk L.odd (L.face hL) (H.face hH)
  have hu := Spark.sends_up h hz hk L.odd (L.face hL) (H.face hH)
  have ed := hd L.wu L.wu_mem L.wu_white
  have fd := hd L.wd L.wd_mem L.wd_white
  have eu := hu H.wu H.wu_mem H.wu_white
  have fu := hu H.wd H.wd_mem H.wd_white
  simp [Roster.price,hL,hH,h₁,h₂,Roster.matched,ed,fd,eu,fu,fee]

theorem centered {m n : Nat} {z u : Bool} (hm : m = if z then 2 else 0)
    (hn : n≤2) (he : n≠2) (hf : z=true → n≠0) :
    26 ≤ fee 0 m z + fee 1 n u := by
  cases z <;> simp [fee] at hm hf ⊢ <;> grind

theorem extra_above (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (L : Roster P r t) (H : Roster P r (t+2))
    (i : Nat) (he : H.extra false = [i]) (hf : L.extra true = []) :
    26 ≤ L.price true + H.price false := by
  have hn : i ∈ H.extra false := by simp [he]
  obtain ⟨hi,_,_,ni,nj,bi⟩ := H.eligible hn
  let A : Scene P r t := ⟨h,hz,L.odd,L.toCore,H.toCore,true,i,hi,H.white hn,bi,⟨ni,nj⟩,
    Spark.core_shields (L.face hf) i,H.shields he⟩
  have hal : (A.meter hk).Aligned ↔ L.align=true := by
    simp only [Meter.Aligned,Scene.meter,A,↓reduceIte,Scene.phase,Roster.align,decide_eq_true_eq]
    exact offset_iff _ _ _ _
  have edge := A.edge hk Spark.checked rfl
  have up : L.align=true ↔ beta r L.wu=true := by
    rw [Roster.align,decide_eq_true_eq];exact edge.1
  have down : L.align=true ↔ beta r L.wd=true := by
    rw [Roster.align,decide_eq_true_eq];exact edge.2.1
  have hm : L.matched true = if L.align then 2 else 0 := by
    unfold Roster.matched
    simp only [← up,← down]
    split <;> rfl
  have ne : H.matched false≠2 := by
    intro e
    obtain ⟨h₁,h₂⟩ := (H.both false).mp e
    obtain ⟨l,u,g⟩ := A.flow.draw
    have hr := A.outcome hk Spark.checked hal g
    have e₁ := (A.occurs g (x:=.d) (by decide)).mpr h₁
    have e₂ := (A.occurs g (x:=.c) (by decide)).mpr h₂
    have ar : A.z=true := rfl
    simp [result,ar,e₁,e₂] at hr
  have nf : L.align=true → H.matched false≠0 := by
    intro e eq
    obtain ⟨e₁,e₂⟩ := (H.neither false).mp eq
    exact Minimal.upper A hk rfl (of_decide_eq_true e) e₁ e₂
  simp only [Roster.price,he,hf,List.length_nil,List.length_cons]
  exact centered hm (H.limit false) ne nf

theorem extra_below (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (L : Roster P r t) (H : Roster P r (t+2))
    (i : Nat) (he : L.extra true = [i]) (hf : H.extra false = []) :
    26 ≤ L.price true + H.price false := by
  have hn : i ∈ L.extra true := by simp [he]
  obtain ⟨hi,_,_,ni,nj,bi⟩ := L.eligible hn
  let A : Scene P r t := ⟨h,hz,L.odd,L.toCore,H.toCore,false,i,hi,L.white hn,bi,⟨ni,nj⟩,
    L.shields he,Spark.core_shields (H.face hf) i⟩
  have hal : (A.meter hk).Aligned ↔ H.align=true := by
    simp only [Meter.Aligned,Scene.meter,A,Bool.false_eq_true,↓reduceIte,Scene.phase,Roster.align,decide_eq_true_eq]
    exact offset_iff _ _ _ _
  have edge := A.reverse_edge hk Spark.checked rfl
  have up : H.align=true ↔ beta r H.wu=false := by
    rw [Roster.align,decide_eq_true_eq];exact edge.1
  have down : H.align=true ↔ beta r H.wd=false := by
    rw [Roster.align,decide_eq_true_eq];exact edge.2.1
  have hm : H.matched false = if H.align then 2 else 0 := by
    unfold Roster.matched
    simp only [← up,← down]
    split <;> rfl
  have ne : L.matched true≠2 := by
    intro e
    obtain ⟨h₁,h₂⟩ := (L.both true).mp e
    obtain ⟨l,u,g⟩ := A.flow.draw
    have hr := A.outcome hk Spark.checked hal g
    have e₁ := (A.occurs g (x:=.a) (by decide)).mpr h₁
    have e₂ := (A.occurs g (x:=.b) (by decide)).mpr h₂
    have ar : A.z=false := rfl
    simp [result,ar,e₁,e₂] at hr
  have nf : H.align=true → L.matched true≠0 := by
    intro e eq
    obtain ⟨e₁,e₂⟩ := (L.neither true).mp eq
    exact Minimal.lower A hk rfl (of_decide_eq_true e) e₁ e₂
  simp only [Roster.price,he,hf,List.length_nil,List.length_cons]
  rw [Nat.add_comm]
  exact centered hm (L.limit true) ne nf

end LangtonsAnt.OddTransit.Ray
