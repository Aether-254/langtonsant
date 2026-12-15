import BasinFordCross
import BasinTierRate

/-!
# Recovering all late two-site columns from exact total pressure

Every column residue of the full displacement has two labels by
axis alternation. At equality there is no spare label. Past the
rank-zero transient, three distinct heights in *any* column would
inject into three distinct labels over its residue.
-/
namespace LangtonsAnt.Basin.Ford
open Tier Spray Ripple.Fibre

variable {s : State} {v : Point} {P : Nat} {X c : Int}

theorem balance (L : List Point) (m : Nat) (hl : L.length≤2*m)
    (hh : ∀ x : Int, 0≤x → x<m → 2≤bill L x)
    (hc : 0≤c) (hc' : c<m) : bill L c=2 := by
  have hh' : 2≤bill L c := hh _ hc hc'
  have h (n : Nat) (hn : n≤m) :
      2*n+(if c<n then bill L c-2 else 0)≤part L 0 n := by
    induction n with
    | zero => rw [ite_eq_right (by omega : ¬c<(0:Nat))];exact Nat.zero_le _
    | succ n ih =>
      have hi := ih (by omega)
      have hx := hh n (by omega) (by omega)
      rw [Tier.next,Int.zero_add]
      by_cases he : c=n
      · rw [he] at hi ⊢
        split at hi <;> split <;> omega
      · split at hi <;> split <;> omega
  have ht := h m (Nat.le_refl _)
  have hu : part L 0 m≤L.length := List.length_filter_le _ _
  rw [ite_eq_left hc'] at ht
  omega

theorem basic (h : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1)
    (hc : 0≤c) (hc' : c<v.1) : 2≤bill (labels s P v) c := by
  obtain ⟨X,N,hm,hw,he,hg⟩ := Tier.choose h hv hc hc'
  rw [←hm]
  exact encode hv (fun _ hy => first_at h hp hg hy)
    (pair (N:=N) hw (by omega))

theorem exact_bill (h : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1)
    (hk : (rankZeroReps P (readColor s)).length≤2*v.1.natAbs)
    (hc : 0≤c) (hc' : c<v.1) : bill (labels s P v) c=2 := by
  apply balance _ v.1.natAbs _ _ hc (by omega)
  · simpa only [labels,List.length_map] using hk
  · exact fun x hx hy => basic h hp hv hx (by omega)

theorem sparse (h : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1)
    (hk : (rankZeroReps P (readColor s)).length≤2*v.1.natAbs)
    (hg : ∀ i, i<2*P*P → (run s i).pos.1<X) : Sparse s X := by
  have hh := exact_bill h hp hv hk (Int.emod_nonneg X (by omega)) (Int.emod_lt_of_pos X hv)
  intro n hn
  have hu := encode hv (fun _ hy => first_at h hp hg hy) hn
  omega

end LangtonsAnt.Basin.Ford
