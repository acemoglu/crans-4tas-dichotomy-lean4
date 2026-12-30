import WeakRawCoherence
import WeakComparison

/-!
# The raw laws B1–B4 are not stronger than the transported ones

`coherentOfRaw` goes from the raw laws to the laws of the transported cells. Here is the
converse. If both raw hexagon families are natural, then B1, B2, B3 and B4 for the
transported cells give the raw laws B1, B2, B3 and B4 for all objects of the weak source.
So the raw statement of B1–B4 is neither weaker nor stronger than the strict one.

The transported cells only use the hexagon cells at objects of the form `E.invFun.mapObj x`.
Naturality controls the hexagon cells at all other objects, so it stays as a hypothesis.
-/
namespace TriDHTT.CransPowers.Adjoint.Transport.Weak
open Bridge Pasting Frames Replace Tracked NormCoh
open Raw (SetC Box V H L pack I inj pv ph pl)
open Route (one cons append)
set_option autoImplicit false

variable {B : Bicategory} {T : Bin B} {M : GrayMonoid} (E : Biequivalence B M.homBicat)
  (χ : Compare T (tensor M) E.toFun) (r : Crossing T)
  {A : Assoc3 T} {π : Pentagon A} (o : Omega χ A.fam) (h : Hexagons A.fam r)
  (L : Lawful χ A π o) (N : RawNatural A r h)

omit E χ r in
theorem inv_congr {x y : M.Obj} {f g : M.Hom x y} {i j : M.homBicat.Iso2 f g}
    (e : i.hom = j.hom) : i.inv = j.inv :=
  inv_unique (M := M) i.inv_hom (by rw [e]; exact j.hom_inv)

include L N
/-- **The converse of the transport.** For natural hexagon families, the transported laws
give the raw laws. -/
theorem rawOfCoherent (S : CoherentSplits (rc E χ r) (transportSplits A.fam r E χ o h)) :
    RawLaws A π r h where
  toRawNatural := N
  hex₁_assoc a₀ b₀ c₀ d₀ := by
    let a := original E a₀
    let b := original E b₀
    let c := original E c₀
    let d := original E d₀
    have e := S.hex₁_assoc (E.toFun.mapObj a₀) (E.toFun.mapObj b₀) (E.toFun.mapObj c₀)
      (E.toFun.mapObj d₀)
    rw [fst_all E χ r o h L N a b d, fst_all E χ r o h L N (fz χ a b) c d,
      fst_all E χ r o h L N b c d, fst_all E χ r o h L N a (fz χ b c) d] at e
    have p := ((br₁_rep E χ r (alS χ o a b c) d).then (Rep.after₂ (underL χ d (alS χ o a b c))
      (he₁_rep E χ r o h (fz χ a b) c d)
      (((Rep.tenR χ (he₁_rep E χ r o h a b d) c).before _).after _))).flatL
        (shift₁_flat E χ r o L a b c d)
    have q := Rep.before₂ (he₁_rep E χ r o h a (fz χ b c) d)
      ((((Rep.tenL χ a (he₁_rep E χ r o h b c d)).before _).after _).after _ |>.after _)
        (.one (underR χ (alS χ o a b c) d))
    refine TrS.faithful (E := E) p (q.congr ?_)
    rw [m₁_cast]
    slide [e] using Over.img, Over.app, Over.tenL, Over.tenR
  hex₂_assoc a₀ b₀ c₀ d₀ := by
    let a := original E a₀
    let b := original E b₀
    let c := original E c₀
    let d := original E d₀
    have e := S.hex₂_assoc (E.toFun.mapObj a₀) (E.toFun.mapObj b₀) (E.toFun.mapObj c₀)
      (E.toFun.mapObj d₀)
    rw [snd_all E χ r o h L N a b c, snd_all E χ r o h L N a (fz χ b c) d,
      snd_all E χ r o h L N a c d, snd_all E χ r o h L N a b (fz χ c d)] at e
    have p := ((br₂_rep E χ r a (alS χ o b c d)).then (Rep.after₂ (underR χ (alS χ o b c d) a)
      (he₂_rep E χ r o h a (fz χ b c) d)
      ((((Rep.tenR χ (he₂_rep E χ r o h a b c) d).before _).after _).after _ |>.after _))).flatL
        (shift₂_flat E χ r o L a b c d)
    have q := Rep.before₂ (he₂_rep E χ r o h a b (fz χ c d))
      (((Rep.tenL χ b (he₂_rep E χ r o h a c d)).before _).after _)
        (.one (underL χ a (alS χ o b c d)))
    refine TrS.faithful (E := E) p (q.congr ?_)
    rw [m₂_cast]
    slide [e] using Over.img, Over.app, Over.tenL, Over.tenR
  hex_mixed a₀ b₀ c₀ d₀ := by
    let a := original E a₀
    let b := original E b₀
    let c := original E c₀
    let d := original E d₀
    have e := S.hex_mixed (E.toFun.mapObj a₀) (E.toFun.mapObj b₀) (E.toFun.mapObj c₀)
      (E.toFun.mapObj d₀)
    rw [snd_all E χ r o h L N a c d, snd_all E χ r o h L N b c d,
      fst_all E χ r o h L N a b (fz χ c d), fst_all E χ r o h L N a b d,
      fst_all E χ r o h L N a b c, snd_all E χ r o h L N (fz χ a b) c d] at e
    have p := (((he₁_rep E χ r o h a b (fz χ c d)).then
      (((Rep.tenR χ (he₂_rep E χ r o h a c d) b).before _).after _)).then
      ((((((((Rep.tenL χ a (he₂_rep E χ r o h b c d)).before _).after _).after _).after _).after _).after
        _).after _ |>.after _)).then (shift₃_rep E χ r o L a b c d)
    have q := ((he₂_rep E χ r o h (fz χ a b) c d).then
      (((Rep.tenL χ c (he₁_rep E χ r o h a b d)).before _).after _)).then
      ((((((((Rep.tenR χ (he₁_rep E χ r o h a b c) d).before _).after _).after _).after _).after _).after
        _).after _ |>.after _)
    refine TrS.faithful (E := E) p (q.congr ?_)
    slide [e] using Over.img, Over.app, Over.tenL, Over.tenR
  yang_baxter a₀ b₀ c₀ := by
    let a := original E a₀
    let b := original E b₀
    let c := original E c₀
    have e := S.yang_baxter (E.toFun.mapObj a₀) (E.toFun.mapObj b₀) (E.toFun.mapObj c₀)
    rw [fst_all E χ r o h L N a b c, inv_congr (fst_all E χ r o h L N b a c),
      snd_all E χ r o h L N a c b, inv_congr (snd_all E χ r o h L N a b c)] at e
    have p := ((((he₁'_rep E χ r o h b a c).before
        (.cons (underR χ (brS E χ r a b) c) (.one (aiS χ o a b c)))).then
      ((br₁_rep E χ r (brS E χ r a b) c).before (.one (aiS χ o a b c)))).then
      (((he₁_rep E χ r o h a b c).before (.one (aiS χ o a b c))).after
        (underL χ c (brS E χ r a b)))).flatL
      ((((delR_flat (underL χ a (brS E χ r b c)) (upS_flat a b c o)).after _).after _).after _
        |>.after _)
    have q := ((((he₂'_rep E χ r o h a b c).after (underR χ (brS E χ r b c) a)).after
        (alS χ o c b a)).then
      ((br₂'_rep E χ r a (brS E χ r b c)).after (alS χ o c b a))).then
      (((he₂_rep E χ r o h a c b).before (.one (underL χ a (brS E χ r b c)))).after (alS χ o c b a))
      |>.flatL ((delL_flat (underL χ c (brS E χ r a b)) (upS_flat c b a o)).before _)
    refine TrS.faithful (E := E) p (q.congr ?_)
    slide [e] using Over.img, Over.app, Over.tenL, Over.tenR

/-- For natural hexagon families, the raw laws and the transported laws are equivalent. -/
theorem raw_iff_coherent : RawLaws A π r h ↔
    CoherentSplits (rc E χ r) (transportSplits A.fam r E χ o h) :=
  ⟨coherentOfRaw E χ r o h L, rawOfCoherent E χ r o h L N⟩
#print axioms rawOfCoherent
#print axioms raw_iff_coherent
end TriDHTT.CransPowers.Adjoint.Transport.Weak
