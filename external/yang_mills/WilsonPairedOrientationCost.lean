import Mathlib.Tactic

/-! Rational polynomial certificate for the two-loop color-orientation
estimate. x is cos of one quarter of the holonomy distance. -/

noncomputable section

namespace WilsonPairedOrientationCost

private def poly (x : ℝ) : ℝ :=
  1536*x^8-384*x^7-3072*x^6+576*x^5+2976*x^4-1294*x^3-840*x^2+551*x-9

private theorem lower_bound (x : ℝ) (ha : (4/5 : ℝ) ≤ x) (hb : x ≤ (9/10 : ℝ)) :
    0 ≤ poly x := by
  let u := x-(4/5 : ℝ)
  let v := (9/10 : ℝ)-x
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hv : 0 ≤ v := sub_nonneg.mpr hb
  have cert : (1562500 : ℝ) * ((9/10 : ℝ)-(4/5 : ℝ))^8 * poly x =
      17572364*u^0*v^8 +
      113946966*u^1*v^7 +
      308553658*u^2*v^6 +
      447392763*u^3*v^5 +
      368760355*u^4*v^4 +
      168481612*u^5*v^3 +
      39400408*u^6*v^2 +
      5707159*u^7*v^1 +
      1241739*u^8*v^0 := by
    dsimp [u,v,poly]
    ring
  have h := cert.ge.trans' (by positivity)
  norm_num at h
  linarith

private theorem upper_bound (x : ℝ) (ha : (9/10 : ℝ) ≤ x) (hb : x ≤ 1) :
    0 ≤ poly x := by
  let u := x-(9/10 : ℝ)
  let v := 1-x
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hv : 0 ≤ v := sub_nonneg.mpr hb
  have cert : (1562500 : ℝ) * (1-(9/10 : ℝ))^8 * poly x =
      1241739*u^0*v^8 +
      14160665*u^1*v^7 +
      98574950*u^2*v^6 +
      381221000*u^3*v^5 +
      840711875*u^4*v^4 +
      1096678125*u^5*v^3 +
      842000000*u^6*v^2 +
      352968750*u^7*v^1 +
      62500000*u^8*v^0 := by
    dsimp [u,v,poly]
    ring
  have h := cert.ge.trans' (by positivity)
  norm_num at h
  linarith

theorem orientation_polynomial {x : ℝ} (hx : 4/5 ≤ x) (hx' : x ≤ 1) :
    0 ≤ 40*(x*(2*x^2-1)) - 600*(x*(2*x^2-1))*(1-x)
      - 15*(1-x*(2*x^2-1))
      - 6*(4*(8*x^4-8*x^2+1)-3)*(x*(2*x^2-1)-(8*x^4-8*x^2+1)) := by
  have h : 0 ≤ poly x := by
    by_cases hm : x ≤ 9/10
    · exact lower_bound x hx hm
    · exact upper_bound x (le_of_not_ge hm) hx'
  dsimp [poly] at h
  linarith only [h]

private def traceCos (x : ℝ) := 8*x^4-8*x^2+1
private def quarterProduct (x : ℝ) := x*(2*x^2-1)

def secantBound (m d x : ℝ) : ℝ :=
  (59/50 : ℝ)*quarterProduct x - 20*quarterProduct x*(1-x) - (1-quarterProduct x)/2 -
    (((4-m)*traceCos x-d)/5)*(quarterProduct x-traceCos x)

theorem secant_1 (x : ℝ) (ha : (43301/50000 : ℝ) ≤ x) (hb : x ≤ (22447/25000 : ℝ)) :
    0 ≤ secantBound (8/3 : ℝ) (13/3 : ℝ) x := by
  let u := x-(43301/50000 : ℝ)
  let v := (22447/25000 : ℝ)-x
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hv : 0 ≤ v := sub_nonneg.mpr hb
  have cert : (762939453125000000000000000000000000 : ℝ) * ((22447/25000 : ℝ)-(43301/50000 : ℝ))^8 * secantBound (8/3 : ℝ) (13/3 : ℝ) x =
      167808552555403176848744285167967*u^0*v^8 +
      1576341767915526624834990537074284*u^1*v^7 +
      38372023105606674198661228517159336*u^2*v^6 +
      209907424785530484600448199533376368*u^3*v^5 +
      517596828157755673701151430513114240*u^4*v^4 +
      692988426007552598766846327749674048*u^5*v^3 +
      525282986101922040154103675613750656*u^6*v^2 +
      212991100460681473103334673070005504*u^7*v^1 +
      36043647117663376009329369331849472*u^8*v^0 := by
    dsimp [u,v,secantBound,traceCos,quarterProduct]
    ring
  have h := cert.ge.trans' (by positivity)
  norm_num at h
  linarith

theorem secant_2 (x : ℝ) (ha : (89787/100000 : ℝ) ≤ x) (hb : x ≤ (23097/25000 : ℝ)) :
    0 ≤ secantBound (16/21 : ℝ) (27/7 : ℝ) x := by
  let u := x-(89787/100000 : ℝ)
  let v := (23097/25000 : ℝ)-x
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hv : 0 ≤ v := sub_nonneg.mpr hb
  have cert : (4101562500000000000000000000000000000000 : ℝ) * ((23097/25000 : ℝ)-(89787/100000 : ℝ))^8 * secantBound (16/21 : ℝ) (27/7 : ℝ) x =
      193739520973924934190725224456011089657*u^0*v^8 +
      1594554039464627218539873744269216539144*u^1*v^7 +
      5913423689381912917518836615443087088096*u^2*v^6 +
      12866691594164402508500098909016524628608*u^3*v^5 +
      17881184432918513765461471737721070858240*u^4*v^4 +
      16166369791395939037032547770150934878208*u^5*v^3 +
      9238492619261210428636630234847711338496*u^6*v^2 +
      3037735662508965554211909400303114092544*u^7*v^1 +
      438510825033982253230154083671479877632*u^8*v^0 := by
    dsimp [u,v,secantBound,traceCos,quarterProduct]
    ring
  have h := cert.ge.trans' (by positivity)
  norm_num at h
  linarith

theorem secant_3 (x : ℝ) (ha : (92387/100000 : ℝ) ≤ x) (hb : x ≤ (4731/5000 : ℝ)) :
    0 ≤ secantBound (-16/21 : ℝ) (27/7 : ℝ) x := by
  let u := x-(92387/100000 : ℝ)
  let v := (4731/5000 : ℝ)-x
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hv : 0 ≤ v := sub_nonneg.mpr hb
  have cert : (164062500000000000000000000000000000000 : ℝ) * ((4731/5000 : ℝ)-(92387/100000 : ℝ))^8 * secantBound (-16/21 : ℝ) (27/7 : ℝ) x =
      17536455914609947798765163009122409321*u^0*v^8 +
      148812238939829080449478851153896148680*u^1*v^7 +
      559224979759430774960525979689829808800*u^2*v^6 +
      1213326868904487369314823304578485776000*u^3*v^5 +
      1659190865265323471525330254116067200000*u^4*v^4 +
      1461609143735320364911114889749497600000*u^5*v^3 +
      808612509539555228211401943932288000000*u^6*v^2 +
      256482557904353865872413801991680000000*u^7*v^1 +
      35665999005689430699019962649600000000*u^8*v^0 := by
    dsimp [u,v,secantBound,traceCos,quarterProduct]
    ring
  have h := cert.ge.trans' (by positivity)
  norm_num at h
  linarith

theorem secant_4 (x : ℝ) (ha : (94619/100000 : ℝ) ≤ x) (hb : x ≤ (96593/100000 : ℝ)) :
    0 ≤ secantBound (-8/3 : ℝ) (13/3 : ℝ) x := by
  let u := x-(94619/100000 : ℝ)
  let v := (96593/100000 : ℝ)-x
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hv : 0 ≤ v := sub_nonneg.mpr hb
  have cert : (117187500000000000000000000000000000000 : ℝ) * ((96593/100000 : ℝ)-(94619/100000 : ℝ))^8 * secantBound (-8/3 : ℝ) (13/3 : ℝ) x =
      25467780838627490457874480060430043241*u^0*v^8 +
      216696106232874053178292407853446652616*u^1*v^7 +
      811685322732246769047626400676406168332*u^2*v^6 +
      1746501862474629983768839146393518245208*u^3*v^5 +
      2358886866831721890824614415728649198470*u^4*v^4 +
      2046068257937666949757398291631948060472*u^5*v^3 +
      1112142736662918833015263311808179074092*u^6*v^2 +
      346100294024446099963072692396826906664*u^7*v^1 +
      47183813604332659724556663820851629401*u^8*v^0 := by
    dsimp [u,v,secantBound,traceCos,quarterProduct]
    ring
  have h := cert.ge.trans' (by positivity)
  norm_num at h
  linarith

end WilsonPairedOrientationCost
