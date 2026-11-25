import Svm.Spec.Crypto.ZkCommon

/-! Sigma verifiers (`ballet/zksdk/instructions`). Each checks the pinned
SDK's single batched group equation, including the response-derived weight
`w`. Points allowed to be identity are still decoded and included. -/
namespace Svm.Crypto.Zk

private def weights (t : Merlin) (responses : List (String × ByteArray)) : Int × Int :=
  let (c,t) := challenge t "c"
  (c, (challenge (messages t responses) "w").1)

def pubkeyValidity (ctx pf : ByteArray) : Option Bool := do
  let y := chunk pf 0
  let z ← scalar (chunk pf 1)
  guard (nonzero ctx && nonzero y)
  let t := ((transcript "pubkey-validity-instruction").append "pubkey" ctx).domain "pubkey-proof"
  let c : Int := (challenge (t.append "Y" y) "c").1
  equation [(z,H), (-c,ctx), (-1,y)]

def zeroCiphertext (ctx pf : ByteArray) : Option Bool := do
  let p := chunk ctx 0
  let C := chunk ctx 1
  let D := chunk ctx 2
  let yp := chunk pf 0
  let yd := chunk pf 1
  let zb := chunk pf 2
  let z : Int ← Int.ofNat <$> scalar zb
  guard ([p,C,D,yp].all nonzero)
  let t := messages (transcript "zero-ciphertext-instruction")
    [("pubkey",p), ("ciphertext",ctx.extract 32 96)]
  let (c,w) := weights (messages (t.domain "zero-ciphertext-proof") [("Y_P",yp), ("Y_D",yd)]) [("z",zb)]
  equation [(-c,H), (z,p), (-w*c,C), (w*z,D), (-w,yd), (-1,yp)]

/-- Equality of two ciphertexts, or of a ciphertext and a commitment. -/
def equality (two : Bool) (ctx pf : ByteArray) : Option Bool := do
  let kind := if two then "ciphertext-ciphertext-equality" else "ciphertext-commitment-equality"
  let t := transcript (kind ++ "-instruction")
  let pk := chunk ctx 0
  let idx := if two then 2 else 1
  let C := chunk ctx idx
  let D := chunk ctx (idx+1)
  let target := chunk ctx (idx+2)
  guard ([pk,C,D,chunk ctx (if two then 1 else 3)].all nonzero)
  let t := if two then messages t [("first-pubkey",pk), ("second-pubkey",chunk ctx 1),
        ("first-ciphertext",C++D), ("second-ciphertext",ctx.extract 128 192)]
    else messages t [("pubkey",pk), ("ciphertext",C++D), ("commitment",target)]
  let count := if two then 4 else 3
  let ys := (List.range count).map (chunk pf)
  guard (ys.all nonzero)
  let t := messages (t.domain (kind ++ "-proof")) (ys.zipIdx.map fun (y,i) => (s!"Y_{i}",y))
  let response := fun i => chunk pf (count+i)
  let zs : Int ← Int.ofNat <$> scalar (response 0)
  let zx : Int ← Int.ofNat <$> scalar (response 1)
  let zr : Int ← Int.ofNat <$> scalar (response 2)
  let (c,w) := weights t [("z_s",response 0), ("z_x",response 1), ("z_r",response 2)]
  if two then
    equation [(zx*(w+w^2),G), (zr*w^2-c,H), (zs,pk), (zs*w,D), (-w,chunk pf 1),
      (-w*c,C), (-w^2,chunk pf 2), (-w^2*c,target), (-w^3,chunk pf 3),
      (-w^3*c,chunk ctx 5), (w^3*zr,chunk ctx 1), (-1,chunk pf 0)]
  else
    equation [(zx*(1+w),G), (zr-c*w^2,H), (-w^2,chunk pf 0), (-w,chunk pf 1),
      (zs*w^2,pk), (-c*w,C), (zs*w,D), (-c,target), (-1,chunk pf 2)]

def percentageWithCap (ctx pf : ByteArray) : Option Bool := do
  let C := chunk ctx 0
  let D := chunk ctx 1
  let K := chunk ctx 2
  let y := chunk pf 0
  let yd := chunk pf 3
  let yk := chunk pf 4
  guard ([C,D,K,y,yd,yk].all nonzero)
  let m : Int := loadLE ctx 96 8
  let s := fun i => Int.ofNat <$> scalar (chunk pf i)
  let zm ← s 1
  let cm ← s 2
  let zx ← s 5
  let zd ← s 6
  let zk ← s 7
  let t := messages (transcript "percentage-with-cap-instruction") [("percentage-commitment",C),
    ("delta-commitment",D), ("claimed-commitment",K), ("max-value",ctx.extract 96 104)]
  let t := messages (t.domain "percentage-with-cap-proof") [("Y_max_proof",y), ("Y_delta",yd), ("Y_claimed",yk)]
  let (c,w) := weights t [("z_max",chunk pf 1), ("c_max_proof",chunk pf 2),
    ("z_x",chunk pf 5), ("z_delta_real",chunk pf 6), ("z_claimed",chunk pf 7)]
  equation [(cm*m-(w+w^2)*zx,G), (zm-w*zd-w^2*zk,H), (-cm,C), (w,yd), (w*(c-cm),D),
    (w^2,yk), (w^2*(c-cm),K), (-1,y)]

/-- A grouped ciphertext has one commitment and one decryption handle per
public key. In the batched case verify the low plus `t` times the high ciphertext. -/
def grouped (handles : Nat) (batch : Bool) (ctx pf : ByteArray) : Option Bool := do
  let kind := (if batch then "batched-" else "") ++ s!"grouped-ciphertext-validity-{handles}-handles-instruction"
  let keys := (List.range handles).map (chunk ctx)
  let ys := (List.range (handles+1)).map (chunk pf)
  let lo := fun i => chunk ctx (handles+i)
  let hi := fun i => chunk ctx (2*handles+1+i)
  guard ((keys.take (handles-1)).all nonzero && (ys.take handles).all nonzero && nonzero (lo 0))
  let t := messages (transcript kind) (["first-pubkey","second-pubkey","third-pubkey"].zip keys)
  let low := ctx.extract (handles*32) ((2*handles+1)*32)
  let (mix,t) ← if batch then do
      guard (nonzero (hi 0))
      let t := messages t [("grouped-ciphertext-lo",low), ("grouped-ciphertext-hi",ctx.extract ((2*handles+1)*32) ctx.size)]
      pure (challenge ((t.domain "batched-validity-proof").append "handles" (Merlin.leBytes 8 handles)) "t")
    else pure (0, t.append "grouped-ciphertext" low)
  let t := (t.domain "validity-proof").append "handles" (Merlin.leBytes 8 handles)
  let t := messages t (ys.zipIdx.map fun (y,i) => (s!"Y_{i}",y))
  let rb := chunk pf (handles+1)
  let xb := chunk pf (handles+2)
  let zr : Int ← Int.ofNat <$> scalar rb
  let zx : Int ← Int.ofNat <$> scalar xb
  let (c,w) := weights t [("z_r",rb), ("z_x",xb)]
  let mut terms : List (Int × ByteArray) := [(zx,G), (zr,H), (-1,chunk pf 0), (-c,lo 0)]
  if batch then terms := (-c*mix,hi 0) :: terms
  for i in [:handles] do
    let power := w^(i+1)
    terms := [(power*zr,chunk ctx i), (-power,chunk pf (i+1)), (-c*power,lo (i+1))] ++ terms
    if batch then terms := (-c*power*mix,hi (i+1)) :: terms
  equation terms

end Svm.Crypto.Zk
